Base.Experimental.@optlevel 1

using FileWatching, REPL, UUIDs
using LibGit2: LibGit2
using CRC32c: crc32c
using Serialization: serialize
using Base: IdSet, PkgId
using Base.Meta: isexpr
using Core: CodeInfo, MethodTable

if !isdefined(Core, :isdefinedglobal)
    isdefinedglobal(m::Module, s::Symbol) = isdefined(m, s)
end

export @includet, MethodSummary, entr, includet, revise

## BEGIN abstract Distributed API

# Abstract type to represent a single worker
abstract type AbstractWorker end

# Wrapper struct to indicate a worker belonging to the Distributed stdlib. Other
# libraries should make their own type that subtypes AbstractWorker for Revise
# to dispatch on.
struct DistributedWorker <: AbstractWorker
    id::Int
end

# This is a list of functions that will retrieve a list of workers
const workers_functions = Base.Callable[]

# A distributed worker library wanting to use Revise should register their
# workers() function with this.
function register_workers_function(f::Base.Callable)
    push!(workers_functions, f)
    nothing
end

# The library should implement this method such that it behaves like
# Distributed.remotecall().
function remotecall_impl end

# The library should implement two methods for this function:
# - is_master_worker(::typeof(my_workers_function)): check if the current
#   process is the master.
# - is_master_worker(w::MyWorkerType): check if `w` is the master.
function is_master_worker end

# Ordered record of the revision actions applied on the master this session, each
# stored as `(mod, expr)` meaning "evaluate `expr` in `mod`". Revisions are
# normally pushed to the workers that exist at revision time, but a worker added
# *later* loads the package fresh from disk and would otherwise miss them; in
# particular it would lack the freshly-gensym'd closures that `@distributed`
# bodies serialize, giving an `UndefVarError` on deserialization (issue #637).
# `init_worker` replays this log to bring such a worker up to date. Reads and
# writes both go through `revise_lock` (see `record_worker_replay!` and
# `init_worker`). Only populated while a Distributed-like library is loaded and
# this process is the master, so non-distributed sessions pay nothing.
const worker_replay_log = Tuple{Module,Any}[]

# Record `(mod, expr)` for later replay onto workers added after this revision,
# but only when this process is the master for some registered worker library.
# Takes `revise_lock` directly: on the normal `revise` path the caller already
# holds it (a reentrant re-acquire is cheap), and this also covers the side paths
# (`revise_file_now`, `eval_revised`) that reach here without holding it.
function record_worker_replay!(mod::Module, expr)
    @lock revise_lock for get_workers in workers_functions
        if @invokelatest is_master_worker(get_workers)
            push!(worker_replay_log, (mod, expr))
            break
        end
    end
    return nothing
end

# Evaluate `expr` in `mod` on worker `p`, ignoring failures (e.g. `mod` not yet
# loaded there, or a type the expression references being absent).
function apply_worker_action(p, mod::Module, expr)
    try
        @invokelatest remotecall_impl(Core.eval, p, mod, expr)
    catch
    end
    return nothing
end

# The workers that this process is the master of.
function master_workers()
    return [p for get_workers in workers_functions if @invokelatest(is_master_worker(get_workers))
              for p in @invokelatest(get_workers()) if !@invokelatest(is_master_worker(p))]
end

# Record `expr` for replay and evaluate it in `mod` on every current worker, from the master.
function replay_on_workers(mod::Module, expr::Expr)
    record_worker_replay!(mod, expr)
    for p in master_workers()
        apply_worker_action(p, mod, expr)  # don't error if `mod` isn't defined on the worker
    end
    return nothing
end

# Have each worker store its world age, before this revision changes anything there, in
# its `pre_revision_world` (see `init_worker`). The master does not wait for a reply, so a
# busy worker does not stall the revision. Returns the workers that were asked.
function record_worker_worlds()
    isempty(revision_queue) && return []
    ps = master_workers()
    for p in ps
        apply_worker_action(p, Main, :(pre_revision_world = Base.get_world_counter()))
    end
    return ps
end

# Delete `m` on each of `ps`. A worker has already redefined the types in `m.sig`, so it
# deserializes the signature in its `pre_revision_world` (see `record_worker_worlds`),
# where those names still resolve to the old types. This relies on each worker running
# the master's messages in the order they were sent.
function delete_method_on_workers(m::Method, ps::AbstractVector)
    mt = if isdefined(m, :external_mt)
        m.external_mt::MethodTable
    else
        nothing
    end
    record_worker_replay!(Main, :(delete_method_by_sig($mt, $(m.sig))))
    io = IOBuffer()
    serialize(io, m.sig)
    sigbytes = take!(io)
    for p in ps
        apply_worker_action(p, Main, :(delete_method_by_sig($mt, $sigbytes)))
    end
    return nothing
end

## END abstract Distributed API

"""
    Revise.active[]

If `false`, Revise will stop updating code.
"""
const active = Ref(true)

"""
    Revise.watching_files[]

Returns `true` if we watch files rather than their containing directory.
FreeBSD and NFS-mounted systems should watch files, otherwise we prefer to watch
directories.
"""
const watching_files = Ref(Sys.KERNEL === :FreeBSD)

"""
    Revise.polling_files[]

Returns `true` if we should poll the filesystem for changes to the files that define
loaded code. It is preferable to avoid polling, instead relying on operating system
notifications via `FileWatching.watch_file`. However, NFS-mounted
filesystems (and perhaps others) do not support file-watching, so for code stored
on such filesystems you should turn polling on.

See the documentation for the `JULIA_REVISE_POLL` environment variable.
"""
const polling_files = Ref(false)

# Some filesystems accept `watch_file`/`watch_dir` calls but never deliver a
# notification, so the watch silently blocks forever. The motivating case is the
# Windows filesystem mounted into WSL under `/mnt/...` (a `drvfs`/`9p` mount):
# inotify is broken there but `stat`-based polling works (issue #514). On such
# paths Revise must poll regardless of the global `polling_files[]` setting.

const _is_wsl = Ref{Union{Nothing,Bool}}(nothing)
# Are we running under the Windows Subsystem for Linux? Cached after the first call.
function is_wsl()
    cached = _is_wsl[]
    cached === nothing || return cached
    wsl = false
    if Sys.islinux()
        try
            wsl = occursin(r"microsoft|WSL"i, read("/proc/sys/kernel/osrelease", String))
        catch
            wsl = false
        end
    end
    return _is_wsl[] = wsl
end

# `/proc/mounts` encodes spaces, tabs, etc. in mount points as octal escapes.
function unescape_mount(s::AbstractString)
    occursin('\\', s) || return s
    return replace(s, r"\\([0-7]{3})" => m -> string(Char(parse(UInt8, m[2:end]; base=8))))
end

# Is `prefix` a path-component prefix of `path`? (`/mnt` is a prefix of `/mnt/c`
# but not of `/mnts`.)
function is_path_prefix(prefix::AbstractString, path::AbstractString)
    prefix == path && return true
    prefix == "/" && return startswith(path, "/")
    return startswith(path, prefix * "/")
end

# Filesystem type for the most specific mount point containing `path`, given the
# lines of a `/proc/mounts`-format table. Returns "" if none matches.
function fstype_for_path(path::AbstractString, mount_lines)
    apath = abspath(path)
    best_mount = best_fstype = ""
    for line in mount_lines
        fields = split(line)
        length(fields) >= 3 || continue
        mountpoint = unescape_mount(fields[2])
        if is_path_prefix(mountpoint, apath) && length(mountpoint) >= length(best_mount)
            best_mount, best_fstype = mountpoint, fields[3]
        end
    end
    return best_fstype
end

mount_fstype(path::AbstractString) =
    fstype_for_path(path, try eachline("/proc/mounts") catch; () end)

# Does `path` live on a filesystem that accepts file-watching calls but never
# delivers change notifications, so that Revise must poll instead? The motivating
# case is the Windows filesystem mounted into WSL (a `drvfs`/`9p` mount); see issue
# #514. Only Linux's `/proc/mounts` is consulted, so the result is `false` on every
# other platform.
function nonnotifying_path(path::AbstractString)
    is_wsl() || return false
    fstype = mount_fstype(path)
    return fstype == "9p" || fstype == "drvfs"
end

# Matches the default polling interval of `Base.poll_file`.
const saved_state_poll_interval = 5.007

"""
    poll_from_saved_state(file, prev_ctime)

Block until `file`'s ctime differs from `prev_ctime`, the value recorded by
`init_watching`.

This exists because `poll_file` samples its own baseline when the poll starts: a change
that landed between `init_watching` and the first poll becomes the baseline, and the poll
then waits for the *next* change. Seeding the comparison with the recorded ctime leaves no
window in which a change can be adopted as the starting state.
"""
function poll_from_saved_state(file, prev_ctime)
    while ctime(file) == prev_ctime
        sleep(saved_state_poll_interval)
    end
    return nothing
end

function wait_changed(file)
    poll = polling_files[] || nonnotifying_path(file)
    try
        poll ? poll_file(file) : watch_file(file)
    catch err
        if Sys.islinux() && err isa Base.IOError && err.code == -28  # ENOSPC; issue #1010
            @warn """Revise was unable to watch files for changes via inotify (ENOSPC).
            This can happen because:
            - the filesystem does not support inotify (e.g., a WSL `/mnt/...` drive or
              some network mounts);
            - a per-user-namespace limit is in effect (common inside containers,
              snaps, or Flatpaks), in which case `cat /proc/sys/fs/inotify/max_user_watches`
              may report a large value that is not the limit actually enforced;
            - the per-user `max_user_watches` limit is genuinely exhausted.
            As a workaround, set the environment variable `JULIA_REVISE_POLL=1` before
            `using Revise` to poll the filesystem instead of using inotify.
            If `max_user_watches` is genuinely the cause, raise it with, e.g.,
            `echo 65536 | sudo tee /proc/sys/fs/inotify/max_user_watches` (administrative
            privileges required).
            See https://github.com/timholy/Revise.jl/issues/26 for more information.""" maxlog=1
        end
        rethrow(err)
    end
    return nothing
end

"""
    Revise.tracking_Main_includes[]

Returns `true` if files directly included from the REPL should be tracked.
The default is `false`. See the documentation regarding the `JULIA_REVISE_INCLUDE`
environment variable to customize it.
"""
const tracking_Main_includes = Ref(false)

include("relocatable_exprs.jl")
include("types.jl")
include("utils.jl")
include("parsing.jl")
include("lowered.jl")
include("loading.jl")
include("visit.jl")
include("pkgs.jl")
include("stale_load.jl")
include("git.jl")
include("recipes.jl")
include("logging.jl")
include("callbacks.jl")

### Globals to keep track of state

# All of Revise's mutable global state (the dictionaries, sets, and vectors
# defined below) is protected by a single coarse lock. A coarse lock is used
# because these structures are interdependent and are touched from several
# threads: the REPL/interactive thread (via `revise`), the package-load callback
# (`watch_package`, which since Julia 1.12 can run on a background thread when
# `require` finishes there), and the file/manifest-watcher tasks. Earlier
# per-structure locks did not compose, so a reader on one thread could observe a
# dictionary mid-rehash while a writer on another thread mutated it, which
# segfaults.
#
# The lock is a `ReentrantLock`, so nested acquisitions on the same task are
# fine. It is held only around state access, with one deliberate exception:
# `revise` holds it across evaluation of revised code to serialize concurrent
# revisions, as it always has (see issues #837 and #845). It must NOT be held
# across a blocking `wait`/`sleep`; the watcher tasks therefore acquire it only
# to enqueue work, never while waiting for filesystem events.
#
# Guards: `watched_files`, `watched_manifests`, `revision_queue`, `queue_errors`,
# `pkgdatas`, `included_files`, `cache_file_key`, `src_file_key`,
# `dont_watch_pkgs`, `silence_pkgs`, `worker_replay_log`, the `user_callbacks_*`
# collections, and the `@require` bookkeeping. (`types_cache` in visit.jl has its
# own independent lock, on a separate code path.)
const revise_lock = ReentrantLock()

"""
    Revise.watched_files

Global variable, `watched_files[dirname]` returns the collection of files in `dirname`
that we're monitoring for changes. The returned value has type [`Revise.WatchList`](@ref).

This variable allows us to watch directories rather than files, reducing the burden on
the OS.
"""
const watched_files = Dict{String,WatchList}()

"""
    Revise.watched_manifests

Global variable, a set of `Manifest.toml` files from the active projects used during this session.
"""
const watched_manifests = Set{String}()

"""
    Revise.extensions_stale

Global variable, set when the active manifest changes so that the next [`revise`](@ref)
loads newly declared package extensions (see `load_new_extensions`).
"""
const extensions_stale = Threads.Atomic{Bool}(false)

"""
    Revise.revision_queue

Global variable, `revision_queue` holds `(pkgdata,filename)` pairs that we need to revise, meaning
that these files have changed since we last processed a revision.
This list gets populated by callbacks that watch directories for updates.
"""
const revision_queue = Set{Tuple{PkgData,String}}()

"""
    Revise.queue_errors

Global variable, maps `(pkgdata, filename)` pairs that errored upon last revision to
`(exception, backtrace)`.
"""
const queue_errors = Dict{Tuple{PkgData,String},Tuple{Exception, Any}}() # locking is covered by revise_lock

"""
    Revise.duplicated_signatures

Global variable, maps each method signature currently defined in more than one place
within a precompilable package to the list of `LineNumberNode`s where it is defined.
Such duplicates evaluate successfully in the running session but cause the next
precompilation to fail with "Method overwriting is not permitted during Module
precompilation". See [`Revise.duplicate_methods`](@ref). Locking is covered by `revise_lock`.
"""
const duplicated_signatures = Dict{MethodInfoKey,Vector{LineNumberNode}}()

"""
    Revise.missing_file_grace

A tracked file can be missing transiently: code generators often delete a whole
directory of sources and rewrite it over several seconds, and an editor's
atomic-rename save passes through a deleted state. Deleting the file's methods
at the first `revise()` that lands in such a window would be destructive, so a
missing file is instead kept on [`Revise.revision_queue`](@ref) and revisited:
only if it is still missing `missing_file_grace[]` seconds (default: 5.0) after
first being noticed does `revise` delete its methods. Set this to `Inf` if
sources are regenerated by a slow external process, or to `0.0` to delete
methods immediately.

Locking is covered by `revise_lock`.
"""
const missing_file_grace = Ref(5.0)

"""
    Revise.rethrow_errors

A `Ref{Bool}` (default `false`) controlling how Revise handles errors it catches.

By default, Revise catches errors that arise while parsing, deleting, or
evaluating revised code, records them in [`Revise.queue_errors`](@ref), reports
them, and keeps the session running. Setting `Revise.rethrow_errors[] = true`
(which takes effect immediately in a running session) makes those catch sites
rethrow instead, so that the first failure propagates to the caller of
[`revise`](@ref) (or `includet`, `Revise.track`, ...) with its original
backtrace. This is intended for debugging Revise itself.

Two kinds of failure are thrown only once the stage of revision that produced them
is complete: evaluation of revised expressions, where a failed expression is retried
as long as other expressions in the same revision succeed (it may use a definition
from a file evaluated later), and re-evaluation of methods and types after a binding
changes. These are thrown wrapped in a `CapturedException` that carries the original
backtrace, so turning this on does not change which expressions these stages
successfully revise.

Independent of this setting, Revise records each error caught at these sites in the
"Error" group of [`Revise.debug_logger`](@ref), along with its backtrace.
"""
const rethrow_errors = Ref(false)

# Record an error caught by Revise in the "Error" group of the debug log. `kwargs`
# are added to the log record.
function log_caught(err, bt, msg::AbstractString; kwargs...)
    with_logger(_debug_logger) do
        @debug msg _group="Error" time=time() exception=(err, bt) kwargs...
    end
    return nothing
end

# Log a caught error and rethrow it if `throw` or `rethrow_errors[]` is true.
# Must be called from within a `catch` block.
function handle_caught(err, bt, msg::AbstractString; throw::Bool=false, kwargs...)
    log_caught(err, bt, msg; kwargs...)
    (throw || rethrow_errors[]) && rethrow()
    return nothing
end

# Throw an error recorded in an earlier `catch` block, if `rethrow_errors[]` is true.
throw_deferred(err, bt) = rethrow_errors[] && Base.throw(CapturedException(err, bt))

# When a queued file is missing at revision time, records when `revise` first
# noticed the absence; the entry is removed when the file reappears. Locking is
# covered by `revise_lock`.
const missing_file_times = Dict{Tuple{PkgData,String},Float64}()

# Can we revise types? This is assigned in __init__() based on the Julia version
# and preference.
const __bpart__ = Ref(false)

"""
    Revise.NOPACKAGE

Global variable; default `PkgId` used for files which do not belong to any
package, but still have to be watched because user callbacks have been
registered for them.
"""
const NOPACKAGE = PkgId(nothing, "")

"""
    Revise.pkgdatas

`pkgdatas` is the core information that tracks the relationship between source code
and julia objects, and allows re-evaluation of code in the proper module scope.
It is a dictionary indexed by PkgId:
`pkgdatas[id]` returns a value of type [`Revise.PkgData`](@ref).
"""
const pkgdatas = OrderedDict{PkgId,PkgData}(NOPACKAGE => PkgData(NOPACKAGE))

# Accessors that take `revise_lock` for the duration of a single `pkgdatas`
# operation. Use these (rather than touching `pkgdatas` directly) anywhere that
# might run concurrently with package loading, so a read never observes the
# dictionary mid-rehash. They release the lock before returning, so the result
# may be stale by the time it is used; any authoritative read-modify-write must
# happen inside its own `@lock revise_lock` block.
getpkgdata(id::PkgId) = @lock revise_lock get(pkgdatas, id, nothing)
haspkgdata(id::PkgId) = @lock revise_lock haskey(pkgdatas, id)
allpkgdatas() = @lock revise_lock collect(values(pkgdatas))

"""
    Revise.rewritten_caches

Set of packages that have lost the source snapshot of at least one file because another
process rebuilt or removed their precompile cache. The path of a cache file is determined
by the active project and the compile flags rather than by the source, so a `using` or
`Pkg.precompile` in a separate process overwrites the very file this session recorded.

Revise compares an edit against the source the session loaded, so for a file whose
snapshot is gone there is nothing to compare against and no revision is attempted: the
file's definitions stay as they were, and each attempt raises a
[`Revise.StaleCacheError`](@ref). Only a restart recovers them, so a non-empty
`rewritten_caches` keeps the prompt yellow for the rest of the session. Files whose source
was identical in both builds, and every other package, are unaffected; where
[`Revise.hold_cache!`](@ref) applies, the snapshot survives the rebuild and nothing is
lost at all.
"""
const rewritten_caches = Set{PkgId}()

"""
    Revise.stale_methods

The files with a definition whose old methods can still run, and the [`Revise.StaleMethodError`](@ref) of each.
Only a restart removes these methods. So the error returns to [`Revise.queue_errors`](@ref) after each revision of the file.
"""
const stale_methods = Dict{Tuple{PkgData,String},StaleMethodError}()   # locking is covered by revise_lock

"""
    Revise.included_files

Global variable, `included_files` gets populated by callbacks we register with `include`.
It's used to track non-precompiled packages and, optionally, user scripts (see docs on
`JULIA_REVISE_INCLUDE`).
"""
const included_files = Tuple{Module,String}[]  # (module, filename); see issue #947

"""
    expected_juliadir()

This is the path where we ordinarily expect to find a copy of the julia source files,
as well as the source cache. For `juliadir` we additionally search some fallback
locations to handle various corrupt and incomplete installations.
"""
expected_juliadir() = joinpath(Sys.BINDIR, Base.DATAROOTDIR, "julia")

"""
    Revise.basesrccache

Full path to the running Julia's cache of source code defining `Base`.
"""
global basesrccache::String

"""
    Revise.basebuilddir

Julia's top-level directory when Julia was built, as recorded by the entries in
`Base._included_files`.
"""
global basebuilddir::String

# issue #835: compute at run time so this reflects the running Julia, not the Julia
# that precompiled Revise (the two can differ for relocated/cache-compatible installs)
function find_basebuilddir()
    # issue #1045: non-incremental PackageCompiler sysimages have no sysimg.jl entry
    idx = findfirst(x -> endswith(x[2], "sysimg.jl"), Base._included_files)
    idx === nothing ? expected_juliadir() : dirname(dirname(Base._included_files[idx][2]))
end

function fallback_juliadir(candidate = expected_juliadir())
    if !isdir(joinpath(candidate, "base"))
        while true
            trydir = joinpath(candidate, "base")
            isdir(trydir) && break
            trydir = joinpath(candidate, "share", "julia", "base")
            if isdir(trydir)
                candidate = joinpath(candidate, "share", "julia")
                break
            end
            next_candidate = dirname(candidate)
            next_candidate == candidate && break
            candidate = next_candidate
        end
    end
    normpath(candidate)
end

# issue #717: point users at their actual depot. Stale caches are written to
# the first depot entry, which honors a custom DEPOT_PATH rather than ~/.julia.
function revise_cache_dir()
    major, minor = Base.VERSION.major, Base.VERSION.minor
    depot = isempty(DEPOT_PATH) ? joinpath(homedir(), ".julia") : first(DEPOT_PATH)
    return joinpath(depot, "compiled", "v$major.$minor", "Revise")
end

function find_juliadir()
    candidate = expected_juliadir()
    isdir(candidate) && return normpath(candidate)
    # Couldn't find julia dir in the expected place.
    # Let's look in the source build also - it's possible that the Makefile didn't
    # set up the symlinks.
    # N.B.: We need to make sure here that the julia we're running is actually
    # the one being built. It's very common on buildbots that the original build
    # dir exists, but is a different julia that is currently being built.
    if Sys.BINDIR == joinpath(basebuilddir, "usr", "bin")
        return normpath(basebuilddir)
    end

    @warn "Unable to find julia source directory in the expected places.\n
           Looking in fallback locations. If this happens on a non-development build, please file an issue."
    return fallback_juliadir(candidate)
end

"""
    Revise.juliadir

Constant specifying full path to julia top-level source directory.
This should be reliable even for local builds, cross-builds, and binary installs.
"""
global juliadir::String

const cache_file_key = Dict{String,String}() # corrected=>uncorrected filenames
const src_file_key   = Dict{String,String}() # uncorrected=>corrected filenames

"""
    Revise.dont_watch_pkgs

Global variable containing the set of packages that Revise will not track.

!!! warning "Deprecated as of Revise 3.13"
    Direct modification of `dont_watch_pkgs` (e.g., `push!(Revise.dont_watch_pkgs, :PkgName)`)
    is deprecated and may be removed in a future release.
    Use [`Revise.dont_watch`](@ref) and [`Revise.allow_watch`](@ref) instead,
    which also persist your settings across Julia sessions via Preferences.jl.

See also [`Revise.silence`](@ref).
"""
const dont_watch_pkgs = Set{Symbol}()
const silence_pkgs = Set{String}()

# Revise pins its OWN method dispatch to the world age captured at `__init__` (`worldage[]`),
# so that revising a method Revise itself calls (e.g. via `track(Base)`) cannot invalidate
# Revise's machinery mid-operation (issue #552). User code is still evaluated at the latest
# world: JuliaInterpreter threads the latest world through each `Frame`. `worldage[]` is
# `nothing` until `__init__` runs, in which case `frozen` degrades to `invokelatest`.
#
# Every entry point that user code or Julia itself calls in the latest world (`revise`,
# `track`, `includet`, `entr`, `errors`, `retry`, `add_callback`, `remove_callback`,
# `add_require`, `watch_package_callback`) is a thin shim `f(args...) = frozen(_f, args...)`
# whose `_f` body does the work. Inside a pinned body, anything supplied by user code
# (callbacks, `mapexpr`, exception display) must be reached via `invokelatest`. The
# "Frozen world" testset checks that no entry point has static edges into the engine.
const worldage = Ref{Union{Nothing,UInt}}(nothing)

# Both branches must reach `f` through a runtime dispatch. A direct call `f(args...)` would
# give the *caller's* compiled code inference edges into everything `f` calls; a package
# loaded later that invalidates any of that would then invalidate the caller too, and
# recompiling the caller re-infers `f`'s whole call graph in the latest world -- the very
# cost the world pin exists to avoid (issue #1134).
@inline function frozen(f, args...; kwargs...)
    w = worldage[]
    return w === nothing ? Base.invokelatest(f, args...; kwargs...) : Base.invoke_in_world(w, f, args...; kwargs...)
end

"""
    Revise.advance_world!()

Re-pin Revise's own method dispatch to the current world age. Revise calls this once during
`__init__`; thereafter it stays fixed, so in ordinary use Revise runs at the world it froze at
initialization and is unaffected by later (re)definitions. Call this manually only after
deliberately revising Revise itself or one of its dependencies (CodeTracking, JuliaInterpreter,
LoweredCodeUtils, OrderedCollections), to make those changes take effect in Revise's machinery.
"""
advance_world!() = (worldage[] = Base.get_world_counter(); nothing)

function collect_mis(sigs)
    mis = Core.MethodInstance[]
    world = Base.get_world_counter()
    for tt in sigs
        matches = Base._methods_by_ftype(tt, 10, world)::Vector
        for mm in matches
            m = mm.method
            for mi in Base.specializations(m)
                if mi.specTypes <: tt
                    push!(mis, mi)
                end
            end
        end
    end
    return mis
end

##
## The inputs are sets of expressions found in each file.
## Some of those expressions will generate methods which are identified via their signatures.
## From "old" expressions we know their corresponding signatures, but from "new"
## expressions we have not yet computed them. This makes old and new asymmetric.
##
## Strategy:
## - For every old expr not found in the new ones,
##     + delete the corresponding methods (using the signatures we've previously computed)
##     + remove the sig entries from CodeTracking.method_info
##   Best to do all the deletion first (across all files and modules) in case a method is
##   simply being moved from one file to another.
## - For every new expr found among the old ones,
##     + update the location info in CodeTracking.method_info
## - For every new expr not found in the old ones,
##     + eval the expr
##     + extract signatures
##     + add to the ModuleExprsInfos
##     + add to CodeTracking.method_info
##
## Interestingly, the ex=>mt_sigs link may not be the same as the mt_sigs=>ex link.
## Consider a conditional block,
##     if Sys.islinux()
##         f() = 1
##         g() = 2
##     else
##         g() = 3
##     end
## From the standpoint of Revise's diff-and-patch functionality, we should look for
## diffs in this entire block. (Really good backedge support---or a variant of `lower` that
## links back to the specific expression---might change this, but for
## now this is the right strategy.) From the standpoint of CodeTracking, we should
## link the signature to the actual method-defining expression (either :(f() = 1) or :(g() = 2)).

# TODO
# - Correct evaluation order (type & method rewrite at the same time)
# - Simplify type matching algorithm

function delete_missing!(
        exs_infos_old::ExprsInfos, exs_infos_new::ExprsInfos,
        reeval_list::IdSet{Union{Method,Type}}, handled_types::IdSet{Type}, world::UInt,
        predictions::TypePredictions = TypePredictions(),
    )
    with_logger(_debug_logger) do
        for (rex, exinfos) in exs_infos_old
            haskey(exs_infos_new, rex) && continue
            # ex was deleted
            exinfos === nothing && continue
            for exinfo in exinfos
                if exinfo isa SigInfo
                    # Method deletions are never skipped on the strength of a
                    # prediction: a textually identical signature may dispatch on a
                    # type that is itself being redefined, in which case the new
                    # method is distinct from the old one and the old one must go.
                    handle_method_deletion!(exinfo, rex, reeval_list, world)
                elseif __bpart__[]
                    typeinfo = exinfo::TypeInfo
                    oldtype = prediction_preserves_type(predictions, typeinfo, world)
                    if oldtype !== nothing
                        # The new source redefines this type equivalently, so
                        # evaluation will keep the existing binding and the
                        # subtype-tree walk is unnecessary (issue #1022). The
                        # prediction is re-checked after evaluation; see `revise`.
                        push!(predictions.skipped, (typeinfo, oldtype))
                        continue
                    end
                    handle_type_deletion!(typeinfo, reeval_list, handled_types, world)
                end
            end
        end
    end
    return exs_infos_old
end

# Return the existing type when `predictions` says the new code redefines
# `typeinfo`'s type equivalently (so its deletion walk can be skipped), else `nothing`.
function prediction_preserves_type(predictions::TypePredictions, typeinfo::TypeInfo, world::UInt)
    tn = typeinfo.typname
    get(predictions.preserved, (tn.module, tn.name), false) || return nothing
    Base.invoke_in_world(world, isdefinedglobal, tn.module, tn.name) || return nothing
    existing = Base.invoke_in_world(world, getglobal, tn.module, tn.name)
    existing isa Type || return nothing
    return existing
end

const empty_exs_infos = ExprsInfos()
function delete_missing!(
        mod_exs_infos_old::ModuleExprsInfos, mod_exs_infos_new::ModuleExprsInfos,
        reeval_list::IdSet{Union{Method,Type}}, handled_types::IdSet{Type}, world::UInt,
        predictions::TypePredictions = TypePredictions(),
    )
    for (mod, exs_infos_old) in mod_exs_infos_old
        exs_infos_new = get(mod_exs_infos_new, mod, empty_exs_infos)
        delete_missing!(exs_infos_old, exs_infos_new, reeval_list, handled_types, world, predictions)
        retract_dropped_exports!(mod, exs_infos_old, exs_infos_new)
    end
    return mod_exs_infos_old
end

# issue #633: a name dropped from a module's `export` list must be un-exported,
# otherwise modules that already did `using ThatModule` keep resolving it. This
# needs `Base.set_binding_visibility!`, the accessor that can lower a binding's
# declared visibility to `:none`; it does not exist before Julia 1.14, where
# retracting an export is impossible and this is a no-op.
@static if isdefined(Base, :set_binding_visibility!)
    function retract_dropped_exports!(mod::Module, exs_infos_old::ExprsInfos, exs_infos_new::ExprsInfos)
        old = exported_names(exs_infos_old)
        isempty(old) && return nothing
        new = exported_names(exs_infos_new)
        for name in old
            name in new && continue
            Base.set_binding_visibility!(mod, name, :none)
        end
        return nothing
    end

    function exported_names(exs_infos::ExprsInfos)
        names = Set{Symbol}()
        for rex in keys(exs_infos)
            add_exported_names!(names, rex.ex)
        end
        return names
    end

    # `parse_source!` stores each top-level statement wrapped in a `:block` (and
    # conditional/`for`-`include` groups can nest further), so recurse to reach
    # the `:export` expression.
    function add_exported_names!(names::Set{Symbol}, @nospecialize(ex))
        isa(ex, Expr) || return names
        if ex.head === :export
            for a in ex.args
                a isa Symbol && push!(names, a)
            end
        elseif ex.head === :block || ex.head === :toplevel
            for a in ex.args
                add_exported_names!(names, a)
            end
        end
        return names
    end
else
    retract_dropped_exports!(::Module, ::ExprsInfos, ::ExprsInfos) = nothing
end

# Bindings to retract after revising the inclusion `idx` of `file`.
struct Retraction
    pkgdata::PkgData
    file::String
    idx::Int
    mod_exs_infos_old::ModuleExprsInfos
    mod_exs_infos_new::ModuleExprsInfos
end

# Retract globals removed from a file (issues #1106 and #1107). Requires
# `Base.delete_binding` (Julia 1.12+); the fallback is a no-op.
@static if isdefined(Base, :delete_binding)
    function retract_removed_bindings!(r::Retraction, world::UInt, batch::Vector{Retraction} = Retraction[])
        (; pkgdata, idx, mod_exs_infos_old, mod_exs_infos_new) = r
        defaultmode = default_revise_mode(pkgdata)
        for (mod, exs_infos_old) in mod_exs_infos_old
            exs_infos_new = get(mod_exs_infos_new, mod, empty_exs_infos)
            clear_emptied_functions!(mod, exs_infos_old, exs_infos_new)
            mode = revise_mode(mod, defaultmode)
            # Retract assignments only when the mode can re-evaluate them.
            retract_assigns = mode === :eval || mode === :evalassign
            removed = Set{Symbol}()
            for rex in keys(exs_infos_old)
                haskey(exs_infos_new, rex) && continue
                add_imported_names!(removed, rex.ex)
                retract_assigns && add_assigned_names!(removed, rex.ex)
            end
            isempty(removed) && continue
            # Preserve bindings from unchanged statements.
            kept, reestablished = Set{Symbol}(), Set{Symbol}()
            add_bindings_from_edit!(kept, reestablished, exs_infos_old, exs_infos_new, retract_assigns)
            # Other files may bind the same names, e.g. each with its own `using Pkg: foo`.
            # Skip the scan when this file rebinds them all, e.g. `const N = 1` -> `const N = 2`.
            all(n -> n in kept || n in reestablished, removed) ||
                add_names_bound_elsewhere!(kept, reestablished, removed, pkgdata, idx, mod, batch, retract_assigns)
            with_logger(_debug_logger) do
                for name in removed
                    name in kept && continue
                    Base.invoke_in_world(world, isdefinedglobal, mod, name) || continue
                    @debug "DeleteBinding" _group="Action" time=time() deltainfo=(mod, name)
                    Base.delete_binding(mod, name)
                    name in reestablished && continue
                    # Restore an implicit import shadowed by the removed binding.
                    src = implicit_export_source(mod, name)
                    if src !== nothing
                        Core.eval(mod, Expr(:using, Expr(:(:), Expr(:., fullname(src)...), Expr(:., name))))
                    end
                end
            end
        end
        return nothing
    end

    """
    Delete the binding of each function of `mod` that has no methods left and whose name an added import binds.
    Otherwise Julia ignores the import, with a warning, and `mod` keeps calling the empty function.
    """
    function clear_emptied_functions!(mod::Module, old_lines::ExprsInfos, new_lines::ExprsInfos)
        imported = Set{Symbol}()
        for rex in keys(new_lines)
            haskey(old_lines, rex) || add_imported_names!(imported, rex.ex)
        end
        for name in imported
            @invokelatest(isdefinedglobal(mod, name)) || continue
            f = @invokelatest(getglobal(mod, name))
            f isa Function && parentmodule(f) === mod && nameof(f) === name || continue
            isempty(@invokelatest(methods(f))) || continue
            with_logger(_debug_logger) do
                @debug "DeleteBinding" _group="Action" time=time() deltainfo=(mod, name)
            end
            Base.delete_binding(mod, name)
        end
        return nothing
    end

    """Collect bindings from unchanged and added lines in separate sets."""
    function add_bindings_from_edit!(kept::AbstractSet{Symbol}, reestablished::AbstractSet{Symbol},
            old_lines::ExprsInfos, new_lines::ExprsInfos, retract_assigns::Bool)
        unchanged = old_lines === new_lines
        for rex in keys(new_lines)
            names = unchanged || haskey(old_lines, rex) ? kept : reestablished
            add_imported_names!(names, rex.ex)
            retract_assigns && add_assigned_names!(names, rex.ex)
        end
        return nothing
    end

    # Add the names that `pkgdata`'s other inclusions bind in `mod`, stopping once all of
    # `removed` is kept. Files with a pending retraction in `batch` still store their old
    # expressions; diff those against the new.
    function add_names_bound_elsewhere!(
            kept::AbstractSet{Symbol}, reestablished::AbstractSet{Symbol}, removed::AbstractSet{Symbol}, pkgdata::PkgData,
            idx::Int, mod::Module, batch::AbstractVector{Retraction}, retract_assigns::Bool,
        )
        current = Dict{Tuple{String,Int},ModuleExprsInfos}()
        for r in batch
            r.pkgdata === pkgdata && (current[(r.file, r.idx)] = r.mod_exs_infos_new)
        end
        for (j, file) in enumerate(srcfiles(pkgdata))
            j == idx && continue
            mod_exs_infos_new = try
                source_view(pkgdata, file, j, current)
            catch err
                err isa StaleCacheError || rethrow()
                continue
            end
            exs_infos_old = get(fileinfo(pkgdata, j).mod_exs_infos, mod, empty_exs_infos)
            exs_infos_new = get(mod_exs_infos_new, mod, empty_exs_infos)
            add_bindings_from_edit!(kept, reestablished, exs_infos_old, exs_infos_new, retract_assigns)
            all(in(kept), removed) && break
        end
        return nothing
    end

    # Collect names explicitly bound by `import` and `using` statements.
    function add_imported_names!(names::AbstractSet{Symbol}, @nospecialize(ex::Any))
        isa(ex, Expr) || return names
        if ex.head === :block || ex.head === :toplevel
            for a in ex.args
                add_imported_names!(names, a)
            end
        else
            any_import_binding(ex) do name, _prefix, _path
                push!(names, name)
                return false
            end
        end
        return names
    end

    """
    Call `check` for each explicit import, in source order, and stop at the first true result.
    Supply the destination name, the path before the colon, and the member path.
    """
    function any_import_binding(check::F, statement::Expr)::Bool where {F}
        isexpr(statement, (:using, :import)) || return false
        for argument in statement.args
            listed = isexpr(argument, :(:))
            listed || statement.head === :import || continue
            prefix = listed ? argument.args[1].args : ()
            for member in (listed ? @view(argument.args[2:end]) : (argument,))
                renamed = isexpr(member, :as)
                path = renamed ? member.args[1] : member
                isexpr(path, :.) && !isempty(path.args) || continue
                name = renamed ? member.args[2] : last(path.args)
                name isa Symbol && check(name, prefix, path.args) && return true
            end
        end
        return false
    end

    # Collect top-level assignment targets without descending into local scopes.
    function add_assigned_names!(names::AbstractSet{Symbol}, @nospecialize(ex::Any))
        isa(ex, Expr) || return names
        if is_doc_expr(ex)
            return add_assigned_names!(names, ex.args[4])
        end
        head = ex.head
        if head === :block || head === :toplevel || head === :const || head === :global
            for a in ex.args
                if a isa Symbol
                    (head === :const || head === :global) && push!(names, a)
                else
                    add_assigned_names!(names, a)
                end
            end
        elseif head === :(=)
            lhs = ex.args[1]
            # `:call` and `:where` targets define methods.
            if !(isexpr(lhs, :call) || isexpr(lhs, :where))
                add_assignment_target!(names, lhs)
                rhs = ex.args[2]
                isexpr(rhs, :(=)) && add_assigned_names!(names, rhs)   # chained `a = b = …`
            end
        end
        return names
    end

    function add_assignment_target!(names::AbstractSet{Symbol}, @nospecialize(lhs::Any))
        if lhs isa Symbol
            push!(names, lhs)
        elseif isexpr(lhs, :(::), 2)
            add_assignment_target!(names, (lhs::Expr).args[1])
        elseif isexpr(lhs, :tuple) || isexpr(lhs, :parameters)
            for a in (lhs::Expr).args
                add_assignment_target!(names, a)
            end
        elseif isexpr(lhs, :curly)
            a = (lhs::Expr).args[1]
            a isa Symbol && push!(names, a)
        end
        return names
    end

    # Return the module supplying an implicit binding, if any.
    function implicit_export_source(mod::Module, n::Symbol)
        for used in ccall(:jl_module_usings, Any, (Any,), mod)::Vector{Any}
            used isa Module || continue
            Base.isexported(used, n) || continue
            isdefined(used, n) || continue
            return used
        end
        return nothing
    end
else
    retract_removed_bindings!(::Retraction, ::UInt, ::Vector{Retraction} = Retraction[]) = nothing
end

# Retract now, or append to `retractions` when the caller runs retractions only after
# every file's deletions. Deleting methods or types can extract signatures from files not
# yet parsed (see `record_invalidations_for_type_deletion!`); that evaluates their
# signatures in the latest world, where an import retracted earlier in the batch is
# unbound even if the revised source re-imports it.
function retract_or_defer!(retractions::Union{Nothing,Vector{Retraction}}, pkgdata::PkgData,
                           file::AbstractString, idx::Int, mod_exs_infos_old::ModuleExprsInfos,
                           mod_exs_infos_new::ModuleExprsInfos, world::UInt)
    r = Retraction(pkgdata, String(file)::String, idx, mod_exs_infos_old, mod_exs_infos_new)
    if retractions === nothing
        retract_removed_bindings!(r, world)
    else
        push!(retractions, r)
    end
    return nothing
end

# `true` if diffing old against new will delete at least one expression that defined
# a type. This gates the prediction pass: when no type deletion is pending, there is
# nothing for a prediction to save.
function has_pending_type_deletion(mod_exs_infos_new::ModuleExprsInfos, mod_exs_infos_old::ModuleExprsInfos)
    for (mod, exs_infos_old) in mod_exs_infos_old
        exs_infos_new = get(mod_exs_infos_new, mod, empty_exs_infos)
        for (rex, exinfos) in exs_infos_old
            haskey(exs_infos_new, rex) && continue
            exinfos === nothing && continue
            any(exinfo -> exinfo isa TypeInfo, exinfos) && return true
        end
    end
    return false
end
has_pending_type_deletion(@nospecialize(_), ::ModuleExprsInfos) = false

# Run the type-preservation prediction over every expression the evaluation phase
# will (re)evaluate, i.e., the new rexes. Best-effort: any error leaves the affected
# types unpredicted, keeping the pessimistic deletion path in force.
function predict_changes!(
        predictions::TypePredictions,
        mod_exs_infos_new::ModuleExprsInfos, mod_exs_infos_old::ModuleExprsInfos,
    )
    for (mod, exs_infos_new) in mod_exs_infos_new
        exs_infos_old = get(mod_exs_infos_old, mod, empty_exs_infos)
        for rex in keys(exs_infos_new)
            haskey(exs_infos_old, rex) && continue
            ex = rex.ex
            try
                predict_typebodies!(predictions, mod, ex)
            catch err
                isa(err, InterruptException) && rethrow(err)
                @debug "PredictFailed" _group="Action" time=time() deltainfo=(mod, ex, err)
            end
        end
    end
    return predictions
end

function handle_method_deletion!(siginfo::SigInfo, rex::RelocatableExpr,
                                 reeval_list::IdSet{Union{Method,Type}}, world::UInt)
    mt, sig = siginfo
    ret = Base._methods_by_ftype(sig, mt, -1, world)
    isempty(ret) && return nothing
    m = ret[end].method  # the last method returned is the least-specific that matches, and thus most likely to be type-equal
    methsig = m.sig
    if sig <: methsig && methsig <: sig
        locdefs = get(CodeTracking.method_info, MethodInfoKey(siginfo), nothing)
        if isa(locdefs, Vector{Tuple{LineNumberNode,Expr}})
            if length(locdefs) > 1
                # Re-evaluate the surviving definition if the removed duplicate was live.
                line = firstline(rex)
                ld = map(pr->linediff(line, pr[1]), locdefs)
                idx = argmin(ld)
                if ld[idx] === typemax(eltype(ld))
                    # No `locdefs` entry shares a file with `rex`. This happens when the
                    # method's recorded location comes from a macro rather than the source
                    # file (e.g. `@views @timing function ... end`), so line matching can't
                    # identify the reference to drop. Drop the last one, matching `eval_rex`. (#668)
                    # Skip re-evaluation when the surviving entry cannot be identified.
                    idx = length(locdefs)
                else
                    push!(reeval_list, m)
                end
                deleteat!(locdefs, idx)
                return nothing
            else
                @assert length(locdefs) == 1
            end
        end
        @debug "DeleteMethod" _group="Action" time=time() deltainfo=(sig, MethodSummary(m))
        # Delete the corresponding methods
        let delexpr = :(delete_method_by_sig($mt, $sig))
            record_worker_replay!(Main, delexpr)
            for get_workers in workers_functions
                for p in @invokelatest get_workers()
                    apply_worker_action(p, Main, delexpr)  # guard against serialization errors if the type isn't defined on the worker
                end
            end
        end
        Base.delete_method(m)
        clear_method_tracking!(MethodInfoKey(siginfo), m)
    else
        @debug "FailedSigDeletion" _group="Action" time=time() deltainfo=(siginfo,world)
    end
    nothing
end

"""
Remove the source record and interpreter frame for a deleted method.
Clear the generated-function frame cache if the method had a generator.
"""
function clear_method_tracking!(key::MethodInfoKey, method::Method)
    delete!(CodeTracking.method_info, key)
    delete!(JuliaInterpreter.framedict, method)
    isdefined(method, :generator) && empty!(JuliaInterpreter.genframedict)
    return nothing
end

function handle_type_deletion!(
        typeinfo::TypeInfo, reeval_list::AbstractSet{Union{Method,Type}}, handled_types::AbstractSet{Type}, world::UInt
    )
    oldtypename = typeinfo.typname
    with_logger(_debug_logger) do
        old_list = copy(reeval_list)
        oldtype = Base.invoke_in_world(world, getglobal, oldtypename.module, oldtypename.name)::Type
        # Snapshot the old type universe and the external method tables at the revision world.
        (; types, external_tables) = named_types_and_tables(world)
        record_invalidations_for_type_deletion!(oldtype, reeval_list, handled_types, types, external_tables; world)
        diff = setdiff(reeval_list, old_list)
        @debug "DeleteType" _group="Action" time=time() deltainfo=(oldtype,diff)
    end
    return reeval_list
end

function record_invalidations_for_type_deletion!(
        @nospecialize(oldtype::Type), reeval_list::AbstractSet{Union{Method,Type}}, handled_types::AbstractSet{Type},
        alltypes::AbstractSet{<:Type}, external_tables::AbstractSet{Core.MethodTable}; world::UInt
    )
    push!(handled_types, oldtype)

    olddatatype = Base.unwrap_unionall(oldtype)::DataType
    oldtypename = olddatatype.name
    # `oldtype` must be the canonical binding for its TypeName: a non-parametric
    # DataType or the full `T where ...` UnionAll, never a concrete or partial
    # instantiation. The subtype filter below relies on this — `t <: oldtype`
    # then selects exactly what `subtypes(oldtype)` would. (For `P{Int}`,
    # `subtypes` keeps `PC{Int}` via `typeintersect` while `PC <: P{Int}` is
    # `false`, so the two would otherwise diverge.)
    @assert oldtypename.wrapper === oldtype "expected the canonical binding of $(oldtypename), got $(oldtype)"

    # Find all methods restricted to `oldtype`
    meths = old_methods_with(oldtypename, external_tables, world)
    meths !== nothing && union!(reeval_list, meths)

    # Find all types using `oldtype`
    related_types = old_types_with(oldtypename, alltypes)
    related_types !== nothing && union!(reeval_list, related_types)

    # For any modules that have not yet been parsed and had their signatures extracted,
    # we need to do this now, before the binding changes to the new type
    meths !== nothing && maybe_extract_sigs_for_meths(meths)
    related_types !== nothing && maybe_extract_sigs_for_types(related_types)

    # If `oldtype` is an abstract type, traverse its subtypes and invalidate them.
    # By the canonical invariant asserted above, filtering the `alltypes` sweep by
    # `t <: oldtype` matches `subtypes(oldtype)` without re-scanning module names
    # at each recursion level.
    oldsubtypes = Base.IdSet{Type}(t for t in alltypes if t !== oldtype && t <: oldtype)
    maybe_extract_sigs_for_types(oldsubtypes)
    for oldsubtype in oldsubtypes
        oldsubtype in handled_types && continue
        push!(reeval_list, oldsubtype)
        record_invalidations_for_type_deletion!(oldsubtype, reeval_list, handled_types, alltypes, external_tables; world)
    end

    # `related_types` will also be recursively redefined, so we need to invalidate methods/types related to them as well
    related_types !== nothing && for related_type in related_types
        related_type in handled_types && continue
        record_invalidations_for_type_deletion!(related_type, reeval_list, handled_types, alltypes, external_tables; world)
    end
end

function eval_rex(rex_new::RelocatableExpr, exs_infos_old::ExprsInfos, mod::Module; mode::Symbol=:eval)
    return with_logger(_debug_logger) do
        _, includes = nothing, nothing
        rex_old = getkey(exs_infos_old, rex_new, nothing)
        # extract the signatures and update the line info
        if rex_old === nothing
            ex = rex_new.ex
            # ex is not present in old
            @debug titlecase(String(mode)) _group="Action" time=time() deltainfo=(mod, ex, mode)
            # Revised signatures may depend on new namespace statements.
            exinfos, includes, thunk = eval_with_signatures(mod, ex; mode, eval_namespace=true)  # All signatures defined by `ex`
            if !isexpr(thunk, :thunk)
                thunk = ex
            end
            replay_on_workers(mod, thunk)
        else
            exinfos = exs_infos_old[rex_old]
            # Update location info
            ln, lno = firstline(unwrap(rex_new)), firstline(unwrap(rex_old))
            if exinfos !== nothing && !isempty(exinfos) && ln != lno
                ln, lno = ln::LineNumberNode, lno::LineNumberNode
                @debug "LineOffset" _group="Action" time=time() deltainfo=(exinfos, lno=>ln)
                for exinfo in exinfos
                    if exinfo isa SigInfo
                        locdefs = CodeTracking.method_info[MethodInfoKey(exinfo)]::AbstractVector
                        ld = let lno=lno
                            map(pr->linediff(lno, pr[1]), locdefs)
                        end
                        idx = argmin(ld)
                        if ld[idx] === typemax(eltype(ld))
                            # println("Missing linediff for $lno and $(first.(locdefs)) with ", rex.ex)
                            idx = length(locdefs)
                        end
                        _, methdef = locdefs[idx]
                        locdefs[idx] = (fixpath(ln), methdef)
                    end
                end
            end
        end
        return exinfos, includes
    end
end

# These are typically bypassed in favor of expression-by-expression evaluation to
# allow handling of new `include` statements.
function eval_new!(exs_infos_new::ExprsInfos, exs_infos_old::ExprsInfos, mod::Module; mode::Symbol=:eval)
    includes = Vector{Tuple{Module,Function,String}}()
    for rex in keys(exs_infos_new)
        exinfos, includes′ = eval_rex(rex, exs_infos_old, mod; mode)
        if exinfos !== nothing
            exs_infos_new[rex] = exinfos
        end
        if includes′ !== nothing
            append!(includes, includes′)
        end
    end
    return exs_infos_new, includes
end

# A module's `__revise_mode__` binding postdates Revise's frozen world, so with
# world-partitioned bindings (Julia 1.12+) it must be read in the latest world even
# though revision itself runs under `frozen` (issue #1116).
function revise_mode(mod::Module, default::Symbol)
    @invokelatest(isdefinedglobal(mod, :__revise_mode__)) || return default
    return (@invokelatest getglobal(mod, :__revise_mode__))::Symbol
end

# Avoid re-evaluating assignments accumulated in `Main`.
default_revise_mode(pkgdata::PkgData) = PkgId(pkgdata).name == "Main" ? :evalmeth : :eval

function eval_new!(mod_exs_infos_new::ModuleExprsInfos, mod_exs_infos_old::ModuleExprsInfos; mode::Symbol=:eval)
    includes = Vector{Tuple{Module,Function,String}}()
    for (mod, exs_infos_new) in mod_exs_infos_new
        # Allow packages to override the supplied mode
        mode = revise_mode(mod, mode)
        exs_infos_old = get(mod_exs_infos_old, mod, empty_exs_infos)
        _, _includes = eval_new!(exs_infos_new, exs_infos_old, mod; mode)
        append!(includes, _includes)
    end
    return mod_exs_infos_new, includes
end

# Eval and insert into CodeTracking data
function eval_with_signatures(mod::Module, ex::Expr; mode::Symbol=:eval, kwargs...)
    exinfo = ExInfo(ex)
    _, thk = methods_by_execution!(exinfo, mod, ex; mode, kwargs...)
    exinfos = Union{SigInfo,TypeInfo}[]
    append!(exinfos, exinfo.allsigs, exinfo.typeinfos)
    return exinfos, exinfo.includes, thk
end

# `includes`, when supplied, collects the `include` statements encountered, which the
# caller must register (they are not evaluated here).
function instantiate_sigs!(mod_exs_infos::ModuleExprsInfos; mode::Symbol=:sigs,
                           includes::Union{Nothing,Vector{Tuple{Module,Function,String}}}=nothing,
                           kwargs...)
    for (mod, exs_infos) in mod_exs_infos
        for rex in keys(exs_infos)
            is_doc_expr(rex.ex) && continue
            try
                exinfos, incs, _ = eval_with_signatures(mod, rex.ex; mode, kwargs...)
                exs_infos[rex] = exinfos
                includes === nothing || append!(includes, incs)
            catch err
                if (mode !== :sigs || get(kwargs, :always_rethrow, false) || rethrow_errors[] ||
                    err isa InterruptException || err isa SignatureExtractionError)
                    rethrow()
                end
                loc = if err isa ReviseEvalException && err.loc != "unknown location"
                    err.loc
                else
                    lnn = firstline(rex)
                    lnn === nothing || lnn.file === nothing || lnn.file === :none ?
                        "unknown location" : location_string((lnn.file, lnn.line))
                end
                throw(SignatureExtractionError(mod, loc, err))
            end
        end
    end
    return mod_exs_infos
end

# This is intended for testing purposes, but not general use. The key problem is
# that it doesn't properly handle methods that move from one file to another; there is the
# risk you could end up deleting the method altogether depending on the order in which you
# process these.
# See `revise` for the proper approach.
function eval_revised(mod_exs_infos_new::ModuleExprsInfos, mod_exs_infos_old::ModuleExprsInfos)
    reeval_list = IdSet{Union{Method,Type}}()
    handled_types = IdSet{Type}()
    world = Base.get_world_counter()
    delete_missing!(mod_exs_infos_old, mod_exs_infos_new, reeval_list, handled_types, world)
    eval_new!(mod_exs_infos_new, mod_exs_infos_old)  # note: drops `includes`
    instantiate_sigs!(mod_exs_infos_new)
end

"""
    Revise.init_watching(files)
    Revise.init_watching(pkgdata::PkgData, files)

For every filename in `files`, monitor the filesystem for updates. When the file is
updated, either [`Revise.revise_dir_queued`](@ref) or [`Revise.revise_file_queued`](@ref) will
be called.

Use the `pkgdata` version if the files are supplied using relative paths.
"""
function init_watching(pkgdata::PkgData, files=srcfiles(pkgdata))
    udirs = Set{String}()
    for file in files
        file = String(file)::String
        dir, basename = splitdir(file)
        dirfull = joinpath(basedir(pkgdata), dir)
        # Hold the lock across the whole body: we both query/insert `watched_files`
        # and mutate the `WatchList` it stores, which the watcher tasks read.
        @lock revise_lock begin
            already_watching_dir = haskey(watched_files, dirfull)
            already_watching_dir || (watched_files[dirfull] = WatchList())
            watchlist = watched_files[dirfull]
            current_id = get(watchlist.trackedfiles, basename, nothing)
            new_id = pkgdata.info.id
            if new_id != NOPACKAGE || current_id === nothing
                # Allow the package id to be updated
                push!(watchlist, basename=>pkgdata)
                # Record the current ctime as baseline so only future changes are detected
                watchlist.file_ctimes[basename] = ctime(joinpath(dirfull, basename))
                # On filesystems that never deliver notifications (e.g. WSL drvfs,
                # issue #514) we must watch each file individually and poll it;
                # directory-polling cannot detect content changes within a file.
                if watching_files[] || nonnotifying_path(dirfull)
                    if !watching_files[]
                        @info """Revise: code under $dirfull is on a filesystem that does not deliver \
                                 file-change notifications (e.g. a WSL `/mnt/...` drive, issue #514). \
                                 Falling back to polling these files; revisions may take a few seconds \
                                 to register.""" maxlog=1
                    end
                    fwatcher = TaskThunk(revise_file_queued, (pkgdata, file))
                    # Report watcher failures.
                    errormonitor(schedule(Task(fwatcher)))
                else
                    already_watching_dir || push!(udirs, dirfull)
                end
            end
        end
    end
    for dirfull in udirs
        if !watching_files[]
            # Register the buffered directory monitor now, before the watcher task
            # runs, so events are queued from the moment we start tracking and the
            # startup gap is closed. Skipped on polling/non-notifying filesystems,
            # which never deliver notifications.
            polling_files[] || nonnotifying_path(dirfull) || watch_folder(dirfull, 0)
            dwatcher = TaskThunk(revise_dir_queued, (dirfull,))
            # Report watcher failures.
            errormonitor(schedule(Task(dwatcher)))
        end
    end
    return nothing
end
init_watching(files) = init_watching((@lock revise_lock pkgdatas[NOPACKAGE]), files)

# Maximum time (in seconds) a watched path may be absent before Revise concludes
# it was genuinely removed. A shorter absence is treated as transient: a
# `Pkg.build`, a git checkout, an environment switch, or an editor's
# atomic-rename save can briefly remove and recreate a directory or file, and in
# those cases the watch should resume silently rather than stop and warn (#523).
const watch_reappear_grace = Ref(5.0)

# Block while a watched path is missing. `exists(path)` reports whether it is
# currently present; `stillwatched()` whether it is still registered in
# `watched_files`. Returns:
#   :reappeared — came back within the grace period (resume watching)
#   :removed    — no longer registered, e.g. the package moved or the file was
#                 untracked by a `revise` (stop quietly)
#   :gone       — stayed missing past the grace period (stop and warn)
function await_watched_path(exists, stillwatched, path::AbstractString)
    waited = 0.0
    while !exists(path)
        stillwatched() || return :removed
        waited ≥ watch_reappear_grace[] && return :gone
        sleep(0.1)
        waited += 0.1
    end
    return :reappeared
end

# Watches that were relinquished, mapping each absent path to its tracked files.
# Entries are protected by `revise_lock`.
const lost_watches = Dict{String,Vector{Pair{String,PkgId}}}()

# Relinquish a watch and record its tracked files for `rearm_watching`.
# For per-file watches, `path` identifies the file and `dirname` its directory.
function relinquish_watch(dirname::AbstractString, path::AbstractString=dirname)
    @lock revise_lock begin
        wl = get(watched_files, dirname, nothing)
        wl === nothing && return nothing
        entries = get!(Vector{Pair{String,PkgId}}, lost_watches, path)
        if path == dirname
            for (basename, id) in wl.trackedfiles
                push!(entries, joinpath(dirname, basename) => id)
            end
            delete!(watched_files, dirname)
        else
            _, basename = splitdir(path)
            id = get(wl.trackedfiles, basename, nothing)
            if id === nothing
                isempty(entries) && delete!(lost_watches, path)
                return nothing
            end
            push!(entries, path => id)
            delete!(wl.trackedfiles, basename)
            delete!(wl.file_ctimes, basename)
            delete!(wl.file_hashes, basename)
        end
    end
    return nothing
end

# Resume watches whose paths have reappeared and queue their files for revision.
function rearm_watching()
    lost = @lock revise_lock begin
        isempty(lost_watches) && return nothing
        collect(lost_watches)
    end
    for (path, entries) in lost
        ispath(path) || continue
        @lock revise_lock delete!(lost_watches, path)
        requeue = Tuple{PkgData,String}[]
        for (fullfile, id) in entries
            pkgdata = getpkgdata(id)
            pkgdata === nothing && continue
            file = relpath(fullfile, pkgdata)
            iswatched(pkgdata, file) && continue
            if id != NOPACKAGE && !hasfile(pkgdata, file)
                # Do not resume watching a file that was untracked meanwhile.
                continue
            end
            init_watching(pkgdata, (file,))
            id == NOPACKAGE || push!(requeue, (pkgdata, file))
        end
        if !isempty(requeue)
            @lock revise_lock union!(revision_queue, requeue)
            notify(revision_event)
        end
    end
    return nothing
end

"""
    revise_dir_queued(dirname::AbstractString)

Wait for one or more of the files registered in `Revise.watched_files[dirname]` to be
modified, and then queue the corresponding files on [`Revise.revision_queue`](@ref).
This is generally called via a [`Revise.TaskThunk`](@ref).
"""
@noinline function revise_dir_queued(dirname::AbstractString)
    @assert isabspath(dirname)
    dirwatched() = @lock revise_lock haskey(watched_files, dirname)
    try
        stillwatching = true
        while stillwatching
            if !isdir(dirname)
                status = await_watched_path(isdir, dirwatched, dirname)
                if status !== :reappeared
                    if status === :gone
                        with_logger(SimpleLogger(stderr)) do
                            @warn "$dirname is not an existing directory, Revise is not watching (watching resumes if it reappears)"
                        end
                        relinquish_watch(dirname)
                    end
                    break
                end
                # Reappeared: the directory was removed and recreated, so the existing
                # monitor may be watching a stale inode. Drop it; the next
                # `wait_changed_dir` re-registers a fresh one.
                unwatch_folder(dirname)
            end

            latestfiles, stillwatching = watch_files_via_dir(dirname)  # will block here until file(s) change
            for (file, id) in latestfiles
                key = joinpath(dirname, file)
                @lock revise_lock begin
                    if key in keys(user_callbacks_by_file)
                        union!(user_callbacks_queue, user_callbacks_by_file[key])
                        notify(revision_event)
                    end
                    if id != NOPACKAGE
                        pkgdata = pkgdatas[id]
                        if hasfile(pkgdata, key)  # issue #228
                            push!(revision_queue, (pkgdata, relpath(key, pkgdata)))
                            notify(revision_event)
                        end
                    end
                end
            end
        end
    catch
        # Release the stale registration so the watch can be rearmed.
        relinquish_watch(dirname)
        rethrow()
    finally
        unwatch_folder(dirname)  # stop the OS watch now that we no longer watch this dir
    end
    return
end

# See #66.
"""
    revise_file_queued(pkgdata::PkgData, filename)

Wait for modifications to `filename`, and then queue the corresponding files on [`Revise.revision_queue`](@ref).
This is generally called via a [`Revise.TaskThunk`](@ref).

This is used only on platforms (like BSD) which cannot use [`Revise.revise_dir_queued`](@ref).
"""
function revise_file_queued(pkgdata::PkgData, filename)
    # `file` is captured by closures below, so it must be assigned exactly once
    # (a second assignment would force it into a `Core.Box`).
    file = isabspath(filename) ? filename : joinpath(basedir(pkgdata), filename)

    dirfull, filebase = splitdir(file)
    fileexists(f) = file_exists(f) || isdir(f)
    # `init_watching` saved the file's ctime before scheduling this task.
    # The file may have changed before this task starts. `poll_file` would
    # then use the changed file as its starting point and wait for another
    # change, so on the polling path start from the saved value instead.
    # (The notification path has no such gap: `init_watching` registers a
    # buffered `watch_folder` that queues changes from that moment on.)
    stored_ctime() = @lock revise_lock begin
        wl = get(watched_files, dirfull, nothing)
        wl === nothing ? nothing : get(wl.file_ctimes, filebase, nothing)
    end
    record_ctime!() = @lock revise_lock begin
        wl = get(watched_files, dirfull, nothing)
        if wl !== nothing && haskey(wl.trackedfiles, filebase)
            wl.file_ctimes[filebase] = ctime(file)
        end
    end
    # A `revise` that finds the file's `include` removed untracks it; the watch
    # then ends without the "not an existing file" warning.
    filewatched() = @lock revise_lock begin
        wl = get(watched_files, dirfull, nothing)
        wl !== nothing && haskey(wl.trackedfiles, filebase)
    end
    try
        stillwatching = true
        while stillwatching
            if !fileexists(file)
                status = await_watched_path(fileexists, filewatched, file)
                if status !== :reappeared
                    if status === :gone
                        with_logger(SimpleLogger(stderr)) do
                            @warn "$file is not an existing file, Revise is not watching (watching resumes if it reappears)"
                        end
                        relinquish_watch(dirfull, file)
                    end
                    notify(revision_event)
                    break
                end
            end
            prev = stored_ctime()
            try
                if (polling_files[] || nonnotifying_path(file)) &&
                        prev !== nothing && prev != 0.0
                    poll_from_saved_state(file, prev)
                else
                    wait_changed(file)  # will block here until the file changes
                end
            catch e
                absorb_interrupt(e) || throw(e)
                continue   # the file did not change
            end
            # Save the ctime observed after this change so it is not queued again.
            record_ctime!()

            @lock revise_lock begin
                if file in keys(user_callbacks_by_file)
                    union!(user_callbacks_queue, user_callbacks_by_file[file])
                    notify(revision_event)
                end
                # Check to see if we're still watching this file
                stillwatching = haskey(watched_files, dirfull)
                if PkgId(pkgdata) != NOPACKAGE
                    relfile = relpath(file, pkgdata)
                    if hasfile(pkgdata, relfile)
                        push!(revision_queue, (pkgdata, relfile))
                    else
                        # The file was dropped from `pkgdata` (its `include` was removed),
                        # so there is nothing left to revise: stop watching it.
                        stillwatching = false
                    end
                end
            end
        end
    catch
        # Release the stale registration so the watch can be rearmed.
        relinquish_watch(dirfull, file)
        rethrow()
    end
    return
end

# Parse the file's current contents and look up the exprs Revise has on record for
# it. Returns `(mod_exs_infos_new, mod_exs_infos_old, fileok)`. Safe to call from a
# pre-deletion pass: any mutation of `pkgdata` is limited to lazily filling caches.
function parse_for_revision(pkgdata::PkgData, file::AbstractString, idx::Int)
    fi = fileinfo(pkgdata, idx)
    maybe_parse_from_cache!(pkgdata, file, fi)
    maybe_extract_sigs!(fi)
    mod_exs_infos_old = fi.mod_exs_infos
    filep = pkgdata.info.files[idx]
    if isa(filep, AbstractString)
        if file ≠ "."
            filep = normpath(basedir(pkgdata), file)
        else
            filep = normpath(basedir(pkgdata))
        end
    end
    topmod = first(keys(mod_exs_infos_old))
    fileok = file_exists(String(filep)::String)
    pr = fileok ? parse_and_maybe_eval_source(filep, topmod; mapexpr=fi.mapexpr) : ParseResult(ModuleExprsInfos(topmod), true)
    return pr, mod_exs_infos_old, fileok
end

# Apply deletions for `(pkgdata, file)` from the results of `parse_for_revision`.
# Mutates `reeval_list`, `handled_types`, and `predictions.skipped`. A file that no
# longer exists has all its methods deleted but stays registered in `pkgdata` and
# the watch lists: if it is recreated later, the watcher queues it again and the
# next `revise` re-evaluates the new content. (The caller replaces the stored
# `FileInfo` with the parse result, which for a missing file is empty.)
function delete_for_revision(
        pkgdata::PkgData, file::AbstractString, idx::Int,
        @nospecialize(mod_exs_infos_new), mod_exs_infos_old::ModuleExprsInfos, fileok::Bool,
        reeval_list::IdSet{Union{Method,Type}}, handled_types::IdSet{Type}, world::UInt,
        predictions::TypePredictions; retractions::Union{Nothing,Vector{Retraction}}=nothing,
    )
    if mod_exs_infos_new !== nothing
        delete_missing!(mod_exs_infos_old, mod_exs_infos_new::ModuleExprsInfos, reeval_list, handled_types, world, predictions)
        retract_or_defer!(retractions, pkgdata, file, idx, mod_exs_infos_old, mod_exs_infos_new::ModuleExprsInfos, world)
    end
    if !fileok && any(!isempty, values(mod_exs_infos_old))
        filep = pkgdata.info.files[idx]
        if isa(filep, AbstractString)
            if file ≠ "."
                filep = normpath(basedir(pkgdata), file)
            else
                filep = normpath(basedir(pkgdata))
            end
        end
        @warn("$filep no longer exists, deleted all methods")
    end
    return nothing
end

# The current source of `pkgdata`'s file at index `idx`: the pending parse when the
# file is part of the revision under way, otherwise the stored expressions (reading
# the precompile-cache snapshot if that has not been parsed yet).
function source_view(pkgdata::PkgData, file::AbstractString, idx::Int,
                     current::Dict{Tuple{String,Int},ModuleExprsInfos})
    mod_exs_infos = get(current, (String(file)::String, idx), nothing)
    mod_exs_infos === nothing || return mod_exs_infos
    fi = fileinfo(pkgdata, idx)
    if file != "." && !is_requires_file(file)
        maybe_parse_from_cache!(pkgdata, file, fi)
    end
    return fi.mod_exs_infos
end

# Inclusions removed by the revision, as `(pkgdata, file, idx, unwatch)` tuples.
# For files in `parsed`, use the pending parse rather than the stored `FileInfo`.
#
# Inclusions are identified by `(path, module)` (see `include_targets`), so a file
# included into several modules loses only the inclusions the source dropped.
# Removal is transitive: files included only by a removed inclusion are also
# removed.
function orphaned_includes(pkgdata::PkgData, parsed)
    orphans = Tuple{PkgData,String,Int,Bool}[]
    current = Dict{Tuple{String,Int},ModuleExprsInfos}()
    candidates = Set{Tuple{String,Module}}()
    for (pd, file, idx, mod_exs_infos_new, mod_exs_infos_old, fileok) in parsed
        pd === pkgdata || continue
        # A file that is missing from disk keeps its registration pending its return
        # (see `delete_for_revision`), and its empty parse names no inclusions: the
        # files it includes stay tracked.
        fileok || continue
        isa(mod_exs_infos_new, ModuleExprsInfos) || continue
        current[(file, idx)] = mod_exs_infos_new
        union!(candidates, setdiff(include_targets(pkgdata, file, mod_exs_infos_old),
                                   include_targets(pkgdata, file, mod_exs_infos_new)))
    end
    isempty(candidates) && return orphans
    gone = Set{Tuple{String,Module}}()
    while !isempty(candidates)
        live = Set{Tuple{String,Module}}()
        for (i, file) in enumerate(srcfiles(pkgdata))
            (file, includemodule(pkgdata, i)) ∈ gone && continue
            union!(live, include_targets(pkgdata, file, source_view(pkgdata, file, i, current)))
        end
        newly = Tuple{String,Module,Int}[]
        for target in candidates
            (target ∈ gone || target ∈ live) && continue
            path, mod = target
            for idx in fileindices(pkgdata, path)
                includemodule(pkgdata, idx) === mod && push!(newly, (path, mod, idx))
            end
        end
        isempty(newly) && break
        candidates = Set{Tuple{String,Module}}()
        for (path, mod, idx) in newly
            push!(gone, (path, mod))
            union!(candidates, include_targets(pkgdata, path, source_view(pkgdata, path, idx, current)))
            push!(orphans, (pkgdata, path, idx, false))
        end
    end
    # Stop watching a path only after every inclusion of it has been removed.
    norphaned = Dict{String,Int}()
    for (_, path, _, _) in orphans
        norphaned[path] = get(norphaned, path, 0) + 1
    end
    for (i, (pd, path, idx, _)) in enumerate(orphans)
        orphans[i] = (pd, path, idx, norphaned[path] == length(fileindices(pkgdata, path)))
    end
    return orphans
end

# Return the removed inclusions for every package represented in `parsed`. Detection
# is static and therefore conservative (see `include_targets`); if scanning a
# package fails, keep all its files and log the error (or rethrow it under `throw`).
function orphaned_includes(parsed; throw::Bool=false)
    orphans = Tuple{PkgData,String,Int,Bool}[]
    seen = PkgData[]
    for (pkgdata, _, _, _, _, _) in parsed
        any(pd -> pd === pkgdata, seen) && continue
        push!(seen, pkgdata)
        try
            append!(orphans, orphaned_includes(pkgdata, parsed))
        catch err
            handle_caught(err, catch_backtrace(), "OrphanScanFailed"; throw = throw || isa(err, InterruptException))
            @error "scan for removed `include`s failed for $(PkgId(pkgdata)); keeping its files tracked" exception=(err, catch_backtrace())
        end
    end
    return orphans
end

# Delete definitions contributed by one inclusion and clear its stored expressions.
# Stop watching the path only when `unwatch` indicates this was its last inclusion.
function delete_orphaned_include!(
        pkgdata::PkgData, file::AbstractString, idx::Int, unwatch::Bool,
        reeval_list::IdSet{Union{Method,Type}}, handled_types::IdSet{Type}, world::UInt,
        predictions::TypePredictions; retractions::Union{Nothing,Vector{Retraction}}=nothing,
    )
    fi = fileinfo(pkgdata, idx)
    maybe_parse_from_cache!(pkgdata, file, fi)
    maybe_extract_sigs!(fi)
    mod_exs_infos_old = fi.mod_exs_infos
    mod_exs_infos_new = ModuleExprsInfos(first(keys(mod_exs_infos_old)))
    delete_missing!(mod_exs_infos_old, mod_exs_infos_new, reeval_list, handled_types, world, predictions)
    retract_or_defer!(retractions, pkgdata, file, idx, mod_exs_infos_old, mod_exs_infos_new, world)
    pkgdata.fileinfos[idx] = FileInfo(mod_exs_infos_new, fi)
    unwatch && unwatch_file!(pkgdata, file)
    @warn "$(joinpath(basedir(pkgdata), file)) is no longer `include`d into $(first(keys(mod_exs_infos_old))), deleted its methods"
    return nothing
end

# Remove inclusions from their `PkgData`. Descending indices keep remaining ones valid.
function deregister_orphaned_includes!(orphans)
    seen = PkgData[]
    for (pkgdata, _, _, _) in orphans
        any(pd -> pd === pkgdata, seen) && continue
        push!(seen, pkgdata)
        indices = sort!(Int[idx for (pd, _, idx, _) in orphans if pd === pkgdata]; rev=true)
        for idx in indices
            deleteat!(srcfiles(pkgdata), idx)
            deleteat!(pkgdata.fileinfos, idx)
        end
    end
    return nothing
end

# Because we delete first, we have to make sure we've parsed the file
function handle_deletions(
        pkgdata::PkgData, file::AbstractString, idx::Int,
        reeval_list::IdSet{Union{Method,Type}}, handled_types::IdSet{Type}, world::UInt,
        predictions::TypePredictions = TypePredictions(),
    )
    pr, mod_exs_infos_old, fileok = parse_for_revision(pkgdata, file, idx)
    mod_exs_infos_new = (pr.success && !pr.donotparse) ? pr.modexinfos : nothing
    delete_for_revision(pkgdata, file, idx, mod_exs_infos_new, mod_exs_infos_old, fileok,
                        reeval_list, handled_types, world, predictions)
    return mod_exs_infos_new, mod_exs_infos_old
end

struct ReevalInfo
    reeval::Union{Method,Type}
    mod::Module
    exs_infos::ExprsInfos
    rex::RelocatableExpr
    pkgdata::PkgData
    file::String
    ReevalInfo(
        @nospecialize(reeval::Union{Method,Type}), mod::Module, exs_infos::ExprsInfos, rex::RelocatableExpr,
        pkgdata::PkgData, file::String
    ) = new(reeval, mod, exs_infos, rex, pkgdata, file)
end

"""
Record the type names at `evaluated_world` for bindings selected for re-evaluation.
Find tracked types with direct or transitive dependencies on those names.
Add their type names to `replaced_names` and return their bindings.
"""
function find_superseded_types!(replaced_names::AbstractVector{Core.TypeName},
        reeval_typenames::AbstractSet{GlobalRef}, evaluated_world::UInt)
    current_type(binding::GlobalRef) = Base.invoke_in_world(evaluated_world, isdefinedglobal, binding.mod, binding.name) ?
        Base.unwrap_unionall(Base.invoke_in_world(evaluated_world, getglobal, binding.mod, binding.name)) : nothing
    for binding in reeval_typenames
        typ = current_type(binding)
        typ isa DataType && typ.name.module === binding.mod && typ.name.name === binding.name || continue
        # A type already in `replaced_names` is the queued one; a different name means a fresh type.
        typ.name in replaced_names || push!(replaced_names, typ.name)
    end
    superseded = Set{GlobalRef}()
    isempty(replaced_names) && return superseded

    candidate_types = Dict{GlobalRef,DataType}()
    for pkgdata in values(pkgdatas), inclusion in pkgdata.fileinfos,
            expression_infos in values(inclusion.mod_exs_infos), definitions in values(expression_infos)
        definitions === nothing && continue
        for definition in definitions
            definition isa TypeInfo || continue
            binding = GlobalRef(definition.typname.module, definition.typname.name)
            (binding in reeval_typenames || haskey(candidate_types, binding)) && continue
            datatype = current_type(binding)
            datatype isa DataType && (candidate_types[binding] = datatype)
        end
    end

    grew = true
    while grew
        grew = false
        for (binding, datatype) in candidate_types
            binding in superseded && continue
            type_depends_on_names(datatype, replaced_names) || continue
            push!(superseded, binding)
            push!(replaced_names, datatype.name)
            grew = true
        end
    end
    return superseded
end

"""
Return tracked packages with recorded dependencies before their users.
Use the order of Revise's load callbacks for packages without recorded dependencies.
"""
function packages_in_load_order()::Vector{PkgData}
    ordered = PkgData[]
    visited = Set{PkgId}()
    for pkgdata in values(pkgdatas)
        pkgdata === pkgdatas[NOPACKAGE] || visit_package!(ordered, visited, pkgdata)
    end
    visit_package!(ordered, visited, pkgdatas[NOPACKAGE])
    return ordered
end

"""
Append to `ordered` the tracked dependencies of `pkgdata`, then `pkgdata`, without the packages in `visited`.
"""
function visit_package!(ordered::AbstractVector{PkgData}, visited::AbstractSet{PkgId}, pkgdata::PkgData)::Nothing
    id = PkgId(pkgdata)
    id in visited && return nothing
    push!(visited, id)
    for requirement in pkgdata.requirements
        dependency = get(pkgdatas, requirement, nothing)
        dependency === nothing || visit_package!(ordered, visited, dependency)
    end
    push!(ordered, pkgdata)
    return nothing
end

const ReplayedExpression = @NamedTuple{expressions::ExprsInfos, expression::RelocatableExpr}

"""
Reevaluate the methods and types selected in `reeval_list` at `world`.
Reevaluate fresh methods with an obsolete type from `handled_types` in their signatures.
Record successfully replayed expressions in `replayed`, if supplied.
"""
function redefine_bindings!(revision_errors::AbstractVector{Tuple{PkgData,String}},
        reeval_list::AbstractSet{<:Union{Method,Type}}, handled_types::AbstractSet{<:Type},
        world::UInt, worker_ps::AbstractVector; replayed::Union{Nothing,AbstractSet{ReplayedExpression}}=nothing)
    reeval_infos = ReevalInfo[]
    evaluated_world = Base.get_world_counter()
    replaced_names = [(Base.unwrap_unionall(handled_type)::DataType).name for handled_type in handled_types]
    # Names of the types in `reeval_list`, all of which are bound at `world`. A `TypeInfo`
    # outside this set cannot match; skipping it avoids reading, at `world`, a binding
    # created later in this revision (a backdated-const access).
    reeval_typenames = Set{GlobalRef}()
    for reeval in reeval_list
        reeval isa Type || continue
        dt = Base.unwrap_unionall(reeval)
        dt isa DataType && push!(reeval_typenames, GlobalRef(dt.name.module, dt.name.name))
    end
    # Types evaluated earlier in this revision that the re-evaluations below supersede. A type in
    # `reeval_list` is bound at `world`; an edited definition of it may have been evaluated since, and
    # that fresh type is replaced again here. A method or struct evaluated against the fresh type would
    # keep the superseded one, so its type name joins `replaced_names`. A fresh struct that names a
    # superseded type is re-evaluated too, and supersedes its own fresh type in turn.
    original_name_count = length(replaced_names)
    superseded_typenames = find_superseded_types!(replaced_names, reeval_typenames, evaluated_world)
    superseded_names = view(replaced_names, (original_name_count + 1):length(replaced_names))

    closures = closures_to_rebuild(reeval_list, replaced_names, world, evaluated_world)

    # N.B. This traverse could become expensive when Revise tracked code becomes large
    # We could optimize this part by preparing a `CodeTracking.ex_info` cache that incorporates
    # type information as well as index information to `pkgdatas` into the `CodeTracking.method_info` cache,
    # and updating `CodeTracking.ex_info` in sync with `pkgdatas` updates,
    # then performing lookups to `CodeTracking.ex_info` instead
    for pkgdata in packages_in_load_order()
        for (file, fileinfo) in zip(srcfiles(pkgdata), pkgdata.fileinfos)
            for (mod, exs_infos) in fileinfo.mod_exs_infos
                for (rex, exinfos) in exs_infos
                    exinfos === nothing && continue
                    for exinfo in exinfos
                        if exinfo isa SigInfo
                            key = MethodInfoKey(exinfo)
                            method = resolve_signature_method(key, evaluated_world)
                            # A new method can retain a replaced type even when its signature also existed at `world`.
                            if method !== nothing && method.primary_world <= world
                                # A recorded overlay can name a table outside the binding scan.
                                type_names = key.mt === nothing ? superseded_names : replaced_names
                                method in reeval_list || any(name -> is_with_oldtypename(key.sig, name), type_names) ||
                                    refers_to(method, closures) || continue
                            elseif method === nothing || !(any(name -> is_with_oldtypename(key.sig, name), replaced_names) ||
                                    refers_to(method, closures))
                                method = resolve_signature_method(key, world)
                                method !== nothing && (method in reeval_list || refers_to(method, closures)) || continue
                            end
                            push!(reeval_infos, ReevalInfo(method, mod, exs_infos, rex, pkgdata, file))
                        else exinfo::TypeInfo
                            typeinfo = exinfo
                            binding = GlobalRef(typeinfo.typname.module, typeinfo.typname.name)
                            if binding in superseded_typenames
                                # Read the selected generation at the evaluated world.
                                typ = Base.invoke_in_world(evaluated_world, getglobal, binding.mod, binding.name)
                                typ isa Type && push!(reeval_infos, ReevalInfo(typ, mod, exs_infos, rex, pkgdata, file))
                                continue
                            end
                            binding in reeval_typenames || continue
                            if Base.invoke_in_world(world, isdefinedglobal, binding.mod, binding.name)
                                typ = Base.invoke_in_world(world, getglobal, binding.mod, binding.name)
                                if typ isa Type && typ in reeval_list
                                    push!(reeval_infos, ReevalInfo(typ, mod, exs_infos, rex, pkgdata, file))
                                end
                            end
                        end
                    end
                end
            end
        end
    end
    failures = Tuple{Any,Any}[]   # `(err, bt)`; the first is thrown at the end under `rethrow_errors[]`
    evaluated_type_expressions = IdSet{ReplayedExpression}()
    for (; reeval, mod, exs_infos, rex, pkgdata, file) in reeval_infos
        reeval isa Type || continue
        type_expression = (; expressions=exs_infos, expression=rex)
        type_expression in evaluated_type_expressions && continue
        push!(evaluated_type_expressions, type_expression)
        with_logger(_debug_logger) do
            @debug "ReevalType" _group="Action" time=time() deltainfo=(reeval,mod,rex)
            try
                newexinfos, _, thunk = eval_with_signatures(mod, rex.ex; mode=:eval)
                exs_infos[rex] = newexinfos
                replay_on_workers(mod, isexpr(thunk, :thunk) ? thunk : rex.ex)
                replayed === nothing || push!(replayed, type_expression)
            catch err
                # Re-evaluation failed, likely due to type incompatibility
                # Clear exs_infos cache for this `rex` so that we will retry evaluation when methods become compatible
                delete!(exs_infos, rex)
                bt = catch_backtrace()
                log_caught(err, bt, "ReevalTypeFailed"; deltainfo=(reeval,mod,rex))
                push!(revision_errors, (pkgdata, file))
                queue_errors[(pkgdata, file)] = (err, bt)
                push!(failures, (err, bt))
            end
        end
    end
    # Delete every method before evaluating anything: one expression can own several
    # methods (keyword methods, optional-argument methods, constructors), and
    # evaluating it once per method would leave shadowed duplicate definitions behind.
    # Those duplicates keep the pre-revision types in their signatures and become
    # dispatchable again as soon as a later revision deletes the copy shadowing them.
    for (; reeval) in reeval_infos
        reeval isa Method || continue
        with_logger(_debug_logger) do
            @debug "ReevalDeleteMethod" _group="Action" time=time() deltainfo=(reeval.sig, MethodSummary(reeval))
            # ensure that "old data" doesn't get run with "old methods"
            try
                delete_method_on_workers(reeval, worker_ps)
                Base.delete_method(reeval)
                if reeval.primary_world > world
                    clear_method_tracking!(MethodInfoKey(reeval), reeval)
                end
            catch err
                handle_caught(err, catch_backtrace(), "ReevalDeleteMethodFailed"; deltainfo=(reeval.sig, MethodSummary(reeval)))
            end
        end
    end
    evaluated_rexes = Set{Tuple{Module,RelocatableExpr}}()
    for (; reeval, mod, exs_infos, rex, pkgdata, file) in reeval_infos
        reeval isa Method || continue
        (mod, rex) in evaluated_rexes && continue
        push!(evaluated_rexes, (mod, rex))
        with_logger(_debug_logger) do
            @debug "ReevalMethod" _group="Action" time=time() deltainfo=(reeval, reeval.module, rex)
            try
                newexinfos, _, thunk = eval_with_signatures(mod, rex.ex; mode=:eval)
                exs_infos[rex] = newexinfos
                replay_on_workers(mod, isexpr(thunk, :thunk) ? thunk : rex.ex)
                replayed === nothing || push!(replayed, (; expressions=exs_infos, expression=rex))
            catch err
                # Re-evaluation failed, likely due to type incompatibility
                # Clear exs_infos cache for this `rex` so that we will retry evaluation when methods become compatible
                delete!(exs_infos, rex)
                bt = catch_backtrace()
                log_caught(err, bt, "ReevalMethodFailed"; deltainfo=(reeval,mod,rex))
                push!(revision_errors, (pkgdata, file))
                queue_errors[(pkgdata, file)] = (err, bt)
                push!(failures, (err, bt))
            end
        end
    end
    isempty(failures) || throw_deferred(first(failures)...)
    return revision_errors
end

# The expressions of `parsed` that the revision evaluates: those absent from the old source.
function fresh_expressions(parsed::AbstractVector{<:Tuple{PkgData,String,Int,Any,ModuleExprsInfos,Bool}})
    fresh = Set{Tuple{Module,RelocatableExpr}}()
    for (_, _, _, mod_exs_infos_new, mod_exs_infos_old, _) in parsed
        mod_exs_infos_new isa ModuleExprsInfos || continue
        for (mod, exs_infos) in mod_exs_infos_new
            exs_infos_old = get(mod_exs_infos_old, mod, empty_exs_infos)
            for rex in keys(exs_infos)
                haskey(exs_infos_old, rex) || push!(fresh, (mod, rex))
            end
        end
    end
    return fresh
end

"""
Store the pending parse and evaluation state of one file.

Use `:eval` mode for newly included files and files whose previous record is unreliable.
Keep pending expressions in source order within each module.
Record the round of the most recent attempt and its error, if any.
"""
mutable struct RevisionEntry
    const pkgdata::PkgData
    const file::String
    idx::Int
    const mod_exs_infos::ModuleExprsInfos
    const included::Bool
    const pending::Dict{Module,Vector{RelocatableExpr}}
    round::Int
    err::Any
    bt::Any
end
function RevisionEntry(pkgdata::PkgData, file::AbstractString, idx::Int, mod_exs_infos::ModuleExprsInfos, included::Bool)
    pending = Dict{Module,Vector{RelocatableExpr}}()
    for (mod, exs_infos) in mod_exs_infos
        pending[mod] = collect(keys(exs_infos))
    end
    return RevisionEntry(pkgdata, String(file), idx, mod_exs_infos, included, pending, 0, nothing, nothing)
end

const DroppedExpression = @NamedTuple{mod::Module, rex::RelocatableExpr}

"""The lines whose old signatures Revise could not extract, and the error to report once a revision changes one."""
const UnreadableLines = Dict{@NamedTuple{mod::Module, rex::RelocatableExpr},StaleMethodError}

"""
Store the files to evaluate in order and the state from the deletion stage.
`reincluded` holds the packages whose `include` lines the revision changed.
`unreadable` holds the lines whose old signatures are unknown.
"""
Base.@kwdef mutable struct RevisionPass
    const worklist::Vector{RevisionEntry} = RevisionEntry[]
    const revision_errors::Vector{Tuple{PkgData,String}}
    const reeval_list::IdSet{Union{Method,Type}}
    const handled_types::IdSet{Type}
    const world::UInt
    const predictions::TypePredictions
    const throw::Bool
    const unreadable::UnreadableLines = UnreadableLines()
    const imports_changed::Bool = false
    const reincluded::IdSet{PkgData} = IdSet{PkgData}()
    const replayed::IdSet{ReplayedExpression} = IdSet{ReplayedExpression}()
    round::Int = 0
    interrupt::Bool = false
    const dropped::Set{DroppedExpression} = Set{DroppedExpression}()
end

# Re-evaluation of global assignments whose source reads a global that a revision
# changed, such as `const N = length(fieldnames(T))` after `T` gains a field, or
# `const M = 2N` after `N` changes. The text of such an assignment is unchanged, so the
# expression diff alone leaves its value stale. The same holds for `const M = f(2)` after
# an edit to `f` or to a function that `f` calls. Requires `Base.delete_binding` (Julia
# 1.12+) for `add_assigned_names!`, and binding partitions to redefine constants.
@static if isdefined(Base, :delete_binding)
    struct UnboundGlobal end   # the value of a global path unbound in some world

    # A tracked top-level assignment, type definition or method definition, and the global paths
    # (`[:N]`, `[:Mod, :N]`) its source reads.
    struct GlobalAssignment
        mod::Module
        exs_infos::ExprsInfos
        rex::RelocatableExpr
        pkgdata::PkgData
        file::String
        reads::Vector{Vector{Symbol}}
        call_paths::Union{Nothing,Set{Vector{Symbol}}}
        defines_type_or_method::Bool
    end

    # The global paths that `ex` reads, or `nothing` when `ex` is no top-level assignment.
    # Reads of the assigned names themselves are dropped.
    function assignment_reads(ex::Expr)
        uex = unwrap(ex)
        isa(uex, Expr) && uex.head in (:const, :global, :(=)) || return nothing
        assigned = add_assigned_names!(Set{Symbol}(), uex)
        isempty(assigned) && return nothing
        reads = add_global_reads!(Set{Vector{Symbol}}(), uex)
        return [path for path in reads if !(length(path) == 1 && path[1] in assigned)]
    end

    """
    Return the global paths read by the method signature in `ex` and by the signatures of the functions in its body.
    Return `nothing` when `ex` has no method signature or a macro call recorded no methods.
    """
    function method_reads(ex::Expr, definitions::Union{Nothing,AbstractVector{<:Union{SigInfo,TypeInfo}}})
        uex = unwrap(ex)
        if isexpr(uex, :macrocall) && definitions !== nothing
            any(definition -> definition isa SigInfo, definitions) || return nothing
        end
        uex = wrapped_definition(uex)
        isa(uex, Expr) && uex.head in (:function, :(=)) && !isempty(uex.args) || return nothing
        is_method_signature(uex.args[1]) || return nothing
        reads = add_global_reads!(Set{Vector{Symbol}}(), uex.args[1])
        foreach(argument -> add_inner_signature_reads!(reads, argument), @view uex.args[2:end])
        return collect(reads)
    end

    """
    Add the global paths in the signatures of the functions that `ex` defines, such as closures and `do` blocks.
    Lowering fixes these signatures when it evaluates the method that holds them.
    Follow interpolations out of quoted code before reading their signatures.
    """
    function add_inner_signature_reads!(reads::AbstractSet{Vector{Symbol}}, @nospecialize(ex::Any), quote_depth::Integer=0)
        ex isa Expr || return reads
        if iszero(quote_depth)
            if ex.head in (:->, :function, :(=)) && is_method_signature(ex.args[1])
                add_constructor_reads!(reads, ex.args[1])
            elseif ex.head in (:->, :function)
                add_anonymous_reads!(reads, ex.args[1])
            end
        end
        child_depth = quote_depth + (ex.head === :quote) - (quote_depth > 0 && ex.head === :($))
        foreach(argument -> add_inner_signature_reads!(reads, argument, child_depth), ex.args)
        return reads
    end

    """Add the type reads of an anonymous function's arguments and `where` bounds."""
    function add_anonymous_reads!(reads::AbstractSet{Vector{Symbol}}, @nospecialize(signature::Any))
        has_bounds = isexpr(signature, :where)
        scoped_reads = has_bounds ? Set{Vector{Symbol}}() : reads
        locals = has_bounds ? Set{Symbol}() : nothing
        while isexpr(signature, :where)
            for bound in @view signature.args[2:end]
                name = type_name(bound)
                name isa Symbol && push!(locals, name)
                add_global_reads!(scoped_reads, bound)
            end
            signature = signature.args[1]
        end
        if isexpr(signature, (:tuple, :block))
            foreach(argument -> add_constructor_argument_reads!(scoped_reads, argument), signature.args)
        else
            add_constructor_argument_reads!(scoped_reads, signature)
        end
        locals === nothing || union!(reads, (path for path in scoped_reads if first(path) ∉ locals))
        return reads
    end

    """Return the definition in the last argument of wrappers such as `@inline` and `@kwdef`."""
    function wrapped_definition(@nospecialize(ex::Any))
        while isa(ex, Expr) && ex.head === :macrocall && length(ex.args) >= 3 && isa(ex.args[end], Expr)
            ex = unwrap(ex.args[end])
        end
        return ex
    end

    """Return the header of a type definition, such as `Name{T} <: Super`, or `nothing` for other expressions."""
    function type_header(@nospecialize(definition::Any))
        isa(definition, Expr) && definition.head in (:struct, :abstract, :primitive) || return nothing
        return definition.args[definition.head === :struct ? 2 : 1]
    end

    """Add to `names` the globals that a top-level assignment or type definition binds."""
    function add_bound_names!(names::AbstractSet{Symbol}, ex::Expr)
        source = unwrap(ex)
        name = type_name(type_header(wrapped_definition(source)))
        return name isa Symbol ? push!(names, name) : add_assigned_names!(names, source)
    end

    """
    Return the global paths that fix the type defined in `ex`.
    Include paths in its header, field types, inner constructor signatures, and callbacks defined by those constructors.
    Return `nothing` when `ex` defines no type or a macro call recorded no such type.
    """
    function type_reads(ex::Expr, mod::Module, definitions::Union{Nothing,AbstractVector{<:Union{SigInfo,TypeInfo}}})
        source = unwrap(ex)
        definition = wrapped_definition(source)
        header = type_header(definition)
        header === nothing && return nothing
        name = type_name(header)
        if isexpr(source, :macrocall) && definitions !== nothing
            any(info -> info isa TypeInfo && info.typname.module === mod && info.typname.name === name, definitions) ||
                return nothing
        end
        reads = add_global_reads!(Set{Vector{Symbol}}(), header)
        definition.head === :struct && add_member_reads!(reads, definition.args[3])
        declaration = isexpr(header, :<:) ? header.args[1] : header
        locals = Set{Symbol}()
        name isa Symbol && push!(locals, name)
        if isexpr(declaration, :curly)
            for parameter in @view declaration.args[2:end]
                parameter_name = type_name(parameter)
                parameter_name isa Symbol && push!(locals, parameter_name)
            end
        end
        return [path for path in reads if first(path) ∉ locals]
    end

    """Return the name declared by a type header or a type parameter bound."""
    function type_name(@nospecialize(header::Any))
        isexpr(header, (:<:, :>:, :curly)) && return type_name((header::Expr).args[1])
        isexpr(header, :comparison, 5) && return (header::Expr).args[3]
        return header
    end

    """Add the type reads of constructor arguments. Skip argument names and defaults."""
    function add_constructor_argument_reads!(reads::AbstractSet{Vector{Symbol}}, @nospecialize(argument::Any))
        argument isa Expr || return nothing
        if argument.head === :(::)
            add_global_reads!(reads, argument.args[end])
        elseif argument.head in (:kw, :(=), :(...))
            add_constructor_argument_reads!(reads, argument.args[1])
        elseif argument.head in (:parameters, :macrocall)
            for nested in argument.args
                add_constructor_argument_reads!(reads, nested)
            end
        end
        return nothing
    end

    """Add the global type reads of an inner constructor's signature."""
    function add_constructor_reads!(reads::AbstractSet{Vector{Symbol}}, signature::Expr)
        scoped_reads = Set{Vector{Symbol}}()
        locals = Set{Symbol}()
        while signature.head !== :call
            for expression in @view signature.args[2:end]
                if signature.head === :where
                    name = type_name(expression)
                    name isa Symbol && push!(locals, name)
                end
                add_global_reads!(scoped_reads, expression)
            end
            signature = signature.args[1]::Expr
        end
        callee = signature.args[1]
        callee isa Expr && add_global_reads!(scoped_reads, callee)
        for argument in @view signature.args[2:end]
            add_constructor_argument_reads!(scoped_reads, argument)
        end
        union!(reads, (path for path in scoped_reads if first(path) ∉ locals))
        return nothing
    end

    """Add the global paths in field types, constructor signatures, and constructor callback signatures."""
    function add_member_reads!(reads::AbstractSet{Vector{Symbol}}, @nospecialize(member::Any))
        isa(member, Expr) || return reads
        if member.head === :(::)
            add_global_reads!(reads, member.args[end])
        elseif member.head in (:function, :(=)) && is_method_signature(member.args[1])
            add_constructor_reads!(reads, member.args[1])
            foreach(argument -> add_inner_signature_reads!(reads, argument), member.args)
        elseif member.head === :(=)   # a field with a default value
            add_member_reads!(reads, member.args[1])
        elseif member.head in (:block, :const, :macrocall)
            foreach(argument -> add_member_reads!(reads, argument), member.args)
        end
        return reads
    end

    is_method_signature(@nospecialize(sig)) = isa(sig, Expr) &&
        (sig.head === :call || (sig.head in (:where, :(::)) && is_method_signature(sig.args[1])))

    # Add each symbol and dotted path (`A.B.c`) in `ex` outside quoted code. Local names
    # count too: a local never names a changed global, unless it shadows one.
    function add_global_reads!(reads::AbstractSet{Vector{Symbol}}, @nospecialize(ex::Any))
        path = global_path(ex)
        if path !== nothing
            push!(reads, path)
        elseif isa(ex, Expr) && ex.head !== :quote
            for a in ex.args
                add_global_reads!(reads, a)
            end
        end
        return reads
    end

    """
    Add global paths of callees and their arguments.
    Return whether the expression contains a call.
    """
    function add_call_paths!(paths::AbstractSet{Vector{Symbol}}, @nospecialize(ex::Any))
        isa(ex, Expr) && ex.head !== :quote || return false
        has_call = ex.head === :call || (isexpr(ex, :., 2) && isexpr(ex.args[2], :tuple))
        if has_call
            callee = ex.args[1]
            while isexpr(callee, :curly)
                callee = callee.args[1]
            end
            path = global_path(callee)
            path === nothing || push!(paths, path)
            arguments = ex.head === :call ? view(ex.args, 2:length(ex.args)) : ex.args[2].args
            for argument in arguments
                path = global_path(argument)
                path === nothing || push!(paths, path)
            end
        end
        for a in ex.args
            has_call |= add_call_paths!(paths, a)
        end
        return has_call
    end

    """Return whether `ex` assigns an anonymous function directly."""
    function assigns_function(ex::Expr)
        ex = unwrap(ex)
        while isa(ex, Expr) && ex.head in (:const, :global, :(=))
            ex = ex.args[end]
        end
        return isexpr(ex, :->) || isexpr(ex, :function)
    end

    """Return `ex` without the functions that it defines, whose bodies wait for a call."""
    function without_functions(@nospecialize(ex::Any))
        isa(ex, Expr) || return ex
        ex.head in (:->, :function) || (ex.head === :(=) && is_method_signature(ex.args[1])) ? nothing :
            Expr(ex.head, map(without_functions, ex.args)...)
    end

    # `[:A, :B, :c]` for `A.B.c` or `[:c]` for `c`; `nothing` for anything else.
    function global_path(@nospecialize(ex))
        isa(ex, Symbol) && return [ex]
        isexpr(ex, :., 2) || return nothing
        a, b = (ex::Expr).args
        isa(b, QuoteNode) && isa(b.value, Symbol) || return nothing
        prefix = global_path(a)
        return prefix === nothing ? nothing : push!(prefix, b.value::Symbol)
    end

    # The value of the global `path` in `mod` at `world`, or `UnboundGlobal()`.
    function global_path_value(world::UInt, mod::Module, path::AbstractVector{Symbol})
        value = mod
        for name in path
            isa(value, Module) && Base.invoke_in_world(world, isdefinedglobal, value, name) || return UnboundGlobal()
            value = Base.invoke_in_world(world, getglobal, value, name)
        end
        return value
    end

    """Return whether `mod` belongs to `Base` or `Core`."""
    in_base(mod::Module) = Base.moduleroot(mod) in (Base, Core)

    """Return whether `callee` is a bound function, type or object from outside `Base` and `Core`."""
    function is_revisable(@nospecialize(callee::Any))
        described = callee isa Type ? Base.unwrap_unionall(callee) : typeof(callee)
        return !(callee isa UnboundGlobal) && described isa DataType && !in_base(parentmodule(described))
    end

    """Return whether an assignment with these `call_paths` can call the object `callee`, which it reads at `path`."""
    may_call(call_paths::Union{Nothing,AbstractSet{Vector{Symbol}}}, path::AbstractVector{Symbol}, @nospecialize(callee::Any)) =
        call_paths !== nothing && (callee isa Function || path in call_paths)

    const CallWorlds = @NamedTuple{receiver::Type, seen::UInt, latest::UInt}

    """
    Return whether a call of `callee` can run other code at world `latest` than at world `seen`.
    Julia ends the validity of compiled code when a method or constant that it uses changes, so
    this covers the functions that `callee` calls, as far as inference resolved the calls.
    """
    function runs_changed_code(@nospecialize(callee::Any), seen::UInt, latest::UInt,
            checks::AbstractDict{CallWorlds,Bool})
        seen == latest && return false
        is_revisable(callee) || return false
        receiver = callee isa Type ? Type{<:callee} : typeof(callee)
        return get!(checks, (; receiver, seen, latest)) do
            calls_changed(Tuple{receiver,Vararg{Any}}, seen, latest) ||
                calls_changed(Tuple{typeof(Core.kwcall),Any,receiver,Vararg{Any}}, seen, latest)
        end
    end

    """Check for replaced methods or invalidated compiled calls matching `signature`."""
    function calls_changed(@nospecialize(signature::Type), seen::UInt, latest::UInt)
        before = methods_at(signature, seen)
        isempty(before) && return false
        after = methods_at(signature, latest)
        # A method that was replaced or deleted is no longer in the table.
        issubset(before, after) || return true
        extended = length(after) > length(before)
        for method in before, instance in Base.specializations(method)
            instance = instance::Core.MethodInstance
            compiled = false
            if isdefined(instance, :cache)
                code = instance.cache
                while true
                    if code.min_world <= seen <= code.max_world
                        code.max_world < latest && return true
                        compiled = true
                    end
                    isdefined(code, :next) || break
                    code = code.next
                end
            end
            # A new method can take over a compiled call and leave its code valid.
            if extended && compiled
                previous = Base._which(instance.specTypes; world=seen, raise=false)
                previous !== nothing && previous.method === method || continue
                target = Base._which(instance.specTypes; world=latest, raise=false)
                (target === nothing || target.method !== method) && return true
            end
        end
        return false
    end

    """Find methods outside `Base` and `Core` matching `signature` at `world`."""
    function methods_at(@nospecialize(signature::Type), world::UInt)
        reached = Set{Method}()
        matches = Base._methods_by_ftype(signature, -1, world)
        matches === nothing && return reached
        for match in matches::Vector{Any}
            method = (match::Core.MethodMatch).method
            in_base(method.module) || push!(reached, method)
        end
        return reached
    end

    """
    Find top-level assignments, type definitions and method signatures in the order in which the packages evaluate them.
    """
    function global_assignments(packages::AbstractVector{PkgData})
        assignments = GlobalAssignment[]
        for pkgdata in packages
            visited = BitSet()
            for idx in eachindex(pkgdata.fileinfos)
                add_file_assignments!(assignments, visited, pkgdata, idx)
            end
        end
        return assignments
    end

    """
    Append the assignments and definitions of the file at `idx`.
    Read each file that it includes at the position of the `include` line. Skip the files in `visited`.
    """
    function add_file_assignments!(assignments::AbstractVector{GlobalAssignment}, visited::AbstractSet{Int},
            pkgdata::PkgData, idx::Int)::Nothing
        idx in visited && return nothing
        push!(visited, idx)
        file = String(srcfiles(pkgdata)[idx])
        inclusion = fileinfo(pkgdata, idx)
        defaultmode = default_revise_mode(pkgdata)
        for (mod, exs_infos) in inclusion.mod_exs_infos
            evaluates = revise_mode(mod, defaultmode) in (:eval, :evalassign)
            for (rex, definitions) in exs_infos
                reads = assignment_reads(rex.ex)
                defines_type_or_method = reads === nothing
                if defines_type_or_method
                    reads = type_reads(rex.ex, mod, definitions)
                    reads === nothing && (reads = method_reads(rex.ex, definitions))
                end
                if reads === nothing || !defines_type_or_method
                    for (path, destination) in add_include_targets!(Tuple{String,Module}[], pkgdata, file, mod, rex.ex)
                        runs_include(pkgdata, file, mod, rex, path, destination) || continue
                        for child in fileindices(pkgdata, path)
                            includemodule(pkgdata, child) === destination &&
                                add_file_assignments!(assignments, visited, pkgdata, child)
                        end
                    end
                end
                evaluates && reads !== nothing && !isempty(reads) || continue
                runs = !defines_type_or_method && isexpr(unwrap(rex.ex), :const) && !assigns_function(rex.ex)
                call_paths = runs ? Set{Vector{Symbol}}() : nothing
                if call_paths !== nothing && !add_call_paths!(call_paths, rex.ex)
                    call_paths = nothing
                end
                push!(assignments, GlobalAssignment(mod, exs_infos, rex, pkgdata, file, reads, call_paths, defines_type_or_method))
            end
        end
        return nothing
    end

    """
    Return whether the `include` of `path` into `destination` in the line `rex` of `file` fixes when the file ran.
    An `include` inside a function, such as a `do` block, counts only if no line includes the file directly.
    """
    function runs_include(pkgdata::PkgData, file::AbstractString, mod::Module, rex::RelocatableExpr,
            path::AbstractString, destination::Module)::Bool
        includes_directly(includer::AbstractString, owner::Module, line::RelocatableExpr) =
            (path, destination) in add_include_targets!(Tuple{String,Module}[], pkgdata, includer, owner, without_functions(line.ex))
        return includes_directly(file, mod, rex) || !any(zip(srcfiles(pkgdata), pkgdata.fileinfos)) do (other, inclusion)
            any(includes_directly(other, owner, line) for (owner, exs_infos) in inclusion.mod_exs_infos for line in keys(exs_infos))
        end
    end

    """
    Return the added and removed lines of each edited file.
    Each entry identifies the module, the direction of the edit and the file's old and new source.
    """
    function edited_lines(parsed::AbstractVector{<:Tuple{PkgData,String,Int,Any,ModuleExprsInfos,Bool}})
        edits = @NamedTuple{mod::Module, rex::RelocatableExpr, added::Bool, file::Retraction}[]
        for (pkgdata, name, idx, mod_exs_infos_new, mod_exs_infos_old, _) in parsed
            mod_exs_infos_new isa ModuleExprsInfos || continue
            file = Retraction(pkgdata, name, idx, mod_exs_infos_old, mod_exs_infos_new)
            for (lines, others, added) in ((mod_exs_infos_old, mod_exs_infos_new, false), (mod_exs_infos_new, mod_exs_infos_old, true))
                for (mod, exs_infos) in lines, rex in keys(exs_infos)
                    haskey(get(others, mod, empty_exs_infos), rex) || push!(edits, (; mod, rex, added, file))
                end
            end
        end
        return edits
    end

    """
    Return the value of an import origin that can be resolved without loading a package.
    Return `UnboundGlobal()` if the origin cannot be resolved.
    """
    function origin_value(world::UInt, mod::Module, origin::AbstractVector{Symbol})
        if first(origin) !== :.
            name = first(origin)
            root = name === :Base ? Base : name === :Core ? Core : Base.moduleroot(mod)
            nameof(root) === name || return UnboundGlobal()
            return global_path_value(world, root, @view(origin[2:end]))
        end
        dots = something(findfirst(!=(:.), origin), length(origin) + 1) - 1
        root = mod
        for _ in 2:dots
            root = parentmodule(root)
        end
        return global_path_value(world, root, @view(origin[dots+1:end]))
    end

    """Return whether unchanged lines of the package still bind all `removed` names in `mod`."""
    function imports_stay_bound(removed::AbstractSet{Symbol}, mod::Module, file::Retraction, edited_files::AbstractVector{Retraction})::Bool
        kept, reestablished = Set{Symbol}(), Set{Symbol}()
        retract_assigns = revise_mode(mod, default_revise_mode(file.pkgdata)) in (:eval, :evalassign)
        old_lines = get(file.mod_exs_infos_old, mod, empty_exs_infos)
        new_lines = get(file.mod_exs_infos_new, mod, empty_exs_infos)
        add_bindings_from_edit!(kept, reestablished, old_lines, new_lines, retract_assigns)
        issubset(removed, kept) && return true
        add_names_bound_elsewhere!(kept, reestablished, removed, file.pkgdata, file.idx, mod, edited_files, retract_assigns)
        return issubset(removed, kept)
    end

    """
    Return whether the edited lines can change a global that other lines read.
    An added import cannot if its name already has the value at the import's origin.
    A removed import cannot if its name is unbound, another line binds it or the fallback export has the same value.
    """
    function rebinds_globals(edits::AbstractVector{<:NamedTuple})::Bool
        world = Base.get_world_counter()
        added_names = Set{Tuple{Module,Symbol}}()
        for (; mod, rex, added) in edits
            statement = unwrap(rex.ex)
            isexpr(statement, :import) ||
                (isexpr(statement, :using) && all(arg -> isexpr(arg, :(:)), statement.args)) || return true
            added || continue
            changes_binding = any_import_binding(statement) do name, prefix, path
                current = global_path_value(world, mod, [name])
                origin = Symbol[prefix...; path...]
                push!(added_names, (mod, name))
                return current isa UnboundGlobal || origin_value(world, mod, origin) !== current
            end
            changes_binding && return true
        end
        candidates = Dict{Tuple{Retraction,Module},Set{Symbol}}()
        for (; mod, rex, added, file) in edits
            added && continue
            any_import_binding(unwrap(rex.ex)) do name, _prefix, _path
                current = global_path_value(world, mod, [name])
                (current isa UnboundGlobal || (mod, name) in added_names) && return false
                exporter = implicit_export_source(mod, name)
                exporter !== nothing && global_path_value(world, exporter, [name]) === current && return false
                push!(get!(Set{Symbol}, candidates, (file, mod)), name)
                return false
            end
        end
        isempty(candidates) && return false
        edited_files = unique(edit.file for edit in edits)
        return any(candidates) do ((file, mod), removed)
            !imports_stay_bound(removed, mod, file, edited_files)
        end
    end

    """
    Load the lines of the edited packages and of the packages that use them. Return these packages in load order.
    A package that nobody has edited can hold its source in its precompile cache alone.
    """
    function load_dependent_sources!(parsed::AbstractVector{<:Tuple{PkgData,String,Int,Any,ModuleExprsInfos,Bool}})
        affected = Set(PkgId(pkgdata) for (pkgdata, _, _, _, _, _) in parsed)
        dependents = PkgData[]
        for pkgdata in packages_in_load_order()
            id = PkgId(pkgdata)
            id in affected || any(in(affected), pkgdata.requirements) || continue
            push!(affected, id)
            push!(dependents, pkgdata)
            for (file, inclusion) in zip(srcfiles(pkgdata), pkgdata.fileinfos)
                is_requires_file(file) || isempty(inclusion.cachefile) || !is_not_populated(inclusion) ||
                    try_parse_from_cache!(pkgdata, file, inclusion)
            end
        end
        return dependents
    end

    """
    Extract the signature of each type and method that reads a global which the revision can change.
    These globals are the ones that an edited line binds, the constants that a function from outside
    `Base` computes, and the globals that read one of them.
    `packages` holds the edited packages and the packages that use them. `edits` holds the edited lines.
    Extraction reads the current value of a global. So the old signatures, which the revision
    deletes, are lost once the global changes.
    Return the lines that Revise could not read. They matter only if the revision then changes one of their globals.
    """
    function extract_dependent_sigs!(packages::AbstractVector{PkgData}, edits::AbstractVector{<:NamedTuple})::UnreadableLines
        unreadable = UnreadableLines()
        rebound = Set{Symbol}()
        world = Base.get_world_counter()
        for edit in edits
            add_bound_names!(rebound, edit.rex.ex)
            statement = unwrap(edit.rex.ex)
            add_imported_names!(rebound, statement)
            edit.added && isexpr(statement, :using) || continue
            for argument in statement.args
                isexpr(argument, :.) || continue
                source = origin_value(world, edit.mod, Symbol[argument.args...])
                source isa Module || continue
                for name in names(source)
                    Base.isexported(source, name) && push!(rebound, name)
                end
            end
        end
        for (; mod, exs_infos, rex, file, reads, call_paths, defines_type_or_method) in global_assignments(packages)
            # An edited function can change each constant that it computes, also through other functions.
            function can_change(path::AbstractVector{Symbol})
                any(in(rebound), path) && return true
                callee = call_paths === nothing ? UnboundGlobal() : global_path_value(world, mod, path)
                return may_call(call_paths, path, callee) && is_revisable(callee)
            end
            any(can_change, reads) || continue
            add_bound_names!(rebound, rex.ex)
            defines_type_or_method && exs_infos[rex] === nothing || continue
            line = ExprsInfos(rex => nothing)
            try
                instantiate_sigs!(ModuleExprsInfos(mod => line))
                exs_infos[rex] = line[rex]
            catch err
                err isa InterruptException && rethrow()
                bt = catch_backtrace()
                log_caught(err, bt, "ExtractSigsFailed"; file, deltainfo=(mod, rex))
                unreadable[(; mod, rex)] = StaleMethodError(err, bt)
            end
        end
        return unreadable
    end

    """
    Read the old signatures that the edited globals fix, before those globals change.
    Return unreadable lines and whether an import edit can change a binding.
    """
    function read_old_signatures!(parsed::AbstractVector{<:Tuple{PkgData,String,Int,Any,ModuleExprsInfos,Bool}})
        edits = edited_lines(parsed)
        rebinds_globals(edits) || return (; unreadable=UnreadableLines(), imports_changed=false)
        imports_changed = any(edit -> isexpr(unwrap(edit.rex.ex), (:import, :using)), edits)
        unreadable = extract_dependent_sigs!(load_dependent_sources!(parsed), edits)
        return (; unreadable, imports_changed)
    end

    """
    Reevaluate tracked assignments, type definitions and method definitions in load order when a dependency changes.
    Compare current bindings with their values at `world`, before the revision.
    For a function that an assignment calls or passes on, also compare the code that it runs.
    Use `evaluated_world` for new expressions evaluated during this revision.
    `redefined_world` is the world after the methods that dispatch on `handled_types` were evaluated again.
    Leave the error of a line that still waits in `pass` to the retry that evaluates it.
    """
    function reeval_dependent_assignments!(revision_errors::AbstractVector{Tuple{PkgData,String}},
            parsed::AbstractVector{<:Tuple{PkgData,String,Int,Any,ModuleExprsInfos,Bool}}, handled_types::AbstractSet{<:Type},
            world::UInt, evaluated_world::UInt, redefined_world::UInt, worker_ps::AbstractVector;
            pass::Union{Nothing,RevisionPass}=nothing,
            fresh::AbstractSet{Tuple{Module,RelocatableExpr}}=fresh_expressions(parsed))
        pass !== nothing && pass.interrupt && return revision_errors
        survivors = IdSet{Union{Method,Type}}()   # duplicate definitions a deleted method had replaced
        Base.get_world_counter() == world && return revision_errors
        rebound = !isempty(handled_types) || (pass !== nothing && pass.imports_changed) ||
            any(((_, rex),) -> assignment_reads(rex.ex) !== nothing, fresh)
        failures = Tuple{Any,Any}[]   # `(err, bt)`; the first is thrown at the end under `rethrow_errors[]`
        checks = Dict{CallWorlds,Bool}()
        function report!(pkgdata::PkgData, file::AbstractString, err::Exception, @nospecialize(bt::Any))
            push!(revision_errors, (pkgdata, file))
            queue_errors[(pkgdata, file)] = (err, bt)
            push!(failures, (err, bt))
            return nothing
        end
        for (; mod, exs_infos, rex, pkgdata, file, reads, call_paths, defines_type_or_method) in global_assignments(packages_in_load_order())
            defines_type_or_method && !rebound && continue
            seen = (mod, rex) in fresh ? evaluated_world : world
            latest = Base.get_world_counter()
            # A redefined type already re-evaluated the types that hold it and the methods that dispatch
            # on it. Those that name it through an alias read the old type then, unless the alias was
            # already recomputed.
            already_replayed = defines_type_or_method && pass !== nothing &&
                (; expressions=exs_infos, expression=rex) in pass.replayed
            function changed(path::AbstractVector{Symbol})
                before, after = global_path_value(seen, mod, path), global_path_value(latest, mod, path)
                before === after && return may_call(call_paths, path, before) && runs_changed_code(before, seen, latest, checks)
                return !(already_replayed && before isa Type && before in handled_types &&
                    global_path_value(redefined_world, mod, path) === after)
            end
            any(changed, reads) || continue
            rebound = true
            with_logger(_debug_logger) do
                @debug "ReevalAssignment" _group="Action" time=time() deltainfo=(mod, rex)
                try
                    if defines_type_or_method && (old = get(exs_infos, rex, nothing)) !== nothing
                        for info in old
                            info isa SigInfo && handle_method_deletion!(info, rex, survivors, latest)
                        end
                    end
                    newexinfos, _, thunk = eval_with_signatures(mod, rex.ex; mode=:eval)
                    exs_infos[rex] = newexinfos
                    replay_on_workers(mod, isexpr(thunk, :thunk) ? thunk : rex.ex)
                    stale = pass === nothing ? nothing : get(pass.unreadable, (; mod, rex), nothing)
                    if stale !== nothing
                        stale_methods[(pkgdata, file)] = stale
                        report!(pkgdata, file, stale, stale.backtrace)
                    end
                catch err
                    # A later revision sees the deleted expression as new and evaluates it again.
                    delete!(exs_infos, rex)
                    bt = catch_backtrace()
                    log_caught(err, bt, "ReevalAssignmentFailed"; deltainfo=(mod, rex))
                    interrupted = err isa InterruptException
                    interrupted && pass !== nothing && (pass.interrupt = true)
                    # The retry of a waiting line evaluates it again and reports its error.
                    if pass === nothing || interrupted || !is_waiting(pass, mod, rex)
                        pass === nothing || push!(pass.dropped, (; mod, rex))
                        report!(pkgdata, file, err, bt)
                    end
                end
            end
            pass !== nothing && pass.interrupt && break
        end
        isempty(survivors) || redefine_bindings!(revision_errors, survivors, IdSet{Type}(), Base.get_world_counter(), worker_ps)
        isempty(failures) || throw_deferred(first(failures)...)
        return revision_errors
    end
else
    read_old_signatures!(::AbstractVector{<:Tuple{PkgData,String,Int,Any,ModuleExprsInfos,Bool}}) =
        (; unreadable=UnreadableLines(), imports_changed=false)
    reeval_dependent_assignments!(revision_errors::AbstractVector{Tuple{PkgData,String}},
            ::AbstractVector{<:Tuple{PkgData,String,Int,Any,ModuleExprsInfos,Bool}}, ::AbstractSet{<:Type},
            ::UInt, ::UInt, ::UInt, ::AbstractVector; pass::Union{Nothing,RevisionPass}=nothing,
            fresh::AbstractSet{Tuple{Module,RelocatableExpr}}=Set{Tuple{Module,RelocatableExpr}}()) =
        revision_errors
end

# Extract the singleton function instance from a method signature `Tuple{typeof(f), ...}`.
# Returns `nothing` for constructors (`Type{T}`) or callable objects with no singleton instance.
function sig_function(@nospecialize(sig))
    ft = Base.unwrap_unionall(sig)
    ft isa DataType && !isempty(ft.parameters) || return nothing
    F = Base.unwrap_unionall(ft.parameters[1])
    (F isa DataType && isdefined(F, :instance)) || return nothing
    return F.instance
end

# Collect the set of method signatures defined by the `SigInfo`s in `exs_infos`.
function sigset(exs_infos::ExprsInfos)
    sigs = Set{Any}()
    for (_, exinfos) in exs_infos
        exinfos === nothing && continue
        for exinfo in exinfos
            exinfo isa SigInfo || continue
            push!(sigs, exinfo.sig)
        end
    end
    return sigs
end

# Issue #239. An accidental definition such as
#     foo() = iterate(x)        # intends to call Base.iterate
#     iterate(x::Foo) = ...     # OOPS: defines a *new* `MyMod.iterate`, shadowing Base.iterate
# creates a module-local `iterate` that shadows the imported one, and `foo`
# binds to it. When the user corrects it to `Base.iterate(x::Foo) = ...`, Revise
# deletes the wrong method, but the now-methodless `MyMod.iterate` binding
# lingers; unqualified references keep resolving to it, so the package stays
# broken until the session is restarted.
#
# This shadowing can only happen for a name that was implicitly in scope; an
# explicit import errors when code like the above is encountered. Thus if an
# edit (a) *empties* a module-owned function binding and (b) adds a method to a
# *different* function of the same name that is implicitly in scope, we take a
# stab at guessing user-intent and make the change. Because this involves
# inference on Revise's part, we log this with an `@info`.
#
# Requires binding partitions (Julia 1.12+): earlier, function bindings are
# `const` and cannot be reassigned, and `delete_binding` does not exist.
# This 1.12+ feature is not hidden behind a check on `__bpart__`, as that
# focuses on type-redefinition.
function realias_orphaned_bindings!(mod_exs_infos_new::ModuleExprsInfos,
                                    mod_exs_infos_old::ModuleExprsInfos)
    Base.VERSION >= v"1.12.0-DEV.2047" || return nothing
    repaired = Tuple{Module,Symbol,Module}[]
    with_logger(_debug_logger) do
        for (mod, exs_infos_old) in mod_exs_infos_old
            oldsigs = sigset(exs_infos_old)
            newsigs = sigset(get(mod_exs_infos_new, mod, empty_exs_infos))
            # (b) functions that gained a method this revision, indexed by name
            added = Dict{Symbol,Any}()
            for s in newsigs
                s in oldsigs && continue
                f = sig_function(s)
                f === nothing && continue
                added[nameof(f)] = f
            end
            isempty(added) && continue
            # (a) functions that lost a method this revision and are now empty + module-owned
            for s in oldsigs
                s in newsigs && continue
                fdel = sig_function(s)
                fdel === nothing && continue
                isempty(methods(fdel)) || continue       # still has methods => not orphaned
                parentmodule(fdel) === mod || continue    # only repair bindings this module owns
                n = nameof(fdel)
                fadd = get(added, n, nothing)
                (fadd === nothing || fadd === fdel) && continue
                # Only repair when `fadd` was implicitly in scope (an export of a module `mod`
                # bare-`using`s, including Base/Core): that is the sole situation that can
                # produce this shadow, so re-importing reproduces the original implicit scope.
                src = implicit_import_source(mod, n, fadd)
                src === nothing && continue
                # `delete_binding` clears the orphan; `using src: n` re-establishes the import.
                # A bare `delete_binding` is not enough: implicit-import fallthrough after
                # deletion is not yet implemented, so `n` would resolve to `UndefVarError`.
                # TODO: replicate to distributed workers (cf. `delete_method_by_sig`).
                # See https://github.com/timholy/Revise.jl/pull/1056#discussion_r3338811301
                try
                    Base.delete_binding(mod, n)
                    usestmt = Expr(:using, Expr(:(:), Expr(:., fullname(src)...), Expr(:., n)))
                    Core.eval(mod, usestmt)
                    @debug "RealiasOrphan" _group="Action" time=time() deltainfo=(mod, n, src)
                    push!(repaired, (mod, n, src))
                catch err
                    handle_caught(err, catch_backtrace(), "RealiasOrphanFailed"; deltainfo=(mod, n))
                end
            end
        end
    end
    # Surface the repair to the user. Unlike method deletion/redefinition (logged only at
    # `@debug`), this is a binding mutation Revise infers — it does not correspond 1:1 to a
    # source edit the user made — so it is worth an `@info`.
    for (mod, n, src) in repaired
        @info "Revise re-imported `$n` into `$mod` from `$src`, repairing an orphaned binding (issue #239)"
    end
    return nothing
end

# If `n` is implicitly in scope in `mod` — an export of a module `mod` brings in via a bare
# `using` (including the implicit `Base`/`Core`) — and that export is the function `f`, return
# the module supplying it; otherwise `nothing`. This is precisely the condition under which an
# unqualified `n(x::T) = ...` definition shadows `f` with a new module-local binding (#239).
function implicit_import_source(mod::Module, n::Symbol, @nospecialize(f))
    for used in ccall(:jl_module_usings, Any, (Any,), mod)::Vector{Any}
        used isa Module || continue
        Base.isexported(used, n) || continue
        isdefined(used, n) || continue
        getglobal(used, n) === f && return used
    end
    return nothing
end

"""
    Revise.revise_file_now(pkgdata::PkgData, file)

Process revisions to `file`. This parses `file` and computes an expression-level diff
between the current state of the file and its most recently evaluated state.
It then deletes any removed methods and re-evaluates any changed expressions.
Note that generally it is better to use [`revise`](@ref) as it properly handles methods
that move from one file to another.

`id` must be a key in [`Revise.pkgdatas`](@ref), and `file` a key in
`Revise.pkgdatas[id].fileinfos`. A file `include`d into several modules has one
`FileInfo` per inclusion (issue #730); all are revised unless the index `idx` of one
of them is given.
"""
function revise_file_now(pkgdata::PkgData, file)
    # @assert !isabspath(file)
    indices = fileindices(pkgdata, file)
    if isempty(indices)
        println("Revise is currently tracking the following files in $(PkgId(pkgdata)): ", srcfiles(pkgdata))
        error(file, " is not currently being tracked.")
    end
    for i in indices
        revise_file_now(pkgdata, file, i)
    end
    nothing
end

function revise_file_now(pkgdata::PkgData, file, idx::Int)
    reeval_list = IdSet{Union{Method,Type}}()
    handled_types = IdSet{Type}()
    world = Base.get_world_counter()
    mod_exs_infos_new, mod_exs_infos_old = handle_deletions(pkgdata, file, idx, reeval_list, handled_types, world)
    if mod_exs_infos_new != nothing
        _, includes = eval_new!(mod_exs_infos_new, mod_exs_infos_old)
        realias_orphaned_bindings!(mod_exs_infos_new, mod_exs_infos_old)   # issue #239
        fi = fileinfo(pkgdata, idx)
        pkgdata.fileinfos[idx] = FileInfo(mod_exs_infos_new, fi)
        maybe_add_includes_to_pkgdata!(pkgdata, file, includes; eval_now=true)
    end
    nothing
end

"""
    Revise.errors()

Report the errors represented in [`Revise.queue_errors`](@ref).
Errors are automatically reported the first time they are encountered, but this function
can be used to report errors again.
"""
errors(revision_errors=keys(queue_errors)) = frozen(_errors, revision_errors)

function _errors(revision_errors)
    printed = Set{eltype(revision_errors)}()
    for item in revision_errors
        item in printed && continue
        push!(printed, item)
        pkgdata, file = item
        (err, bt) = queue_errors[(pkgdata, file)]
        fullpath = joinpath(basedir(pkgdata), file)
        if (err isa ReviseEvalException || err isa StaleCacheError ||
            (err isa SignatureExtractionError && captured_stacktrace(err) !== nothing))
            @error "Failed to revise $fullpath" exception=(err, nothing)
        else
            @error "Failed to revise $fullpath" exception=(err, trim_toplevel!(bt))
        end
    end
end

"""
    Revise.retry()

Attempt to perform previously-failed revisions. This can be useful in cases of order-dependent errors.
"""
retry() = frozen(_retry)

function _retry()
    @lock revise_lock begin
        for k in keys(queue_errors)
            push!(revision_queue, k)
        end
    end
    revise()
end

"""
Find the type-equal method for `key` at `world`.
Return `nothing` if the method table has no exact match.
"""
function resolve_signature_method(key::MethodInfoKey, world::UInt)
    signature = key.sig
    matches = Base._methods_by_ftype(signature, key.mt, -1, world)
    matches === nothing && return nothing
    for match in matches
        method = (match::Core.MethodMatch).method
        signature <: method.sig && method.sig <: signature && return method
    end
    return nothing
end

# A duplicate signature only matters when its package is actually precompiled: the
# "Method overwriting is not permitted during Module precompilation" failure cannot
# occur for `Main`/`includet` code (never precompiled) or for `__precompile__(false)`
# packages (no cache is ever written). `Base.isprecompiled` is unusable here because a
# package under active Revise development always has a stale cache; the mere existence
# of a cache file distinguishes a precompilable package from one that opts out.
function in_precompilable_package(m::Method)
    root = Base.moduleroot(m.module)
    root === Main && return false
    pkgid = Base.PkgId(root)
    pkgid.name == "Main" && return false
    return !isempty(Base.find_all_in_cache_path(pkgid))
end

# Recompute `duplicated_signatures` from the current tracking data and return the keys
# that are newly duplicated relative to the previous state.
function update_duplicated_signatures!(world::UInt)
    current = Dict{MethodInfoKey,Vector{LineNumberNode}}()
    for (key, locdefs) in CodeTracking.method_info
        isa(locdefs, Vector{Tuple{LineNumberNode,Expr}}) || continue
        length(locdefs) > 1 || continue
        m = resolve_signature_method(key, world)
        m === nothing && continue
        in_precompilable_package(m) || continue
        current[key] = LineNumberNode[ld[1] for ld in locdefs]
    end
    newly = MethodInfoKey[key for key in keys(current) if !haskey(duplicated_signatures, key)]
    empty!(duplicated_signatures)
    merge!(duplicated_signatures, current)
    return newly
end

# Append a human-readable description of one duplicated signature to `io`.
function report_duplicate_signature(io::IO, key::MethodInfoKey, lnns, world::UInt)
    m = resolve_signature_method(key, world)
    if m !== nothing
        try
            Base.show_tuple_as_call(io, m.name, m.sig)
        catch
            print(io, key.sig)
        end
    else
        print(io, key.sig)
    end
    println(io)
    for ln in lnns
        println(io, "    ", location_string((ln.file, ln.line)))
    end
    return io
end

function warn_duplicated_signatures(newly::Vector{MethodInfoKey}, world::UInt)
    isempty(newly) && return nothing
    io = IOBuffer()
    for key in newly
        print(io, "  ")
        report_duplicate_signature(io, key, duplicated_signatures[key], world)
    end
    @warn """The following method(s) are defined in more than one location. They work now, but \
the next precompilation will fail with "Method overwriting is not permitted during Module \
precompilation". Delete the redundant definition(s):
$(String(take!(io)))Use `Revise.duplicate_methods()` to report these again.
Your prompt color may be yellow until the duplicates are resolved."""
    return nothing
end

"""
    Revise.duplicate_methods()

Report the method signatures currently defined in more than one place within a
precompilable package (see [`Revise.duplicated_signatures`](@ref)). Such duplicates
evaluate successfully in the running session but cause the next precompilation to fail
with "Method overwriting is not permitted during Module precompilation". Delete the
redundant definition(s) to resolve. Duplicates are reported automatically the first time
they are detected; this function reports them again.
"""
function duplicate_methods()
    isempty(duplicated_signatures) && return nothing
    world = Base.get_world_counter()
    io = IOBuffer()
    for (key, lnns) in duplicated_signatures
        print(io, "  ")
        report_duplicate_signature(io, key, lnns, world)
    end
    @warn "The following method(s) are defined in more than one location and will fail precompilation:\n$(String(take!(io)))"
    return nothing
end

"""
Return file indices in the include order inferred from stored and pending source.
Place an inclusion with no known parent after its previous neighbor.
"""
function include_order(pkgdata::PkgData, current::AbstractDict{Tuple{String,Int},ModuleExprsInfos})
    order = Int[]
    visited = Set{Int}()
    for idx in eachindex(pkgdata.fileinfos)
        idx in visited && continue
        reached = include_order!(Int[], visited, pkgdata, current, idx)
        previous = something(findfirst(==(idx - 1), order), 0)
        splice!(order, (previous + 1):previous, reached)
    end
    return order
end

"""
Return the include order of `pkgdata`, with the pending sources of `entries`.
Return `nothing` and log the error when the scan of its sources fails, or throw it if `pass.throw`.
"""
function scan_include_order(pass::RevisionPass, pkgdata::PkgData, entries::AbstractVector{RevisionEntry})::Union{Nothing,Vector{Int}}
    current = Dict{Tuple{String,Int},ModuleExprsInfos}(
        (entry.file, entry.idx) => entry.mod_exs_infos for entry in entries if entry.pkgdata === pkgdata)
    try
        return include_order(pkgdata, current)
    catch err
        handle_caught(err, catch_backtrace(), "IncludeOrderScanFailed"; throw = pass.throw || isa(err, InterruptException))
        @error "scan for the include order of $(PkgId(pkgdata)) failed; its files keep their recorded order" exception=(err, catch_backtrace())
        return nothing
    end
end

"""
Sort the files of the packages in `pass.reincluded` by include order.
A revision records the files that it includes last, and later steps evaluate lines in recorded order.
"""
function sort_inclusions!(pass::RevisionPass)::Nothing
    for pkgdata in pass.reincluded
        order = scan_include_order(pass, pkgdata, pass.worklist)
        (order === nothing || issorted(order)) && continue
        permute!(srcfiles(pkgdata), order)
        permute!(pkgdata.fileinfos, order)
        position = invperm(order)
        package_entries = view(pass.worklist, findall(entry -> entry.pkgdata === pkgdata, pass.worklist))
        for entry in package_entries
            entry.idx = position[entry.idx]
        end
        sort!(package_entries; by=entry -> entry.idx)
    end
    empty!(pass.reincluded)
    return nothing
end

"""Append file indices in depth-first include order. Visit each inclusion once."""
function include_order!(order::AbstractVector{Int}, visited::AbstractSet{Int}, pkgdata::PkgData,
                        current::AbstractDict{Tuple{String,Int},ModuleExprsInfos}, idx::Int)
    idx in visited && return order
    push!(visited, idx)
    push!(order, idx)
    file = srcfiles(pkgdata)[idx]
    for (path, mod) in ordered_include_targets(pkgdata, file, source_view(pkgdata, file, idx, current))
        for j in fileindices(pkgdata, path)
            includemodule(pkgdata, j) === mod && include_order!(order, visited, pkgdata, current, j)
        end
    end
    return order
end

# Parse and apply the deletions for `file` at `idx`, then evaluate it at its position
# in the package's include order: after the entries of the worklist that precede it
# in that order, so it can use what they define in this pass, and before those that
# follow it. When nothing pending precedes it, it is evaluated at once, before the rest
# of the file that `include`s it (position `p`).
function schedule_include!(pass::RevisionPass, pkgdata::PkgData, file::AbstractString, idx::Int, p::Int)
    pr, mod_exs_infos_old, fileok = parse_for_revision(pkgdata, file, idx)
    pr.donotparse && return nothing
    mod_exs_infos_new = pr.success ? pr.modexinfos : nothing
    delete_for_revision(pkgdata, file, idx, mod_exs_infos_new, mod_exs_infos_old, fileok,
                        pass.reeval_list, pass.handled_types, pass.world, pass.predictions)
    mod_exs_infos_new === nothing && return nothing
    entry = RevisionEntry(pkgdata, String(file), idx, mod_exs_infos_new, true)
    push!(pass.reincluded, pkgdata)
    order = scan_include_order(pass, pkgdata, [pass.worklist; entry])
    q = p + 1
    if order !== nothing
        rank = invperm(order)
        for j in p+1:length(pass.worklist)
            e = pass.worklist[j]
            e.pkgdata === pkgdata || continue
            rank[e.idx] > rank[idx] && break
            q = j + 1
        end
    end
    inline = all(j -> isempty(pass.worklist[j].pending), p+1:q-1)
    insert!(pass.worklist, q, entry)
    inline && evaluate_entry!(pass, entry, q)
    return nothing
end

# Evaluate the pending expressions of one file, in source order within each module,
# stopping at the first failure in a module (its later expressions may depend on the
# failed one) but going on to the file's other modules. Repeats while a module
# succeeds, since modules of one file can depend on one another in either order.
# Returns whether any expression succeeded. `p` is the entry's position in the
# worklist, after which the files it newly `include`s are scheduled.
function evaluate_entry!(pass::RevisionPass, entry::RevisionEntry, p::Int)
    (; pkgdata, file, idx, included, pending) = entry
    mod_exs_infos_new = entry.mod_exs_infos
    defaultmode = default_revise_mode(pkgdata)
    fi = fileinfo(pkgdata, idx)
    entry.round = pass.round
    progress = false
    changed = true
    while changed
        changed = false
        for (mod, exs_infos_new) in mod_exs_infos_new
            rexes = get(pending, mod, nothing)
            rexes === nothing && continue
            try
                # Allow packages to override the supplied mode
                mode = included ? :eval : revise_mode(mod, defaultmode)
                mode ∈ (:sigs, :eval, :evalmeth, :evalassign) || error("unsupported mode ", mode)
                exs_infos_old = get(fi.mod_exs_infos, mod, empty_exs_infos)
                while !isempty(rexes)
                    rex = first(rexes)
                    exinfos, includes = eval_rex(rex, exs_infos_old, mod; mode)
                    if exinfos !== nothing
                        exs_infos_new[rex] = exinfos
                    end
                    if includes !== nothing
                        maybe_add_includes_to_pkgdata!(pkgdata, file, includes; eval_now=true,
                            revise=(pd, incrp, i) -> schedule_include!(pass, pd, incrp, i, p))
                    end
                    popfirst!(rexes)
                    progress = true
                end
                delete!(pending, mod)
                changed = true
            catch e
                # Retried in later rounds; see `evaluate_worklist!`.
                entry.err, entry.bt = e, catch_backtrace()
                log_caught(e, entry.bt, "EvalFailed"; mod, file)
                pass.interrupt |= isa(e, InterruptException)
            end
        end
    end
    return progress
end

"""
Try every pending expression of the worklist. Return whether any expression succeeded.

An expression can fail because it uses a definition that a later file supplies in the same
pass; all deletions precede evaluation. Try failed expressions again after a round in which
some expression succeeded.
"""
function evaluate_rounds!(pass::RevisionPass)::Bool
    worklist = pass.worklist
    ran = false
    progress = true
    while progress && !pass.interrupt
        pass.round += 1
        progress = false
        p = 0
        while p < length(worklist)
            p += 1
            entry = worklist[p]
            # Skip entries already attempted this round (evaluated inline by
            # `schedule_include!`).
            (isempty(entry.pending) || entry.round == pass.round) && continue
            progress |= evaluate_entry!(pass, entry, p)
        end
        ran |= progress
        all(entry -> isempty(entry.pending), worklist) && break
    end
    return ran
end

"""Store the expressions of a file, and add or remove its `queue_errors` entry."""
function record_entry!(pass::RevisionPass, entry::RevisionEntry)
    (; pkgdata, file, idx, pending, err) = entry
    mod_exs_infos_new = entry.mod_exs_infos
    fi = fileinfo(pkgdata, idx)
    if isempty(pending) || isa(err, LoweringException)   # fix #877
        pkgdata.fileinfos[idx] = FileInfo(mod_exs_infos_new, fi)
    end
    if isempty(pending)
        realias_orphaned_bindings!(mod_exs_infos_new, fi.mod_exs_infos)  # issue #239
        # A failed re-evaluation of an unchanged line keeps its error.
        if (pkgdata, file) ∉ pass.revision_errors
            stale = get(stale_methods, (pkgdata, file), nothing)
            stale === nothing ? delete!(queue_errors, (pkgdata, file)) : (queue_errors[(pkgdata, file)] = (stale, stale.backtrace))
        end
    else
        if pass.interrupt && (pkgdata, file) in pass.revision_errors
            interrupted_error, _ = queue_errors[(pkgdata, file)]
            if interrupted_error isa InterruptException
                pass.throw && Base.throw(interrupted_error)
                return nothing
            end
        end
        pass.throw && Base.throw(err)
        push!(pass.revision_errors, (pkgdata, file))
        queue_errors[(pkgdata, file)] = (err, entry.bt)
    end
    return nothing
end

"""
Show the steps that follow evaluation the live source of an unfinished file: the expressions
that ran, and the unchanged ones that still wait. They would otherwise read the old source,
which puts a replaced struct or constant back.
"""
function show_live!(entry::RevisionEntry, dropped::AbstractSet{DroppedExpression})
    stored = fileinfo(entry.pkgdata, entry.idx)
    live = ModuleExprsInfos()
    for (mod, exs_infos) in entry.mod_exs_infos
        waiting = Set(get(entry.pending, mod, RelocatableExpr[]))
        known = get(stored.mod_exs_infos, mod, empty_exs_infos)
        live[mod] = ExprsInfos(rex => get(known, rex, infos) for (rex, infos) in exs_infos
                               if haskey(known, rex) || !(rex in waiting || (; mod, rex) in dropped))
    end
    entry.pkgdata.fileinfos[entry.idx] = FileInfo(live, stored)
    return nothing
end

"""Whether line `rex` of module `mod` still waits for a successful evaluation."""
is_waiting(pass::RevisionPass, mod::Module, rex::RelocatableExpr)::Bool =
    any(entry -> rex in get(entry.pending, mod, RelocatableExpr[]), pass.worklist)

"""
Put back the record `old` of a file that was shown with its live source. Keep what
re-evaluation changed: new signatures, and lines it dropped so that they evaluate again.
"""
function restore!(entry::RevisionEntry, old::FileInfo)
    live = fileinfo(entry.pkgdata, entry.idx).mod_exs_infos
    target = isempty(entry.pending) ? entry.mod_exs_infos : old.mod_exs_infos
    for (mod, exs_infos) in entry.mod_exs_infos, rex in collect(keys(exs_infos))
        haskey(target, mod) && haskey(target[mod], rex) || continue
        if haskey(live[mod], rex)
            target[mod][rex] = live[mod][rex]
        else   # re-evaluation dropped it, so that the next revision evaluates it again
            delete!(target[mod], rex)
        end
    end
    entry.pkgdata.fileinfos[entry.idx] = old
    return nothing
end

"""
Evaluate the worklist and record finished files.
Return `nothing` if every file finished.
Expose live source for unfinished files and return their previous records.
"""
function evaluate_worklist!(pass::RevisionPass)::Union{Nothing,Dict{RevisionEntry,FileInfo}}
    evaluate_rounds!(pass)
    for entry in pass.worklist
        isempty(entry.pending) && record_entry!(pass, entry)
    end
    filter!(entry -> !isempty(entry.pending), pass.worklist)
    isempty(pass.worklist) && return nothing
    stored = Dict(entry => fileinfo(entry.pkgdata, entry.idx) for entry in pass.worklist)
    foreach(entry -> show_live!(entry, pass.dropped), pass.worklist)
    return stored
end

"""
Try the unfinished files again, then restore the records of those that still fail and record
all of them.

A new line can read a constant that held a replaced type, or call a method that was not yet
bound to it, until the steps after evaluation have run. After each round, re-evaluate the
unchanged lines that read a binding the round changed. `evaluated_world` is the world after
the first evaluation, and `redefined_world` the world after the redefined types' methods were
evaluated again.
"""
function finish_worklist!(pass::RevisionPass, stored::AbstractDict{RevisionEntry,FileInfo}, evaluated_world::UInt,
        redefined_world::UInt, parsed::AbstractVector{<:Tuple{PkgData,String,Int,Any,ModuleExprsInfos,Bool}}, worker_ps::AbstractVector)
    retry = !pass.interrupt && Base.get_world_counter() > evaluated_world
    while retry && !pass.interrupt && any(entry -> !isempty(entry.pending), pass.worklist)
        fresh = fresh_expressions(parsed)
        filter!(location -> is_waiting(pass, location...), fresh)
        before = Base.get_world_counter()
        retry = evaluate_rounds!(pass)
        sort_inclusions!(pass)
        for entry in pass.worklist
            if !haskey(stored, entry)
                previous = fileinfo(entry.pkgdata, entry.idx)
                stored[entry] = previous
                for (mod, expressions) in entry.mod_exs_infos
                    known = get(previous.mod_exs_infos, mod, empty_exs_infos)
                    for rex in keys(expressions)
                        haskey(known, rex) || push!(fresh, (mod, rex))
                    end
                end
            end
            show_live!(entry, pass.dropped)
        end
        retry && __bpart__[] && reeval_dependent_assignments!(pass.revision_errors, parsed, pass.handled_types,
            before, Base.get_world_counter(), redefined_world, worker_ps; pass, fresh)
    end
    for (entry, old) in stored
        restore!(entry, old)
    end
    foreach(entry -> record_entry!(pass, entry), pass.worklist)
    for entry in pass.worklist
        (isempty(entry.pending) || entry.err === nothing) && continue
        throw_deferred(entry.err, entry.bt)
    end
    return nothing
end

"""
    revise(; throw=false)

`eval` any changes in the revision queue. See [`Revise.revision_queue`](@ref).
If `throw` is `true`, throw any errors that occur during revision or callback;
otherwise these are only logged.
"""
revise(; throw::Bool=false) = frozen(_revise; throw)

function _revise(; throw::Bool=false)
    active[] || return nothing

    # Restore relinquished watches before draining the revision queue.
    rearm_watching()
    new_extensions = Threads.atomic_xchg!(extensions_stale, false)

    @lock revise_lock begin
        have_queue_errors = !isempty(queue_errors)

        # Julia 1.12+: when bindings switch to a new type, we need to re-evaluate method
        # definitions using the new binding resolution.
        reeval_list = IdSet{Union{Method,Type}}()
        handled_types = IdSet{Type}()
        world = Base.get_world_counter()
        worker_ps = record_worker_worlds()

        # Do all the deletion first. This ensures that a method that moved from one file to another
        # won't get redefined first and deleted second.
        revision_errors = Tuple{PkgData,String}[]
        queue = sort!(collect(revision_queue); lt=pkgfileless)
        # A watcher task can queue a `PkgData` that has since been replaced in
        # `pkgdatas` (e.g., by `Revise.track` of a package whose record had been
        # dropped, as for packages baked into a sysimage — issue #685). If both the
        # stale and the current record are queued for the same file, keep only the
        # current one: each holds its own copy of the file's old signatures, and
        # processing both would delete the same methods twice.
        keep = trues(length(queue))
        for (i, (pkgdata, file)) in enumerate(queue)
            current = get(pkgdatas, PkgId(pkgdata), nothing)
            (current === nothing || current === pkgdata) && continue
            if any(((qpkgdata, qfile),) -> qpkgdata === current && qfile == file, queue)
                keep[i] = false
            end
        end
        queue = queue[keep]
        finished = eltype(revision_queue)[]
        finished_idx = Int[]
        mod_exs_infos = ModuleExprsInfos[]
        interrupt = false

        # Parse every queued file, then predict which already-defined types the new
        # code re-creates unchanged (e.g., a `@kwdef` struct whose only edit is a
        # default value — issue #1022). The prediction must precede `delete_missing!`,
        # which consults it to skip the expensive subtype-tree walk, and it must span
        # all queued files so a type moved between files is still recognized. It runs
        # only when a type deletion is actually pending, and only under `__bpart__[]`
        # (the consumer of the walk it can skip).
        predictions = TypePredictions()
        # A file `include`d into several modules has one `FileInfo` per inclusion,
        # all sharing the queued filename; each is parsed and revised independently,
        # so `idx` identifies which `FileInfo` a parse result belongs to (issue #730).
        parsed = Tuple{PkgData,String,Int,Any,ModuleExprsInfos,Bool}[]
        pending_type_deletion = false
        deferred_missing = Tuple{PkgData,String}[]
        for (pkgdata, file) in queue
            for idx in fileindices(pkgdata, file)
                try
                    pr, mod_exs_infos_old, fileok = parse_for_revision(pkgdata, file, idx)
                    pr.donotparse && continue
                    mod_exs_infos_new = pr.success ? pr.modexinfos : nothing
                    if fileok
                        delete!(missing_file_times, (pkgdata, file))
                    else
                        # The file may be missing only transiently (e.g., mid-rewrite by a
                        # code generator). Within the grace period, leave it queued and
                        # untouched; see `missing_file_grace`.
                        tfirst = get!(missing_file_times, (pkgdata, file), time())
                        if time() - tfirst < missing_file_grace[]
                            push!(deferred_missing, (pkgdata, file))
                            continue
                        end
                    end
                    pending_type_deletion |= __bpart__[] && has_pending_type_deletion(mod_exs_infos_new, mod_exs_infos_old)
                    push!(parsed, (pkgdata, file, idx, mod_exs_infos_new, mod_exs_infos_old, fileok))
                catch err
                    handle_caught(err, catch_backtrace(), "ParseFailed"; throw, file)
                    interrupt |= isa(err, InterruptException)
                    push!(revision_errors, (pkgdata, file))
                    queue_errors[(pkgdata, file)] = (err, catch_backtrace())
                end
            end
        end
        if pending_type_deletion
            with_logger(_debug_logger) do
                for (_pkgdata, _file, _idx, mod_exs_infos_new, mod_exs_infos_old, _fileok) in parsed
                    mod_exs_infos_new isa ModuleExprsInfos || continue
                    predict_changes!(predictions, mod_exs_infos_new, mod_exs_infos_old)
                end
            end
        end

        # Do not evaluate files whose inclusions are being removed.
        orphans = orphaned_includes(parsed; throw)
        if !isempty(orphans)
            filter!(parsed) do entry
                pkgdata, file, idx = entry[1], entry[2], entry[3]
                !any(o -> o[1] === pkgdata && o[2] == file && o[3] == idx, orphans)
            end
        end

        (; unreadable, imports_changed) = __bpart__[] && !isempty(parsed) ? read_old_signatures!(parsed) :
            (; unreadable=UnreadableLines(), imports_changed=false)

        # Apply the deletions
        retractions = Retraction[]
        for (pkgdata, file, idx, mod_exs_infos_new, mod_exs_infos_old, fileok) in parsed
            try
                delete_for_revision(pkgdata, file, idx, mod_exs_infos_new, mod_exs_infos_old, fileok,
                                    reeval_list, handled_types, world, predictions; retractions)
                if mod_exs_infos_new !== nothing
                    push!(mod_exs_infos, mod_exs_infos_new)
                    push!(finished, (pkgdata, file))
                    push!(finished_idx, idx)
                end
            catch err
                handle_caught(err, catch_backtrace(), "DeleteFailed"; throw, file)
                interrupt |= isa(err, InterruptException)
                push!(revision_errors, (pkgdata, file))
                queue_errors[(pkgdata, file)] = (err, catch_backtrace())
            end
        end
        # Keep failed deletions registered so `queue_errors` can retry them.
        deleted_orphans = empty(orphans)
        for (pkgdata, file, idx, unwatch) in orphans
            try
                delete_orphaned_include!(pkgdata, file, idx, unwatch, reeval_list, handled_types, world, predictions; retractions)
                push!(deleted_orphans, (pkgdata, file, idx, unwatch))
            catch err
                handle_caught(err, catch_backtrace(), "DeleteOrphanFailed"; throw, file)
                interrupt |= isa(err, InterruptException)
                push!(revision_errors, (pkgdata, file))
                queue_errors[(pkgdata, file)] = (err, catch_backtrace())
            end
        end
        # Retract bindings only after all deletions (see `retract_or_defer!`).
        for r in retractions
            (; pkgdata, file, idx) = r
            try
                retract_removed_bindings!(r, world, retractions)
            catch err
                handle_caught(err, catch_backtrace(), "RetractFailed"; throw, file)
                interrupt |= isa(err, InterruptException)
                push!(revision_errors, (pkgdata, file))
                queue_errors[(pkgdata, file)] = (err, catch_backtrace())
                keep = [!(pd === pkgdata && f == file && i == idx) for ((pd, f), i) in zip(finished, finished_idx)]
                finished, finished_idx, mod_exs_infos = finished[keep], finished_idx[keep], mod_exs_infos[keep]
            end
        end

        # Compact file indices before the worklist saves them for evaluation and retry.
        if !isempty(deleted_orphans)
            for (position, (pkgdata, _)) in enumerate(finished)
                idx = finished_idx[position]
                finished_idx[position] -= count(deleted_orphans) do (owner, _, removed_idx, _)
                    owner === pkgdata && removed_idx < idx
                end
            end
            deregister_orphaned_includes!(deleted_orphans)
        end

        # Do the evaluation
        pass = RevisionPass(; revision_errors, reeval_list, handled_types, world, predictions, throw, unreadable, imports_changed)
        for ((pkgdata, file), i, mod_exs_infos_new) in zip(finished, finished_idx, mod_exs_infos)
            push!(pass.worklist, RevisionEntry(pkgdata, file, i, mod_exs_infos_new, false))
        end
        for (pkgdata, file, _, mod_exs_infos_new, mod_exs_infos_old, _) in parsed
            mod_exs_infos_new isa ModuleExprsInfos || continue
            ordered_include_targets(pkgdata, file, mod_exs_infos_new) == ordered_include_targets(pkgdata, file, mod_exs_infos_old) ||
                push!(pass.reincluded, pkgdata)
        end
        sort_inclusions!(pass)
        stored = evaluate_worklist!(pass)
        sort_inclusions!(pass)
        evaluated_world = Base.get_world_counter()
        interrupt |= pass.interrupt

        # Keep `Base.pkgorigins` version in sync with revised source (issue #684)
        for pkgdata in unique!(first.(finished))
            update_pkgversion!(PkgId(pkgdata))
        end

        # Do binding redefinitions
        if __bpart__[]
            # Verify the predictions that suppressed deletion walks: they were made
            # before any queued change was applied, so a same-revision change to a
            # binding the type's structure depends on (a field-type alias, a
            # supertype, a parameter bound) can falsify them. If the binding moved
            # anyway, run the walk now — `world` still resolves the old type. Relative
            # to a pre-evaluation walk, signature extraction for files that have not
            # yet been parsed sees the new binding, so methods in such files may
            # escape re-evaluation.
            for (typeinfo, oldtype) in predictions.skipped
                tn = typeinfo.typname
                current = @invokelatest(isdefinedglobal(tn.module, tn.name)) ?
                          @invokelatest(getglobal(tn.module, tn.name)) : nothing
                current === oldtype && continue
                handle_type_deletion!(typeinfo, reeval_list, handled_types, world)
            end
        end
        # `reeval_list` also includes surviving duplicate definitions (issue #1105).
        if !isempty(reeval_list) || !isempty(handled_types)
            redefine_bindings!(revision_errors, reeval_list, handled_types, world, worker_ps; replayed=pass.replayed)
        end
        redefined_world = Base.get_world_counter()
        # Assignments whose unchanged source reads a struct or constant redefined above.
        __bpart__[] && !isempty(finished) &&
            reeval_dependent_assignments!(revision_errors, parsed, handled_types, world, evaluated_world, redefined_world, worker_ps; pass)
        stored === nothing || finish_worklist!(pass, stored, evaluated_world, redefined_world, parsed, worker_ps)
        interrupt |= pass.interrupt

        # Error handling
        if interrupt
            for pkgfile in finished
                haskey(queue_errors, pkgfile) || delete!(revision_queue, pkgfile)
            end
        else
            empty!(revision_queue)
            # Files missing within the grace period stay queued so the next
            # `revise` revisits them (and `revise_first` keeps firing). A file that
            # this revision untracked (its `include` was removed) has nothing to
            # revisit.
            for pkgfile in deferred_missing
                if isempty(fileindices(pkgfile[1], pkgfile[2]))
                    delete!(missing_file_times, pkgfile)
                    continue
                end
                push!(revision_queue, pkgfile)
            end
        end
        errors(revision_errors)
        if !isempty(queue_errors)
            if !have_queue_errors    # only print on the first time errors occur
                io = IOBuffer()
                println(io, "\n") # better here than in the triple-quoted literal, see https://github.com/JuliaLang/julia/issues/34105
                for (pkgdata, file) in keys(queue_errors)
                    println(io, "  ", joinpath(basedir(pkgdata), file))
                end
                str = String(take!(io))
                @warn """The running code does not match the saved version for the following files:$str
                If the error was due to evaluation order, it can sometimes be resolved by calling `Revise.retry()`.
                Use Revise.errors() to report errors again. Only the first error in each file is shown.
                Your prompt color may be yellow until the errors are resolved."""
            end
        end
        # Surface signatures now defined in more than one place within a precompilable
        # package. They evaluate successfully here, but the next precompilation fails with
        # "Method overwriting is not permitted during Module precompilation" (issue #889).
        dupworld = Base.get_world_counter()
        warn_duplicated_signatures(update_duplicated_signatures!(dupworld), dupworld)
        # A package in `rewritten_caches` keeps the prompt yellow for the rest of the
        # session: revision of such a package is best-effort (see `cache_snapshot_is_valid`)
        # and only a restart can restore a session that provably matches the source.
        if isempty(queue_errors) && isempty(duplicated_signatures) && isempty(rewritten_caches)
            maybe_set_prompt_color(:ok)
        else
            maybe_set_prompt_color(:warn)
        end
        tracking_Main_includes[] && queue_includes(Main)

        process_user_callbacks!(; throw)
    end   # @lock revise_lock
    # Outside `revise_lock`, which must not be held while taking `require_lock` (see `update_pkgversion!`)
    new_extensions && load_new_extensions(; throw)

    nothing
end
revise(::REPL.REPLBackend) = revise()

"""
    revise(mod::Module; force::Bool=true)

Revise all files that define `mod`.

If `force=true`, reevaluate every definition in `mod`, whether it was changed or not. This is useful
to propagate an updated macro definition, or to force recompiling generated functions.
Be warned, however, that this invalidates all the compiled code in your session that depends on `mod`,
and can lead to long recompilation times.
"""
revise(mod::Module; force::Bool=true) = frozen(_revise, mod; force)

# The key under which `track(mod, file)` stores `mod` (see #689 for `Main`)
tracked_pkgid(mod::Module) = Base.moduleroot(mod) == Main ? PkgId(mod, string(mod)) : PkgId(mod)

function _revise(mod::Module; force::Bool=true)
    mod == Main && error("cannot revise(Main)")
    id = tracked_pkgid(mod)
    pkgdata = @lock revise_lock pkgdatas[id]
    @lock revise_lock for file in pkgdata.info.files
        push!(revision_queue, (pkgdata, file))
    end
    _revise()
    force || return true
    # The force re-evaluation runs user code and logs through the user's ambient logger;
    # escape Revise's frozen world so both dispatch at the latest world (issue #552).
    Base.invokelatest(force_reeval!, pkgdata)
    return true  # fixme try/catch?
end

function force_reeval!(pkgdata::PkgData)
    # issue #975: re-evaluating every definition rewrites each docstring, and
    # `Base.Docs` warns on every rewrite; suppress that expected noise.
    with_logger(SuppressReplacingDocsLogger(current_logger())) do
        for i = 1:length(srcfiles(pkgdata))
            fi = fileinfo(pkgdata, i)
            for (mod, exs_infos) in fi.mod_exs_infos
                for def_rex in keys(exs_infos)
                    ex = def_rex.ex
                    exuw = unwrap(ex)
                    isexpr(exuw, :call) && is_some_include(exuw.args[1]) && continue
                    try
                        Core.eval(mod, ex)
                    catch err
                        @show mod
                        display(ex)
                        rethrow(err)
                    end
                end
            end
        end
    end
    return nothing
end

"""
    Revise.track(mod::Module, file::AbstractString)
    Revise.track(file::AbstractString)
    Revise.track(mapexpr::Function, [mod::Module], file::AbstractString)

Watch `file` for updates and [`revise`](@ref) loaded code with any
changes. `mod` is the module into which `file` is evaluated; if omitted,
it defaults to `Main`.

If the file was loaded with `include(mapexpr, file)`, pass the same `mapexpr` so
revisions apply the same transform to each top-level expression.

If this produces many errors, check that you specified `mod` correctly.
"""
track(mod::Module, file::AbstractString; mode=:sigs, kwargs...) =
    frozen(_track, mod, file; mode, kwargs...)
track(mapexpr::Function, mod::Module, file::AbstractString; kwargs...) =
    track(mod, file; mapexpr, kwargs...)
track(mapexpr::Function, file::AbstractString; kwargs...) =
    track(mapexpr, Main, file; kwargs...)

function _track(mod::Module, file::AbstractString; mode=:sigs, mapexpr::Function=identity, kwargs...)
    isfile(file) || error(file, " is not a file")
    # Determine whether we're already tracking this file
    id = tracked_pkgid(mod)
    pkgdata = getpkgdata(id)
    if pkgdata !== nothing
        relfile = relpath(abspath_no_normalize(file), pkgdata)
        hasfile(pkgdata, relfile) && return nothing
        # Use any "fixes" provided by relpath
        file = joinpath(basedir(pkgdata), relfile)
    else
        # Check whether `track` was called via a @require. Ref issue #403 & #431.
        st = stacktrace(backtrace())
        if any(sf->sf.func === :listenpkg && endswith(String(sf.file), "require.jl"), st)
            nameof(mod) === :Plots || Base.depwarn("Revise@2.4 or higher automatically handles `include` statements in `@require` expressions.\nPlease do not call `Revise.track` from such blocks.", :track)
            return nothing
        end
        file = abspath_no_normalize(file)
    end
    # Set up tracking
    pr = parse_and_maybe_eval_source(file, mod; mode, mapexpr)
    if pr.success
        mod_exs_infos = pr.modexinfos
        if mode === :includet
            mode = :sigs   # we already handled evaluation in `parse_and_maybe_eval_source`
        end
        frozen(instantiate_sigs!, mod_exs_infos; mode, kwargs...)
        if !haspkgdata(id)
            # Wait a bit to see if `mod` gets initialized
            sleep(0.1)
        end
        pkgdata = getpkgdata(id)
        if pkgdata === nothing
            pkgdata = PkgData(id, pathof(mod))
        end
        if !haskey(CodeTracking._pkgfiles, id)
            CodeTracking._pkgfiles[id] = pkgdata.info
        end
        @lock revise_lock begin
            push!(pkgdata, relpath(file, pkgdata)=>FileInfo(mod_exs_infos; mapexpr))
            init_watching(pkgdata, (String(file)::String,))
            pkgdatas[id] = pkgdata
        end
    end
    # issue #783: in `:includet` mode, return the value of the last evaluated expression
    return isdefined(pr, :ret) ? pr.ret : nothing
end

function track(file::AbstractString; kwargs...)
    startswith(file, juliadir) && error("use Revise.track(Base) or Revise.track(<stdlib module>)")
    track(Main, file; kwargs...)
end

"""
    includet(filename::AbstractString)
    includet(mapexpr::Function, filename::AbstractString)

Load `filename` and track future changes. `includet` is intended for quick "user scripts"; larger or more
established projects are encouraged to put the code in one or more packages loaded with `using`
or `import` instead of using `includet`. See https://timholy.github.io/Revise.jl/stable/cookbook/
for tips about setting up the package workflow.

Like `include`, `includet` returns the value of the last evaluated expression in `filename`,
and accepts a leading `mapexpr` that transforms each top-level expression before it is
evaluated; revisions of `filename` apply the same transform.

Unlike `include`, `includet` evaluates `filename` into `Main` rather than into the module from
which it is called. To evaluate into the caller's module instead, use [`@includet`](@ref) or pass
the module explicitly with `includet(mod, filename)`.

By default, `includet` only tracks modifications to *methods*, not *data*. See the extended help for details.
Note that this differs from packages, which evaluate all changes by default.
This default behavior can be overridden; see [Configuring the revise mode](@ref).

# Extended help

## Behavior and justification for the default revision mode (`:evalmeth`)

`includet` uses a default `__revise_mode__ = :evalmeth`. The consequence is that if you change

```
a = [1]
f() = 1
```
to
```
a = [2]
f() = 2
```
then Revise will update `f` but not `a`.

This is the default choice for `includet` because such files typically mix method definitions and data-handling.
Data often has many untracked dependencies; later in the same file you might `push!(a, 22)`, but Revise cannot
determine whether you wish it to re-run that line after redefining `a`.
Consequently, the safest default choice is to leave the user in charge of data.

## Workflow tips

If you have a series of computations that you want to run when you redefine your methods, consider separating
your method definitions from your computations:

- method definitions go in a package, or a file that you `includet` *once*
- the computations go in a separate file, that you re-`include` (no "t" at the end) each time you want to rerun
  your computations.

This can be automated using [`entr`](@ref).

## Internals

`includet` is essentially shorthand for

    Revise.track(Main, filename; mode=:includet, skip_include=true)

Do *not* use `includet` for packages, as those should be handled by `using` or `import`.
If `using` and `import` aren't working, you may have packages in a non-standard location;
try fixing it with something like `push!(LOAD_PATH, "/path/to/my/private/repos")`.
(If you're working with code in Base or one of Julia's standard libraries, use
`Revise.track(mod)` instead, where `mod` is the module.)

`includet` is deliberately non-recursive, so if `filename` loads any other files,
they will not be automatically tracked.
(Call [`Revise.track`](@ref) manually on each file, if you've already `included`d all the code you need.)
Multi-file code that needs all of its files tracked is better organized as a package loaded with
`using`/`import`, which Revise tracks recursively and which gives you a proper module namespace.
"""
includet(mapexpr::Function, mod::Module, file::AbstractString) = frozen(_includet, mapexpr, mod, file)

function _includet(mapexpr::Function, mod::Module, file::AbstractString)
    prev = Base.source_path(nothing)
    file = if prev === nothing
        abspath(file)
    else
        normpath(joinpath(dirname(prev), file))
    end
    tls = task_local_storage()
    tls[:SOURCE_PATH] = file
    result = nothing
    try
        result = track(mod, file; mode=:includet, skip_include=true, mapexpr)
        if prev === nothing
            delete!(tls, :SOURCE_PATH)
        else
            tls[:SOURCE_PATH] = prev
        end
    catch err
        if prev === nothing
            delete!(tls, :SOURCE_PATH)
        else
            tls[:SOURCE_PATH] = prev
        end
        if isa(err, ReviseEvalException)
            printstyled(stderr, "ERROR: "; color=Base.error_color());
            invokelatest(showerror, stderr, err; blame_revise=false)
            println(stderr, "\nin expression starting at ", err.loc)
        else
            rethrow()
        end
    end
    return result
end
includet(mod::Module, file::AbstractString) = includet(identity, mod, file)
includet(mapexpr::Function, file::AbstractString) = includet(mapexpr, Main, file)
includet(file::AbstractString) = includet(identity, Main, file)

"""
    @includet "file.jl"

Load `file` and track future changes, evaluating its code into the module in which the macro
is expanded. This is the only difference from [`includet`](@ref): the function form always
evaluates into `Main` (or an explicitly-passed module), whereas `@includet` uses the caller's
module, just as `include` does.

Use `@includet` when calling from inside a module other than `Main`; at the REPL the two forms
are equivalent. The expansion is simply

    Revise.includet(@__MODULE__, file)
"""
macro includet(file)
    return :(includet($__module__, $(esc(file))))
end

"""
    Revise.silence(pkg)

Silence warnings about not tracking changes to package `pkg`.

The list of silenced packages is stored persistently using Preferences.jl.
See also [`Revise.unsilence`](@ref).
"""
silence(pkg::Symbol) = silence(String(pkg))
function silence(pkg::AbstractString)
    @lock revise_lock push!(silence_pkgs, pkg)
    Preferences.@set_preferences!("silenced_packages" => collect(silence_pkgs))
    nothing
end

"""
    Revise.unsilence(pkg)

Remove `pkg` from the list of silenced packages, re-enabling warnings about
not tracking changes to that package.

See also [`Revise.silence`](@ref).
"""
unsilence(pkg::Symbol) = unsilence(String(pkg))
function unsilence(pkg::AbstractString)
    @lock revise_lock delete!(silence_pkgs, pkg)
    Preferences.@set_preferences!("silenced_packages" => collect(silence_pkgs))
    nothing
end

"""
    Revise.dont_watch(pkg)

Prevent Revise from tracking changes to package `pkg`.

The list of excluded packages is stored persistently using Preferences.jl.
See also [`Revise.allow_watch`](@ref) and [`Revise.silence`](@ref).
"""
function dont_watch(pkg::Symbol)
    @lock revise_lock push!(dont_watch_pkgs, pkg)
    Preferences.@set_preferences!("dont_watch_packages" => String[string(p) for p in dont_watch_pkgs])
    nothing
end
dont_watch(pkg::AbstractString) = dont_watch(Symbol(pkg))

"""
    Revise.allow_watch(pkg)

Remove `pkg` from the list of excluded packages, allowing Revise to track
changes to that package again.

See also [`Revise.dont_watch`](@ref).
"""
function allow_watch(pkg::Symbol)
    @lock revise_lock delete!(dont_watch_pkgs, pkg)
    Preferences.@set_preferences!("dont_watch_packages" => String[string(p) for p in dont_watch_pkgs])
    nothing
end
allow_watch(pkg::AbstractString) = allow_watch(Symbol(pkg))

## Utilities

"""
    success = get_def(method::Method)

As needed, load the source file necessary for extracting the code defining `method`.
The source-file defining `method` must be tracked.
If it is in Base, this will execute `track(Base)` if necessary.

This is a callback function used by `CodeTracking.jl`'s `definition`.
"""
function get_def(method::Method; modified_files=revision_queue)
    yield()   # magic bug fix for the OSX test failures. TODO: figure out why this works (prob. Julia bug)
    if method.file === :none && String(method.name)[1] == '#'
        # This is likely to be a kwarg method, try to find something with location info
        method = bodymethod(method)
    end
    filename = fixpath(String(method.file))
    if startswith(filename, "REPL[")
        isdefined(Base, :active_repl) || return false
        fi = add_definitions_from_repl(filename)
        hassig = false
        for (_, exs_infos) in fi.mod_exs_infos
            for exinfos in values(exs_infos)
                hassig |= !isempty(exinfos)
            end
        end
        return hassig
    end
    id = get_tracked_id(method.module; modified_files=modified_files)
    id === nothing && return false
    pkgdata = @lock revise_lock pkgdatas[id]
    filename = relpath(filename, pkgdata)
    if hasfile(pkgdata, filename)
        def = get_def(method, pkgdata, filename)
        def !== nothing && return true
    end
    # Lookup can fail for macro-defined methods, see https://github.com/JuliaLang/julia/issues/31197
    # We need to find the right file.
    if method.module === Base || method.module === Core || method.module === Core.Compiler
        @warn "skipping $method to avoid parsing too much code" maxlog=1 _id=method
        record_failed_lookup!(method)
        return false
    end
    parentfile, included_files = modulefiles(method.module)
    if parentfile !== nothing
        def = get_def(method, pkgdata, relpath(parentfile, pkgdata))
        def !== nothing && return true
        for modulefile in included_files
            def = get_def(method, pkgdata, relpath(modulefile, pkgdata))
            def !== nothing && return true
        end
    end
    rootmod = Base.moduleroot(method.module)
    if rootmod === Base || rootmod === Core || rootmod === Core.Compiler
        @warn "skipping $method to avoid parsing too much code" maxlog=1 _id=method
        record_failed_lookup!(method)
        return false
    end
    # As a last resort, try every file in the package
    for file in srcfiles(pkgdata)
        def = get_def(method, pkgdata, file)
        def !== nothing && return true
    end
    @warn "$(method.sig)$(isdefined(method, :external_mt) ? " (overlayed)" : "") was not found"
    # So that we don't call it again, store missingness info in CodeTracking
    record_failed_lookup!(method)
    return false
end

"""
Store that the source of `method` was not found, so that the next lookup skips the search.
A definition that a revision has recorded in the meantime stays.
"""
function record_failed_lookup!(method::Method)
    key = MethodInfoKey(method)
    @lock revise_lock begin
        Base.invokelatest(haskey, CodeTracking.method_info, key) ||
            CodeTracking.invoked_setindex!(CodeTracking.method_info, missing, key)
    end
    return nothing
end

function get_def(method, pkgdata, filename)
    fi = try_parse_from_cache!(pkgdata, filename)
    fi === nothing && return nothing
    maybe_extract_sigs!(fi)
    return get(CodeTracking.method_info, MethodInfoKey(method), nothing)
end

function get_tracked_id(id::PkgId; modified_files=revision_queue)
    # Methods from Base or the stdlibs may require that we start tracking
    if !haspkgdata(id)
        recipe = id.name === "Compiler" ? :Compiler : Symbol(id.name)
        recipe === :Core && return nothing
        _track(id, recipe; modified_files=modified_files)
        @info "tracking $recipe"
        if !haspkgdata(id)
            @warn "despite tracking $recipe, $id was not found"
            return nothing
        end
    end
    return id
end
get_tracked_id(mod::Module; modified_files=revision_queue) =
    get_tracked_id(PkgId(mod); modified_files=modified_files)

function get_expressions(id::PkgId, filename)
    get_tracked_id(id)
    pkgdata = @lock revise_lock pkgdatas[id]
    fi = try_parse_from_cache!(pkgdata, filename)
    fi === nothing && return nothing
    maybe_extract_sigs!(fi)
    return fi.mod_exs_infos
end

function add_definitions_from_repl(filename::String)
    hist_idx = parse(Int, filename[6:end-1])
    hp = (Base.active_repl::REPL.LineEditREPL).interface.modes[1].hist::REPL.REPLHistoryProvider
    entry = hp.history[hp.start_idx+hist_idx]
    src = entry isa AbstractString ? entry : entry.content
    id = PkgId(nothing, "@REPL")
    pkgdata = @lock revise_lock pkgdatas[id]
    mod_exs_infos = ModuleExprsInfos(Main::Module)
    parse_and_maybe_eval_source!(mod_exs_infos, src, filename, Main::Module)
    instantiate_sigs!(mod_exs_infos)
    fi = FileInfo(mod_exs_infos)
    push!(pkgdata, filename=>fi)
    return fi
end
add_definitions_from_repl(filename::AbstractString) = add_definitions_from_repl(convert(String, filename)::String)

"""
First location that a revision has recorded for `method`, or `nothing`.
`whereis` would force tracking; these entries exist only if there have been updates.
"""
function tracked_location(method::Method)
    locdefs = get(CodeTracking.method_info, MethodInfoKey(method), nothing)
    return locdefs isa Vector && !isempty(locdefs) ? locdefs[1][1] : nothing
end

function update_stacktrace_lineno!(trace)
    local nrep
    for i = 1:length(trace)
        t = trace[i]
        has_nrep = !isa(t, StackTraces.StackFrame)
        if has_nrep
            t, nrep = t
        end
        t = t::StackTraces.StackFrame
        linfo = t.linfo
        if linfo isa Core.CodeInstance
            linfo = linfo.def
            @static if isdefined(Core, :ABIOverride)
                if isa(linfo, Core.ABIOverride)
                    linfo = linfo.def
                end
            end
        end
        if linfo isa Core.MethodInstance
            m = linfo.def
            lnn = tracked_location(m)
            if lnn !== nothing
                lineoffset = lnn.line - m.line
                t = StackTraces.StackFrame(t.func, lnn.file, t.line+lineoffset, t.linfo, t.from_c, t.inlined, t.pointer)
                if has_nrep
                    @assert @isdefined(nrep) "Assertion to tell the compiler about the definedness of this variable"
                    trace[i] = t, nrep
                else
                    trace[i] = t
                end
            end
        end
    end
    return trace
end

function method_location(method::Method)
    lnn = tracked_location(method)
    return lnn === nothing ? (method.file, method.line) : (lnn.file, lnn.line)
end

# Set the prompt color to indicate the presence of unhandled revision errors
const original_repl_prefix = Ref{Union{String,Function,Nothing}}(nothing)
function maybe_set_prompt_color(color)
    isdefined(Base, :active_repl) || return nothing
    return set_prompt_color!(color, Base.active_repl)
end

function set_prompt_color!(color, repl)
    if isa(repl, REPL.LineEditREPL) && isdefined(repl, :interface)
        # Always recolor the `julia>` prompt, never whatever mode happens to
        # be active, so a revision error raised while in shell/help/pkg mode
        # does not leak that mode's color onto `julia>` (issue #755).
        julia_prompt = repl.interface.modes[1]
        if color === :warn
            # First save the original setting
            if original_repl_prefix[] === nothing
                original_repl_prefix[] = julia_prompt.prompt_prefix
            end
            julia_prompt.prompt_prefix = "\e[33m"  # yellow
        else
            color = original_repl_prefix[]
            color === nothing && return nothing
            julia_prompt.prompt_prefix = color
            original_repl_prefix[] = nothing
        end
    end
    return nothing
end

# `revise_first` gets called by the REPL prior to executing the next command (by having been pushed
# onto the `ast_transform` list).
# This uses invokelatest not for reasons of world age but to ensure that the call is made at runtime.
# This allows `revise_first` to be compiled without compiling `revise` itself, and greatly
# reduces the overhead of using Revise.
function revise_first(ex)
    # Special-case `exit()` (issue #562)
    if isa(ex, Expr)
        exu = unwrap(ex)
        if isexpr(exu, :block, 2)
            arg1 = exu.args[1]
            if isexpr(arg1, :softscope)
                exu = exu.args[2]
            end
        end

        # Try to detect shell mode in the REPL. Might also falsely trigger for certain
        # `julia>` mode commands, but 🤷
        if isexpr(exu, :call, 3) && exu.args[1] == :(Base.repl_cmd)
            return ex
        end

        if isa(exu, Expr)
            exu.head === :call && length(exu.args) == 1 && exu.args[1] === :exit && return ex
            # `Revise.active[] = ...` must not trigger a revision. This is surface syntax,
            # so a plain `:(=)` check suffices; using `LoweredCodeUtils.get_lhs_rhs` here
            # would give this latest-world function static edges into that package.
            if isexpr(exu, :(=), 2)
                lhs = exu.args[1]
                if isexpr(lhs, :ref) && length(lhs.args) == 1
                    arg1 = lhs.args[1]
                    isexpr(arg1, :(.), 2) && arg1.args[1] === :Revise && is_quotenode_egal(arg1.args[2], :active) && return ex
                end
            end
        end
    end
    # Check for queued revisions or new extensions, and if so call `revise` first before executing the expression
    return Expr(:toplevel, :($isempty($revision_queue) && !$extensions_stale[] || $(Base.invokelatest)($revise)), ex)
end

steal_repl_backend(_...) = @warn """
    `steal_repl_backend` has been removed from Revise, please update your `~/.julia/config/startup.jl`.
    See https://timholy.github.io/Revise.jl/stable/config/
    """
wait_steal_repl_backend() = steal_repl_backend()
async_steal_repl_backend() = steal_repl_backend()

"""
    Revise.init_worker(p)

Define methods on worker `p` that Revise needs in order to perform revisions on `p`,
and replay onto `p` any revisions already applied on the master this session.
Revise itself does not need to be running on `p`.

Call this after the relevant packages have been loaded on `p` (e.g. via
`@everywhere using MyPkg`); otherwise the replayed revisions, which evaluate into
those modules, are silently skipped and `p` stays at the on-disk state. Replaying
is what keeps closures serialized across workers (such as `@distributed` bodies)
in sync after a revision, including for workers added later (issue #637).
"""
function init_worker(p::AbstractWorker)
    @invokelatest remotecall_impl(Core.eval, p, Main, quote
        function whichtt(mt::Union{Nothing, Core.MethodTable}, @nospecialize sig)
            ret = Base._methods_by_ftype(sig, mt, -1, Base.get_world_counter())
            isempty(ret) && return nothing
            m = ret[end][3]::Method   # the last method returned is the least-specific that matches, and thus most likely to be type-equal
            methsig = m.sig
            (sig <: methsig && methsig <: sig) || return nothing
            return m
        end
        function delete_method_by_sig(mt::Union{Nothing, Core.MethodTable}, @nospecialize sig)
            m = whichtt(mt, sig)
            isa(m, Method) && Base.delete_method(m)
        end
        # Set by the master at the start of each revision (see `record_worker_worlds`)
        global pre_revision_world::UInt = Base.get_world_counter()
        function delete_method_by_sig(mt::Union{Nothing, Core.MethodTable}, sigbytes::AbstractVector{UInt8})
            # Look up the loaded module by `PkgId`: `import Serialization` would require
            # it to be resolvable from the worker's load path.
            Serialization = Base.root_module(Base.PkgId(Base.UUID("9e88b42a-f829-5b0c-bbe9-9e923198166b"), "Serialization"))
            sig = Base.invoke_in_world(pre_revision_world, Serialization.deserialize, IOBuffer(sigbytes))
            delete_method_by_sig(mt, sig)
        end
    end)
    @invokelatest(is_master_worker(p)) && return nothing
    actions = lock(revise_lock) do
        copy(worker_replay_log)
    end
    # Unlike the best-effort propagation during `revise`, this is an explicit
    # synchronization point: wait for each action so the worker is fully caught up
    # before `init_worker` returns and the caller starts dispatching work to it.
    for (mod, expr) in actions
        try
            @invokelatest wait(remotecall_impl(Core.eval, p, mod, expr))
        catch  # e.g. `mod` not loaded on the worker yet
        end
    end
    return nothing
end

init_worker(p::Int) = init_worker(DistributedWorker(p))

active_repl_backend_available() = isdefined(Base, :active_repl_backend) && Base.active_repl_backend !== nothing

# Wait for the REPL backend to come up, then register `revise_first` on it.
# #719: this runs async in case Revise is loaded from startup.jl, before the
# backend exists. issue #900: keep this a named function (not an anonymous
# `@async` closure) so it has a stable, precompilable signature.
function wait_for_repl_backend()
    iter = 0
    while !active_repl_backend_available() && iter < 20
        sleep(0.05)
        iter += 1
    end
    if active_repl_backend_available()
        push!(Base.active_repl_backend.ast_transforms, revise_first)
    end
    return nothing
end

function __init__()
    ccall(:jl_generating_output, Cint, ()) == 1 && return nothing
    run_on_worker = get(ENV, "JULIA_REVISE_WORKER_ONLY", "0")

    # Find the Distributed module if it's been loaded
    distributed_pkgid = Base.PkgId(Base.UUID("8ba89e20-285c-5b6f-9357-94700520ee1b"), "Distributed")
    distributed_module = get(Base.loaded_modules, distributed_pkgid, nothing)

    # We do a little hack to figure out if this is the master worker without
    # loading Distributed. When a worker is added with Distributed.addprocs() it
    # calls julia with the `--worker` flag. This is processed very early during
    # startup before any user code (e.g. through `-E`) is executed, so if
    # Distributed is *not* loaded already then we can be sure that this is the
    # master worker. And if it is loaded then we can just check
    # Distributed.myid() directly.
    if !(isnothing(distributed_module) || distributed_module.myid() == 1 || run_on_worker == "1")
        return nothing
    end

    # Pin Revise's own dispatch to the world it sees now, after Revise and its dependencies
    # are fully loaded (issue #552). See `advance_world!`.
    advance_world!()

    # Setting up the paths relative to package module location

    global basebuilddir = find_basebuilddir()
    global juliadir = find_juliadir()
    global basesrccache = normpath(joinpath(expected_juliadir(), "base.cache"))

    # Check Julia paths (issue #601)
    if !isdir(juliadir)
        @warn """Expected non-existent $juliadir to be your Julia directory.
                 Certain functionality will be disabled.
                 To fix this, try deleting Revise's cache files in $(revise_cache_dir()), then restart Julia and load Revise.
                 If this doesn't fix the problem, please report an issue at https://github.com/timholy/Revise.jl/issues."""
    end
    excluded = Preferences.@load_preference("dont_watch_packages", String[])
    for pkg in excluded
        push!(dont_watch_pkgs, Symbol(pkg))
    end
    silenced = Preferences.@load_preference("silenced_packages", String[])
    for pkg in silenced
        push!(silence_pkgs, pkg)
    end
    __bpart__[] = Base.VERSION >= v"1.12.0-DEV.2047" && Preferences.@load_preference("revise_structs", true)
    polling = get(ENV, "JULIA_REVISE_POLL", "0")
    if polling == "1"
        polling_files[] = watching_files[] = true
    end
    tracking_Main_includes[] = Base.get_bool_env("JULIA_REVISE_INCLUDE", false)
    # Correct line numbers for code moving around
    Base.update_stackframes_callback[] = update_stacktrace_lineno!
    if isdefined(Base, :methodloc_callback)
        Base.methodloc_callback[] = method_location
    end
    # Add `includet` to the compiled_modules (fixes #302)
    for m in methods(includet)
        push!(JuliaInterpreter.compiled_methods, m)
    end
    # Set up a repository for methods defined at the REPL
    id = PkgId(nothing, "@REPL")
    @lock revise_lock begin
        pkgdatas[id] = PkgData(id, nothing)
    end
    # Set the lookup callbacks
    CodeTracking.method_lookup_callback[] = get_def
    CodeTracking.expressions_callback[] = get_expressions

    # Watch the manifest file for changes
    mfile = manifest_file()
    if mfile !== nothing
        @lock revise_lock begin
            push!(watched_manifests, mfile)
            wmthunk = TaskThunk(watch_manifest, (mfile,))
            schedule(Task(wmthunk))
        end
    end
    push!(Base.include_callbacks, watch_includes)
    push!(Base.package_callbacks, watch_package_callback)

    mode = get(ENV, "JULIA_REVISE", "auto")
    if mode == "auto"
        pushfirst!(REPL.repl_ast_transforms, revise_first)
        # #664: once a REPL is started, it no longer interacts with REPL.repl_ast_transforms
        if active_repl_backend_available()
            push!(Base.active_repl_backend.ast_transforms, revise_first)
        else
            # wait for active_repl_backend to exist. Schedule the named function
            # directly (rather than `@async`, which wraps it in an anonymous
            # closure) so the task body carries a stable, precompilable signature.
            t = Task(wait_for_repl_backend)
            schedule(t)
            isdefined(Base, :errormonitor) && Base.errormonitor(t)
        end

        if isdefined(Main, :Atom)
            Atom = getfield(Main, :Atom)
            if Atom isa Module && isdefined(Atom, :handlers)
                setup_atom(Atom)
            end
        end
    end

    return nothing
end

const REVISE_ID = Base.PkgId(Base.UUID("295af30f-e4ad-537b-8983-00126c2a3abe"), "Revise")
function watch_package_callback(id::PkgId)
    # `Base.package_callbacks` fire immediately after module initialization, and
    # would fire on Revise itself. This is not necessary for most users, and has
    # the downside that the user doesn't get to the REPL prompt until
    # `watch_package` finishes compiling.  To prevent this, Revise hides the
    # actual `watch_package` method behind `frozen` (a world-pinned `invoke_in_world`),
    # whose runtime dispatch also delays compilation of everything `watch_package` requires,
    # leading to faster perceived startup times.
    if id != REVISE_ID
        frozen(watch_package, id)
    end
    return
end

function setup_atom(atommod::Module)::Nothing
    handlers = getfield(atommod, :handlers)
    for x in ["eval", "evalall", "evalshow", "evalrepl"]
        if haskey(handlers, x)
            old = handlers[x]
            Main.Atom.handle(x) do data
                revise()
                old(data)
            end
        end
    end
    return nothing
end

function add_revise_deps()
    # Populate CodeTracking data for dependencies and initialize watching on code that Revise depends on
    @lock revise_lock begin
        for mod in (CodeTracking, OrderedCollections, JuliaInterpreter, LoweredCodeUtils, Revise)
            id = PkgId(mod)
            pkgdata = parse_pkg_files(id)
            init_watching(pkgdata, srcfiles(pkgdata))
            pkgdatas[id] = pkgdata
        end
    end
    return nothing
end

include("precompile.jl")
_precompile_()
