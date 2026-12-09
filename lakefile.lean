import Lake
open System Lake DSL

package «io_uring-lean4» where
  testDriver := "tests"

/-! ## Vendored liburing (git submodule at `vendor/liburing`) -/

def liburingDir (pkg : Package) : FilePath := pkg.dir / "vendor" / "liburing"

/--
Runs liburing's `./configure` once. It generates `config-host.h`,
`src/include/liburing/compat.h` and `src/include/liburing/io_uring_version.h`
(all git-ignored inside the submodule). `--use-libc` builds liburing on top of
glibc instead of its own nolibc syscall layer.
-/
target liburing_config pkg : FilePath := Job.async do
  let dir := liburingDir pkg
  let hdr := dir / "config-host.h"
  unless (← hdr.pathExists) do
    proc { cmd := "./configure", args := #["--use-libc"], cwd := dir }
  return hdr

/-- Flags mirroring `vendor/liburing/src/Makefile`. -/
def liburingCFlags : Array String := #[
  "-O2", "-fPIC", "-fno-stack-protector",
  "-D_GNU_SOURCE", "-D_LARGEFILE_SOURCE", "-D_FILE_OFFSET_BITS=64",
  "-DLIBURING_INTERNAL", "-Wno-unused-parameter"
]

def liburingSrcs : Array String :=
  #["setup", "queue", "register", "syscall", "version"]

target liburing_static pkg : FilePath := do
  let configJob ← liburing_config.fetch
  let dir := liburingDir pkg
  let weakArgs := #["-I", (dir / "src" / "include").toString,
                    "-include", (dir / "config-host.h").toString]
  let oJobs ← liburingSrcs.mapM fun name => do
    let srcJob := (← inputTextFile (dir / "src" / s!"{name}.c")).add configJob
    buildO (pkg.buildDir / "liburing" / s!"{name}.o") srcJob weakArgs liburingCFlags "cc"
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "uring") oJobs

/-! ## C shim: Lean FFI entry points -/

input_file iouring_shim.c where
  path := "c" / "iouring_shim.c"
  text := true

target iouring_shim.o pkg : FilePath := do
  let configJob ← liburing_config.fetch
  let srcJob := (← iouring_shim.c.fetch).add configJob
  let weakArgs := #["-I", (← getLeanIncludeDir).toString,
                    "-I", (liburingDir pkg / "src" / "include").toString]
  buildO (pkg.buildDir / "c" / "iouring_shim.o") srcJob weakArgs
    #["-O2", "-fPIC", "-Wall", "-D_GNU_SOURCE"] "cc" getLeanTrace

target libiouring_shim pkg : FilePath := do
  let o ← iouring_shim.o.fetch
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "iouring_shim") #[o]

/-! ## Lean targets -/

@[default_target]
lean_lib IoUring where
  -- shim first: it references liburing symbols
  moreLinkObjs := #[libiouring_shim, liburing_static]

@[default_target]
lean_exe «io_uring-lean4» where
  root := `Main

/-- Property tests: `lake test` (see `Tests.lean`). -/
lean_exe tests where
  root := `Tests
