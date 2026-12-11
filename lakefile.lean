import Lake
open System Lake DSL

package «io_uring-lean4» where
  testDriver := "tests"

/-! ## Vendored liburing (`vendor/liburing`, see `VENDOR.md` there) -/

def liburingDir (pkg : Package) : FilePath := pkg.dir / "vendor" / "liburing"

/-- All vendored liburing headers, so that editing or re-vendoring them
rebuilds the objects that include them. -/
target liburing_headers pkg : Array FilePath := do
  inputDir (liburingDir pkg / "src") (text := true) (·.extension == some "h")

/-- Flags mirroring `vendor/liburing/src/Makefile`. -/
def liburingCFlags : Array String := #[
  "-O2", "-fPIC", "-fno-stack-protector",
  "-D_GNU_SOURCE", "-D_LARGEFILE_SOURCE", "-D_FILE_OFFSET_BITS=64",
  "-DLIBURING_INTERNAL", "-Wno-unused-parameter"
]

def liburingSrcs : Array String :=
  #["setup", "queue", "register", "syscall", "version"]

target liburing_static pkg : FilePath := do
  let headers ← liburing_headers.fetch
  let dir := liburingDir pkg
  let weakArgs := #["-I", (dir / "src" / "include").toString]
  let oJobs ← liburingSrcs.mapM fun name => do
    let srcJob := (← inputTextFile (dir / "src" / s!"{name}.c")).zipWith (fun src _ => src) headers
    buildO (pkg.buildDir / "liburing" / s!"{name}.o") srcJob weakArgs liburingCFlags "cc"
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "uring") oJobs

/-! ## C shim: Lean FFI entry points -/

input_file iouring_shim.c where
  path := "c" / "iouring_shim.c"
  text := true

target iouring_shim.o pkg : FilePath := do
  let headers ← liburing_headers.fetch
  let srcJob := (← iouring_shim.c.fetch).zipWith (fun src _ => src) headers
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

/-- Usage examples: `lake exe examples` (see `Examples.lean`). -/
lean_exe examples where
  root := `Examples
