# Vendored liburing

- Upstream: https://github.com/axboe/liburing
- Tag: `liburing-2.15`
- Commit: `d41bf9220ec39277ff235379e9089d9e0fd6c2a5`

Do not edit files here by hand; re-run `scripts/vendor-liburing.sh <tag>`.

Only the sources the Lake build compiles are kept (`src/{setup,queue,register,syscall,version}.c`,
their private headers, `src/arch/`, and the public headers in `src/include/`), plus the license
files. liburing is dual-licensed MIT / LGPL-2.1 (see `LICENSE`, `COPYING`).

Local differences from upstream:

- `src/include/liburing/io_uring_version.h` and `src/include/liburing/compat.h` are written by the
  script instead of by `./configure`. `compat.h` selects its fallbacks with `__has_include`.
- No `config-host.h`: the library sources only consult `CONFIG_NOLIBC`, which must stay
  undefined (liburing is built on top of libc).
