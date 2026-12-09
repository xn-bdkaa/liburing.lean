/* SPDX-License-Identifier: MIT */
/*
 * Written by scripts/vendor-liburing.sh. Upstream generates this file with
 * ./configure by probing the system headers; this version makes the same
 * choices at compile time with __has_include, so no configure step is needed.
 * Assumes Linux UAPI headers >= 4.14 (__kernel_rwf_t) and glibc (idtype_t).
 */
#ifndef LIBURING_COMPAT_H
#define LIBURING_COMPAT_H

#include <stdint.h>

#if __has_include(<linux/time_types.h>)
#include <linux/time_types.h>
#else
struct __kernel_timespec {
	int64_t		tv_sec;
	long long	tv_nsec;
};
#endif
#define UAPI_LINUX_IO_URING_H_SKIP_LINUX_TIME_TYPES_H 1

#if __has_include(<linux/openat2.h>)
#include <linux/openat2.h>
#else
struct open_how {
	uint64_t	flags;
	uint64_t	mode;
	uint64_t	resolve;
};
#endif

#if __has_include(<linux/blkdev.h>)
#include <linux/blkdev.h>
#endif
#ifndef BLOCK_URING_CMD_DISCARD
#include <linux/ioctl.h>
#define BLOCK_URING_CMD_DISCARD			_IO(0x12, 0)
#endif

#endif
