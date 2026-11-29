# Checker cache storage and reproducibility

The proof and checker sources were not changed by this workaround. The container had an approximately 8.4 GB filesystem, no prepared Lean installation, and an 8 GiB memory limit. A normal machine with adequate disk space should use the pinned toolchain and ordinary `lake exe cache get`; the special storage arrangement below is unnecessary there.

The proof uses a narrow Mathlib dependency set. The repository checker independently imports the entire pinned `Mathlib` root when reading the statement, so the successful proof build did not imply that every verifier dependency was installed. The first verifier attempt faulted on the missing `Batteries.olean` root.

All replacement artifacts came from the official cache for the repository's unchanged Mathlib pin. The full cache download contained 9,117 archives. Existing build dependencies retained all their ordinary build artifacts. Additional modules used solely by the verifier retained their genuine `.olean`, `.olean.server`, `.olean.private`, `.ir`, and `.ir.sig` contents. No proof, checker, source configuration, or artifact contents were rewritten.

Lean 4.36 requires all three olean parts for module-system imports. Removing private or server parts was therefore rejected. A read-only compressed FUSE filesystem was investigated, but the actual tiny test mount failed with `Operation not permitted`; no bypass was attempted.

## Full verifier phase

Files that did not fit on disk were placed in sealed Linux memfds. Cache-path symlinks referred to the holder's `/proc/<pid>/fd/<descriptor>` files. Sealing prohibited subsequent writes or resizing. SHA-256 hashes and original artifact sizes were recorded in the manifests.

The full `Mathlib` plus `PEqualNP.Defs` import probe passed in 25.06 seconds, with peak RSS 6,214,644 KiB. This was an import-only probe, not a checker verdict. Later, 280,000,000 bytes from 91 private artifacts were copied to disk, checked against their original SHA-256 hashes, and atomically substituted for their symlinks. The remaining full verifier cache used 2,975,277,160 bytes of memfd backing.

After the compact proof compiled, verified restoration placed another 139,999,992 bytes from 75 private artifacts on disk. The final full cache therefore has 419,999,992 bytes materialized across 166 files and **2,835,277,168 bytes in 15,014 sealed memfds**. Its current holder is PID 55047, with measured holder RSS 36,248 KiB. The compressed holder was released only after every restored member passed its original hash and size checks. Restoration took 8.31 seconds and left 138,133,504 bytes free on disk. The exact current values are in `cache-storage.json`.

The memory-backed artifact bytes are kernel shmem and are not included in the small holder process's RSS. The checker also maps these files, so its RSS and the backing-byte count must not simply be added as disjoint memory use. Cgroup measurements are retained alongside process RSS measurements.

## Narrow compilation phase

Holding the complete verifier cache during proof compilation caused avoidable memory pressure. For this phase, the remaining 15,089 memfd files were streamed into one sealed zstd archive. Every decompressed member was verified against its recorded SHA-256 hash before releasing the full holder. The archive contains 931,171,233 compressed bytes representing 2,975,277,160 original bytes.

During narrow compilation, verifier-only symlinks intentionally refer to the released holder. The proof's actual build dependencies remain available as ordinary files. The real checker must not run in this phase.

After compilation, `cache_phase.py restore` reads the compressed archive through an opened file descriptor, reconstructs and seals each original artifact, verifies its hash and size, atomically updates every verifier-only symlink, and then releases the compressed holder. The unchanged real checker can run only after this restoration completes.

The completed restoration used `restore --materialize-bytes 140000000`, verified all 15,089 original members, and retained a 128 MiB disk reserve. This optimization changed storage location only; it preserved every artifact's original bytes.

The archive holder and full-cache holder are temporary processes. Killing the current holder makes its dependent cache links unavailable. This affects local cache availability, not the compiled proof or its source. On a machine with sufficient disk, fetching the ordinary pinned cache avoids this lifetime constraint.

## Evidence

`cache-provenance/index.json` records each copied artifact's original SHA-256 hash and size. Large manifests and complete diagnostic streams are gzip-compressed without truncation. The directory includes cache installation manifests, import-probe measurements, cache materialization records, phase scripts, and the failed FUSE mount diagnostics.

The scratch directory `/tmp/oec/pnp-54212-bound/setup/` also retains complete setup logs and live phase status. `verifier-phase-status.json` identifies the current phase; `verifier-archive-status.json` identifies the compressed holder; after restoration, `verifier-restored-status.json` identifies the full holder. Process identifiers are session-specific and must not be reused on another machine.

Static toolchain archives and the completed cache utility executable were removed to recover disk after the verifier had been linked. The static-archive removal record lists paths and sizes; the executable and later disposable-runtime records also include SHA-256 hashes. A fresh setup or a future relink requires restoring the ordinary pinned installation. No Mathlib mathematical modules were built from source; the cache utility itself was prepared locally.

## Remaining constraints

The remaining memfds contain only the three mandatory olean parts, not disposable IR or editor files. A read-only inventory found approximately 520 MB of generated C, editor interfaces, setup JSON, and package Lean source on disk. These are not freely disposable: pinned Lake checks for `.c` and `.ilean` even when requesting an olean target, and again during the checker's final `--no-build` freshness check. Removing them before a build could cause forbidden Mathlib recompilation. A temporary archive would require coordinated removal after the initial build and exact restoration before the final freshness check; that further storage phase was not implemented.

Only about 110 MB of additional Lake toolchain artifacts lay outside the conservative full-Mathlib import closure. They are nevertheless needed for a new `lake env` workspace load, and a waiting Lake parent may retain mappings that prevent immediate disk recovery. No further toolchain artifacts were removed on that basis.

The safety monitor's 7.4 GiB threshold applies to an estimate formed from cgroup anonymous memory, shmem, and kernel memory. It is deliberately below the container's 8 GiB hard limit. A run stopped by this guard is neither a demonstrated kernel OOM nor a checker rejection; its verdict and measured termination must be reported separately.
