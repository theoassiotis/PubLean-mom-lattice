# Verification report

## Clean source build on 10 December 2026

Source commit 03148ad1a16e13b3b4cf64d620fe4cb252ca0fd4 was tested in a fresh
Linux x86-64 checkout. The project had no .lake directory before dependency
setup. Public dependencies were fetched at the manifest's nine fixed revisions
using lake exe cache get. All 162 project modules and 71 bundled QICLean modules were compiled from
the uploaded source, with no external companion checkout or previous project
build output. The Solution module and verification/Check.lean also compiled.
The designated Challenge placeholders were excluded from the production build.

Lean v4.36.0-rc1, compiler c9afcddf514a6772bd4d649f7cfc04eff0b9f15e,
and Mathlib 625d8914199bc567cca9b91f90e8e5afafa5ae51 were used on Linux
6.18.64 x86-64. Execution was limited to two CPUs.

The commands lake build, lake build Solution and
lake env lean verification/Check.lean all passed with exit 0.
The existing Moments.Checks, Moments.MainChecks and Moments.Section4Checks
modules also compiled. The source inventory and the check of the compiled
axiom reports passed.
All 26 required statement consumers compiled, and their transitive axiom
reports contain only propext, Classical.choice and Quot.sound.
The build emitted nonfatal module-system, deprecation and style warnings.

This compilation establishes that the packaged source and relocated bundled
library build with the pinned inputs. The historical Comparator and six-kernel
results below are preserved. No new Comparator or independent export/kernel
replay was performed for this build, and compilation alone does not establish
correspondence with the paper.

The tested source is exactly the snapshot at the source commit above. Subsequent changes add this
report and evidence, refresh source-binding metadata and the file manifest,
and leave mathematical code and build inputs unchanged.
[Build evidence](verification/evidence/clean-build-2026-12-10.txt) ·
[Statement and axiom output](verification/evidence/compilation-check-2026-12-10.txt) ·
[Environment, commands and input hashes](verification/evidence/clean-build-2026-12-10.json)

## Source checks on 10 December 2026

All 237 retained Lean files have the same executable tokens, non-comment
whitespace, indentation and line counts as the preceding snapshot. Six
comments in five project files use direct mathematical descriptions.
The mathematical source identifier, statement contracts, imports, namespaces,
proofs, toolchain, dependency pins and Comparator configurations are unchanged.
The inventory, hashes, local links, dependency closure, content exclusions and
ZIP payload checks passed. Historical checker logs retain their original
contents and outcomes. These lexical source checks are separate from the clean build recorded above
and the historical kernel verdicts below.

## Snapshot checks on 6 December 2026

The packaged production sources and both Comparator modules were compared
lexically with the sources covered by the existing evidence. All 236 copied
Lean files preserve executable tokens. 8 files have documentation-only
comment edits. QICLean and comparator source paths were relocated through
Lake srcDir entries. Namespace and import names, declaration statements,
proofs, the toolchain and public dependency revisions are preserved.

File inventory, hashes, local imports, dependency licences, documentation
links, statement contracts, isolated challenge placeholders and source-content
checks passed during packaging. The 26 signatures in statements.json were
taken from the existing checked challenge. The snapshot identifier is the
mathematical_source_sha256 field of verification/source.json.

At the 6 December packaging date, no fresh clean build or new Comparator/kernel
execution of the relocated snapshot had been performed. The verification
entry points and Check.lean had undergone static checks. The clean build above
now checks the srcDir arrangement and compiles the statement consumers.

## Historical evidence from 5 December 2026

The historical Linux run used Lean v4.36.0-rc1 at compiler
c9afcddf514a6772bd4d649f7cfc04eff0b9f15e, with Mathlib
625d8914199bc567cca9b91f90e8e5afafa5ae51 and the other locked revisions in
verification/source.json. Bubblewrap 0.12.0 ran inside an ephemeral offline
Linux container. The project build directory began empty.

The successful Comparator invocation exited 0, matched all 26 configured
statements and accepted their transitive axioms. Lean default, Lean paranoid,
lean4lean, Nanoda, con-leche and con-ron all accepted the same solution export.
lean4lean reported 62,571 declarations, and con-leche and con-ron each reported
62,570 declarations. The counts reflect their handling of generated syntax.

The ordinary project build completed 7,640 jobs. The existing regression
suite covered 2,870 coordinate cells, 140 selected rows, 285 spline-volume
cases and Hankel Taylor checks at sizes 1–4 through degree 6.
The wrapper compilation reported only propext, Classical.choice and Quot.sound
for all 26 declarations.

An earlier full invocation also reached the Comparator success verdict and
all six kernel acceptances, but its enclosing launcher exited 127 after a
script-edit error. It is not an end-to-end successful invocation.
The subsequent fixed launcher completed with exit 0.
The direct host bubblewrap probe failed on the UID map. The Docker route
provided the working sandbox.

## Evidence and source binding

The evidence files are selected verdict and axiom excerpts. Build path lines,
source-repository identifiers and other internal metadata were omitted.
Original log SHA-256 digests are retained in evidence/archival-hashes.json.
The mathematical source and configuration comparison is summarized in
[evidence/source-binding.json](verification/evidence/source-binding.json).
The originals retain their raw bytes in archival storage.

The source files underlying the historical exports are bound by lexical token
digests. The verdicts are historical results for those mathematical contents,
with the original layout. The current file manifest separately identifies the
relocated snapshot. No hosted automation outcome is asserted.
