# Dependencies

Lean is v4.36.0-rc1, compiler c9afcddf514a6772bd4d649f7cfc04eff0b9f15e.
Mathlib is 625d8914199bc567cca9b91f90e8e5afafa5ae51. All nine public packages
are pinned to full Git revisions in [lake-manifest.json](lake-manifest.json)
and [source.json](verification/source.json).

The 71-module QICLean source closure is included at vendor/QICLean/QICLean.
Its [upstream](https://github.com/LionSR/QICLean) revision is
603fc408b9f4c2a50f2475e1e44843fdc0a9c0ac.
The Apache-2.0 licence is retained at vendor/QICLean/LICENSE.
WeylCharacter.lean retains the local transparency option needed for the
project's elaboration settings. Its mathematical source matches that pin.

The QICLean library's srcDir is vendor/QICLean, preserving QICLean.* imports.
Comparator libraries use srcDir comparators. Public dependency revisions
and the default Moments build target retain their settings.
All required local imports are bundled. Only public dependencies and the
public toolchain are downloaded.

Moments/MatrixCharacters.lean extends the QICLean trace and Pieri arguments
from diagonal to arbitrary matrices and retains its attribution.
Local unitary representations, Haar orthogonality and coefficient identities
are proved in Moments modules.
