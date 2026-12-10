# Reproducing verification

Use Linux and the exact release in lean-toolchain. Python 3.11 or newer,
Git and a working bubblewrap installation are required. Populate public
dependencies and check the source inventory with:

    lake exe cache get
    python3 verification/check.py

The full verification entry point is:

    scripts/verify.sh

It checks the file and Lean token manifests, invokes the real bundled Lake
Comparator with bubblewrap enabled, builds the default project target, then
compiles verification/Check.lean and checks its transitive axiom reports.
The allowed axioms are propext, Classical.choice and Quot.sound.
Challenge.lean has 26 intentional theorem placeholders. Production source,
Solution.lean and Check.lean have none.

Use scripts/verify-comparator.sh --independent to run lean4lean with the
default kernel. Use --paranoid to run Lean paranoid, lean4lean, Nanoda,
con-leche and con-ron in addition to the default Lean kernel.
Logs, commands and exit statuses are saved below .lake/release-verification.
Failures stop the script. Comparator's sandbox remains enabled.

For a local Docker daemon permitting nested namespace and mount operations,
scripts/verify-comparator-container.sh --paranoid creates an ephemeral offline
Linux container. The toolchain is mounted read-only. The checking source and
public dependency cache are streamed into the container's own filesystem.
The outer container permits nested bubblewrap. Source streams are restricted
to a local Unix Docker socket.

Challenge and Solution use separately written theorem declarations against
the same fixed definitions. Some definitions share modules with proved
lemmas. The trusted direct project imports are UnitaryMoments, TableauContent,
Section4Splines, TrapezoidSplineExpression, VandermondeSlice,
HankelDerivatives, KernelBoundary and SliceDensityFourier.
Their local import closure has 110 modules and no QICLean import. It includes
the specialised lattice estimate and some coefficient proofs. The main
analytic proof, Fourier coefficient and Painlevé endpoint proof are supplied
on the solution side. The written signatures and mathematical source files
are recorded in the verification manifests.

The lightweight command checks source identity and packaging. It does not
invoke Lean or perform a kernel check. The [verification report](VERIFICATION_REPORT.md)
records completed checks and their exact scope.
