# Moments of moments and lattice point counts

Lean 4 formalisation of *Moments of moments of characteristic polynomials of
random unitary matrices and lattice point counts*, arXiv:1905.06072v2,
15 February 2020.

For fixed positive integers \(k,\beta\), the main theorem proves
\[
\operatorname{MoM}_N(k,\beta)
=c_{k,\beta}N^{k^2\beta^2-k+1}
+O_{k,\beta}(N^{k^2\beta^2-k}),\qquad c_{k,\beta}>0.
\]
The moment uses normalized Haar measure on \(U(N)\). The coefficient is
Lebesgue volume in the independent coordinates of the paper's polytope.
The exact tableau, constrained Gelfand–Tsetlin pattern and monotone array
counts, coordinate bijection and coefficient formulas involving B-splines,
Hankel determinants and the sigma form of Painlevé V are proved.

The root module is Moments.lean. Main entry points are
Moments.Analytic.theorem1_1_positive, Moments.gtArrayEquiv,
Moments.Analytic.proposition_2_7, Moments.Analytic.momentCountIdentity,
Moments.Analytic.proposition_2_12, Moments.Pyramid.proposition_4_1,
Moments.Pyramid.leadingCoefficient_two_fourier and
Moments.Hankel.section4_painleve_real.

Install the exact toolchain in lean-toolchain. From the root, run:

    lake exe cache get
    lake build
    python3 verification/check.py
    scripts/verify.sh

The final command runs sandboxed Comparator verification, a project build
and explicit statement and axiom checks. It requires Linux with working
bubblewrap namespaces. scripts/verify-comparator.sh --paranoid adds all five
external checkers bundled with the pinned toolchain. The --independent option
selects lean4lean in addition to the default kernel. A Docker host permitting
nested namespaces can use scripts/verify-comparator-container.sh --paranoid.

The [correspondence](CORRESPONDENCE.md) gives exact declarations and coverage.
The [corrections](CORRECTIONS.md) explain differences from the printed formulas.
[Verification commands](VERIFICATION.md) and the
[verification report](VERIFICATION_REPORT.md) distinguish historical checker
results from source checks performed for this snapshot.

Lean is pinned to v4.36.0-rc1. Every public dependency is locked by full
revision. QICLean source is bundled under vendor/QICLean.
See [dependencies](DEPENDENCIES.md), [references](REFERENCES.md) and
[third-party notices](THIRD_PARTY_NOTICES.md).
Distributed under the [Apache License 2.0](LICENSE).
Citation metadata is in [CITATION.cff](CITATION.cff).
