# Corrections, formulations and scope

Locations refer to [arXiv:1905.06072v2](https://arxiv.org/html/1905.06072v2).
For precise HTML locations, C01 is line 612, C02 is 679–688, C03 is
842–858 and 906, C04 is 874–884, C05 is 927 and 940, C06 is 814–825
and the odd coefficient at 890–914, C07 is 1031 and 1061, C08 is 297,
C09 is 983, and C10 is 580–607. The pinned HTML digest is in source.json.

## C01 — §2.3 cross-reference

The reference to Part (3) of Definition 2.10 should identify Definition
2.11(3), which invokes Definition 2.10's monotonicity. Pattern.toBox and
Box.toPattern use the displayed inequalities. This editorial correction
has no effect on the count identity.

## C02 — Theorem 3.1, equation (5)

A dimension-only error proportional to \(\rho^{d-1}\) cannot hold uniformly
down to arbitrarily small radius for every body containing the origin when
\(d>1\). A small ball has one lattice point and vanishing volume.
The large-radius interpretation avoids this example.
Moments.Cubes.lattice_isBigO_of_ball proves the fixed compact convex body's
dilation estimate using a contained positive-radius ball, with a constant
that can depend on the body. Moments.Analytic.latticeEstimate discharges the
premises for the paper's polytope. This alternative proof suffices for
Theorem 1.1. The full generic printed theorem is outside formalised scope.

## C03 — §4.1 common-top kernel and Proposition 4.1, odd case

The printed common-top integral is over an unbounded Weyl chamber.
The coefficient polytope requires the common top in \([0,1]\).
The corrected integral uses \(W^n_{[0,1]}\).
ContinuousGT.centralKernel and centralVolume_eq_kernel implement this
domain. The declaration unbounded_central_top_volume gives a small
counterexample to finiteness of the unbounded formulation.
The introductory prose calls this an even-case factor, whereas it occurs
in the odd formula. Pyramid.proposition_4_1 uses the bounded kernel.
This changes the literal coefficient formula and preserves the original
polytope coefficient in Theorem 1.1.

## C04 — Proposition 4.1, even descending width

The first decreasing cut has width \((k-2)\beta\), rather than the printed
\((k-1)\beta\). The row lengths are
\(2\beta,4\beta,\ldots,k\beta,\ldots,4\beta,2\beta\).
For \(k=2\), the decreasing side product is empty.
Pyramid.proposition_4_1_even uses these lengths. The coefficient remains
the original polytope volume.

## C05 — Proof of Proposition 4.1, even middle constraint

The two middle delta constraints describe the same equation and occur once.
A literal square of the Dirac delta does not define that slice.
The paper identifies the extra constraint as superfluous.
Moments.even_middle, Pyramid.selected_middle_unique and the product slice
measure implement one pivot and unit Jacobian per independent equation.

## C06 — §4.1 gap one and the odd coefficient at \(\beta=1\)

The printed trapezoid setup assumes gap at least two. The coefficient at
\(\beta=1\) also needs gap one, the direct interlacing indicator and
volume of the zero-dimensional internal-coordinate space.
ContinuousGT.trapezoidVolume and the bounded kernel use this extension.
Pyramid.one_no_selected covers the empty cut family at \(k=1\).
These supply the boundary cases of Proposition 4.1.

## C07 — §4.3 Fourier delta and logarithmic derivative

The standalone Fourier expression for a delta is distributional.
Slices.sliceDensity_fourier_inversion proves pointwise inversion of an
actual continuous compactly supported density with integrable transform.
Pyramid.leadingCoefficient_two_fourier gives the positive phase and the
exact Barnes normalizer.
The complex logarithmic derivative means \(D'/D\) where \(D\ne0\), agreeing
with any local logarithm's derivative. Hankel.section4_painleve has that
explicit domain. Hankel.section4_painleve_real uses proved nonvanishing on
the real line. These give precise analytic meanings to §4.3.

## C08 — §1.2 historical finite product at \(k=1\)

The printed product over \(1\le i,j\le\beta-1\) gives 1 at \(\beta=1\),
whereas the moment is \(N+1\). The integer-parameter product with the
intended indexing is
\(\prod_{i,j=0}^{\beta-1}(1+N/(i+j+1))\).
The assertion for arbitrary real \(\beta\) needs integrability conditions.
At \(N=1\) the singularity behaves like \(|t|^{2\beta}\), divergent for
\(\beta\le-1/2\).
Analytic.moment_first proves \(N+1\) at \(\beta=1\). The corrected general
Selberg product is outside the proved coverage. The main theorem and exact
counts use positive integer parameters and do not depend on this product.

## C09 — §4.2 two-knot B-spline endpoint

For two knots \(y_1<y_2\), the strict truncated-power expression at
\(a=y_1\) is \(1/(y_2-y_1)\), conflicting with vanishing outside the open
knot interval at the endpoint. The alternate pointwise characterization needs
an endpoint convention or restriction to at least three knots with the
two-knot case separate. Splines.bSpline uses the explicit expression.
Equation (9) uses at least three knots and remains valid.
The general smoothness and uniqueness characterization is outside scope.

## C10 — §2.3 second-row illustration

The row of length \(2k\beta-2\) in the illustration requires \(k\beta\ge2\).
The smallest case has zero row length and an illustrative index at zero.
The general coordinate displays and Moments.gtArrayEquiv cover that case.

## Limits of coverage

Remark 1.2's general polynomiality, arbitrary-top tableau preliminaries,
historical real-parameter evaluations and extreme-value conjectures are
outside the proved coverage. The final \(k=3\) Hankel representation is an
open question in the paper. Its coefficient block specialisation follows
from the general formulas. The paper has no appendix.
