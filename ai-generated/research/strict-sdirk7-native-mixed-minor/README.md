# Exact spacing and the repeated-clock masks in a mixed strict SDIRK7 chart

Follow-up to [the native degree-30 mixed projection](../strict-sdirk7-native-mixed-projection/README.md).
Throughout, `HasOrder 7` is **ordinary** order at least seven for the original
eight-stage lower triangular tableau, whose diagonal is a common nonzero
\(\gamma\). Put \(z=\gamma^{-1}\). Denote the front or rear zero-near-tap
phase by Z and the arithmetic phase by A. The prior native projection applies
in the Z/A and A/Z orientations when the actual A-bank stride \(v\ne1,2\);
Z/A also requires the indicated live third-from-last weight, earned in the
visible-weighted-seed chart. No reverse tableau is assumed to have order.

## 1. Coefficient bridge and the exact actual spacing

`SDIRKSevenCoprimeResultantTransfer.lean` proves that the coefficient-list
resultant in the parent packet is nonzero when its prescribed leading
coefficients survive and the two corresponding polynomials are coprime.
It identifies the transpose shifted-coefficient matrix with the coefficients
of \(qU+pV\), for \(\deg U<\deg p,\ \deg V<\deg q\). Coprimality makes this
map injective; its source and target have equal finite dimension. The
prior integer determinant transfer then rejects a common root in any
injective characteristic-zero coefficient extension if this residue
certificate is available. In particular no reduction of a hypothetical
characteristic-zero root is assumed.

The concrete certificate uses the degree-30 horizon polynomial
\(F=F_{30}\) and the **full** degree-24 spacing cofactor \(\Delta\) of the
parent packet. Their integer leading coefficients \(11,-1\) survive modulo
13. In the independent `Init`-only `SDIRKSevenMixedMinorReceipt.lean`, the
entire integer coefficient-list identity \(UF+V\Delta=1+13W\) is checked
without axioms or native evaluation, with multiplier degrees at most
\(23,29\) and coefficient range \(0,\ldots,53\). Reduction modulo 13
turns it into the Bézout witness in `SDIRKSevenMixedMinorTransfer.lean`,
which proves `no_common_mixed_list_roots` over any field of characteristic
zero. In `SDIRKSevenMixedMinorGuard.lean`, exact evaluation lemmas identify
the integer arrays with `mixedFactor30` and `mixedFiberDen`,
including the original horizon factors. This proves
`mixedFiberDen_ne_zero_of_factor30`, not just nonvanishing at the real boxes.
`MixedProjectionRead.spacing_exact` now turns the previous multiplied
relation \(\Delta(z)v=N(z)\) into
\[
v=N(z)/\Delta(z)
\]
without an additional minor hypothesis. `actual_ZA_spacing_exact` and
`actual_AZ_spacing_exact` apply it to the original tableau. They do not claim
a mixed-phase contradiction by themselves.

Build dependencies in this order:

1. `SDIRKSevenMixedMinorReceipt.lean` (stock `Init`);
2. `SDIRKSevenCoprimeResultantTransfer.lean`, after the parent
   `SDIRKSevenCoefficientResultant`;
3. `SDIRKSevenMixedMinorTransfer.lean` (also imports the small Mathlib
   `Mathlib.Algebra.Field.ZMod` module; it must be present in a slim cache);
4. `SDIRKSevenMixedMinorGuard.lean`, after the parent
   `SDIRKSevenMixedProjection`.

For the Mathlib leaves use `lean -j1 -M3500 -o "$OUT/Module.olean" Module.lean`,
with `LEAN_PATH` including `$OUT` and the pinned Mathlib/package libraries.
Tested with Lean `4.36.0` (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and
Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The independent integer
receipt also passes stock Lean 4.34.1, 4.35.0, 4.36.0, and 4.37.0-rc1.
No stock-only/four-release claim for the Mathlib-dependent modules.

## 2. Physical repeated labels: exact companion proof, not native

Assume the actual weighted quadratic seed is visible (in particular this is
the chart for an all-active candidate); this gives a nonzero terminal
normalizer and earns the live third-from-last weight used in the rear near-edge contact. Work in the canonical scalar
orientation with Z on the left and A on the right, reordering the scalar
samples and sending \(X\) to \(z-X\) for A/Z only. Set
\[
H(X)=1-2X+X^2/2,\qquad
K(Y)=v^2(v-1)-v(v-2)(2v-1)Y+(v-2)(v-1)^2Y^2/2,
\quad G=(J-I)K,
\]
where \(Jf(Y)=\int_0^Y f(t)\,dt\) denotes the formal polynomial primitive.
The canonical eight **physical** clocks in order are
\[
1,\quad 1+u,\quad 3-u,\quad a,\quad c,\quad
z-1-2v,\quad z-1-v,\quad z-1.
\]
The two variable clocks \(1+u,3-u\) are distinct and neither is \(1\):
the actual Z phase has \(u\notin\{0,1,2\}\). The original scalar crossing
equations give \(a=zL/T,\ c=zM/T\), once \(T\ne0\); in A/Z this is the
literal scalar reflection of the two original center equations. The
companion earns this \(T\ne0\) from the decoded joint degree-30 polynomial.
It also earns separation of the other six fixed clocks and shows that no
two distinct fixed clocks sum to four. Thus at most one of the variable
clocks hits a fixed clock. As an independent check on the double-hit
conclusion, the fixed-six monic nodal polynomial has nonzero uniform mean,
incompatible with paid precision six if both hits occur.

For a single hit \(t\), it must be at one of the five fixed clocks other
than \(1\), and the other variable clock is \(4-t\). There are exactly seven
sites. Let \(U(X)\) be their monic nodal polynomial, and let
\(\mathcal I_z(X^j)=z^j/(j+1)\) be the formal uniform mean. At a site \(x\)
the actual grouped weight \(B(x)\) has the cardinal numerator
\[
 B(x)U'(x)=W(x):=\mathcal I_z\big[U(X)/(X-x)\big]
\]
by ordinary scalar precision six. For the actual grade-two quadratic seed
\(g\), let \(m(x)=\sum_{i:x_i=x} b_i g_i\). Its five paid moments
\(\sum_x m(x)x^j=0\) for \(0\le j\le4\) imply that \(m(x)U'(x)\) is
affine in \(x\). Indeed for \(P\) of degree at most five
\(\sum_x P(x)/U'(x)=0\), and for \(P=X^6\) that sum equals \(1\), by
Lagrange interpolation. The two affine numerators give linearly independent
vectors in the five-moment nullspace and its dimension is two by the
Vandermonde rank on seven distinct sites.

The true singleton probes for the determinant are as follows.

- If the hit is at \(a\) or \(c\), all three arithmetic bank sites remain
  physical singletons.
- If the hit is at an arithmetic bank clock, retain the other two arithmetic
  physical sites and use the true single center \(c\). With \(y=z-x\)
  and an arithmetic-side seed scale \(\sigma\ne0\), the three bank seed
  values are \(\sigma K(y)/K(1)\). For \(c\), the paid fourth-read law is
  \[
  \ell(z-c)\,g_c/\sigma+G(z-c)=0,\qquad
  \ell(1)=-G(1),\quad
  \ell(1+v)=-G(1+v)/\kappa(v),\quad
  \kappa(v)=1+2v-v^2 ,
  \]
  where \(\ell\) is affine. In Z/A this is the actual fourth adjoint cut
  in [the written proof](../strict-sdirk7-eight-real-one-zero-tap/README.md#1-fixed-spectral-data-and-one-true-rear-fourth-read):
  advance the already cleared grade-two rear row by the strict part.
  Subtract its model \(bG(z-C)\) and pair with the grade-three column
  space (total word grade six). The difference lies in the actual
  two-dimensional annihilator spanned by \(b\odot g\) and its clock
  multiple. Its last two physical entries identify \(\ell\), since the
  corresponding weights, seeds and label difference are nonzero. The
  advanced row literally vanishes at the adjacent middle slot. For the
  determinant we only need this equation **multiplied by the weight of
  that slot**; we never divide by a possibly zero middle weight. In A/Z
  use the original forward strict-part fourth read instead: its advanced
  column minus \(G(C){\bf1}\) lies in the original \(F_3\), spanned by
  \(g,Cg\). The first two physical values identify the same affine
  coefficient, and its zero at the original fourth stage supplies the
  canonical center \(c\) equation. Reflection of scalar moments uses
  \(X\mapsto z-X\) and carries the original moment/annihilator equations,
  not ordinary order of a reverse method.

Multiplying the proposed affine numerator at these three sites by the
common nonzero scalar \(K(1)/\sigma\), the values to compare are
\(W(x)K(z-x)\) at the bank sites and
\(-W(c)K(1)G(z-c)/\ell(z-c)\) for the center replacement. The required
three-point collinearity determinant must vanish. There is no grouped
weight-splitting premise on the hit itself.

`check-mixed-clock-repeats.py` takes the previous projection directory
(optional argument defaults to the adjacent packet). It reconstructs the
two coefficient cubics, \(\Delta,N\), the exact \(v\) decode and actual
center reads, and works in the degree-preserved residue quotient at 13.
The three distinct residue factor degrees are \(6,12,12\). It checks
\(T,v,\kappa(v),K(1)\), all displayed separation denominators, all used
values of \(\ell(z-c)\), and every one of the five collinearity determinants
are units. To lift, \(F_{30}\) is monic up to a unit in
\(\mathbb Z_{(13)}\); its quotient is finite free. The multiplication
determinant of each checked element is a unit by reduction, so the
inverses and the final obstructions hold in that quotient, and hence in
any characteristic-zero evaluation. This does not assume that a candidate
root itself has a residue at 13. Run `python3 -B check-mixed-clock-repeats.py`
with Python 3 and SymPy.

Consequently the guarded degree-30 mixed chart with visible weighted seed
cannot realize any repeated physical clock. This companion gives the same
collision exclusion in the original two orientations without reverse
ordinary order, using one direct decode in the horizon quotient. The
all-distinct mixed case and exceptional strides \(1,2\) are separately
treated in the written exact packets; they are **not** native consequences
of this packet.
