# First score 11, distinct off-score raw 12, and score 13 fail a fixed left cubic

**Result.** Retain real strict ordinary nineteen-stage ERK12 with the original protected full-spread, escaping, neutral six-root nonidentity hypotheses of the [actual census](../erk12-nineteen-protected-four-four-neutral-six-root-late-suffix/README.md). If the first positive honest score is physical 11 and two later retained raws have distinct reflected clocks outside all five positive scores, the next two actual rows cannot be a raw at 12 and the second positive score at 13. The placement of the other later raw after 13, including either endpoint, is unrestricted.

Only physical 18 is omitted. Use \(x\) for the reflected first score, \(e\) for the second score at physical 13, \(\delta\) for the actual raw-12 clock, and \(\tau\) for the remaining raw clock. The two off-score roots are distinct; both have zero ordinary and nonzero signed reads. Let \(\mathcal Y\) be the four fixed positive score labels after \(x\), \(T_4(Y)=\prod_{y\in\mathcal Y}(Y-y)\), and \(L_z\in YP_3\) the anchored cardinal at \(z\in\mathcal Y\). The strict comparison uses the [true original paid weighted row](../erk12-nineteen-protected-four-four-neutral-zero-complete-early-external/README.md#1-the-projection-does-not-move-the-initial-physical-rows) \(b\rho+sP_2\mapsto bJ\rho+sQ_3\), with \(J\) from reflected zero.

## 1. The actual raw and score cutoffs give a fixed left pencil

Set \(V_y=-s_y(y-\tau)/b_y\ne0\) and \(r_y=1/(V_yT_4'(y))\). Let \(T_{yz}=(JL_z)(y)\), and \(D=\operatorname{diag}(y)_{y\in\mathcal Y}\). Through actual raw 12 use the two true corrections \(Y-\tau,\ Y(Y-\tau)\) and anchored densities with values \(V_y,yV_y\) on the four later scores. Their advances must both vanish at actual raw 12 and at the still omitted later raw. After \(Y-\tau\) has been canceled in the advanced correction, the two measured quotient functions
\[
             H_0(y)=(TV)_y/V_y,\qquad H_1(y)=(TDV)_y/V_y
\]
are quadratic with the same actual root \(\delta\). In particular their two top interpolation tests give
\[
              \sum w_z=0,\qquad \sum z w_z=0,\qquad
                        w_z=V_z(r^\mathsf{T}T)_z .
\]
These follow from genuine strict output at raw 12, not from a choice of an auxiliary raw.

Independently, through **actual score 13 at \(e\)** take the ordinary anchored cardinal row \(bL_e(Y)\). The first score \(x\) and raw 12 are earlier, the other three positive scores cancel, and the still omitted raw \(\tau\) has weight zero. Its actual advance vanishes also at \(e\) by strictness and retains the required correction root \(\tau\). Thus \((JL_e)(y)/V_y\) is quadratic on all four measured sites, giving \((r^\mathsf{T}T)_e=0\), hence \(w_e=0\).

The two Vandermonde constraints and this measured zero imply
\[
 w_z=\frac{\lambda(z-e)}{T_4'(z)},\qquad
                r^\mathsf{T}\,[T-\lambda(D-eI)]=0
\]
for a common \(\lambda\ne0\). Nonzero follows because \(r\ne0,\ V_y\ne0\), and \(T\) is invertible: anchored primitive maps \(YP_3\) bijectively to \(Y^2P_3\), and evaluation of either space on the four distinct nonzero sites is an isomorphism. This is a **left** fixed pencil. Its determinant \(F_e(\lambda)\) has degree at most three because the diagonal shift at \(e\) is zero. The exact replay verifies a leading unit at its full degree three on each orientation.

## 2. Original homogeneous reconstruction and residue units

Choose three columns of \(T-\lambda(D-eI)\); their signed complementary minors supply a left-kernel candidate \(r_*(\lambda)\). At each split place the replay finds a triple whose four cofactor coordinates are all units modulo the exact monic cubic \(F_e\). In the original, the actual algebraic \(\lambda\) is integral at a place extending those fixed clocks since the actual polynomial has a leading unit. Hence this chosen cofactor row is nonzero at the actual \(\lambda\), and its three columns are independent. The actual \(r\) is proportional to \(r_*\). The other column is annihilated modulo \(F_e\) by the usual full determinant identity.

Use \(V_{*,y}=1/(r_{*,y}T_4'(y))\) to reconstruct \(H_0,H_1\); a common nonzero rescaling of \(V\) cancels in their ratios. Each is its exact quadratic interpolant on three fixed sites, also matching the fourth (checked in the quotient). At actual raw 12 both have the common finite root \(\delta\); their **padded degree-two** Sylvester determinant therefore vanishes even if either degree drops. There is no assumption of integrality or a fixed site for \(\delta\).

Run `node replay.js`. The 20 ordered actual orientations \(x,e\) at each of primes 653,1373 have unit cubic leader products \(406,1197\) and final Sylvester multiplication-norm products \(238,326\), respectively. For every orientation the replay checks all four usable cofactor guards, the exact quadratic readings and the entire quotient-unit test. The original fixed quintic leader 132 and all required distinct nonzero-site and primitive denominators are units there; the five fixed roots are integral with distinct reductions. The actual reduced \(\lambda\) therefore maps that quotient's unit Sylvester determinant to a nonzero value in the residue algebraic closure, a contradiction. No rational residue assumption on \(\lambda\) or \(\delta\) is made. Written exact scoped result, no native Lean claim.
