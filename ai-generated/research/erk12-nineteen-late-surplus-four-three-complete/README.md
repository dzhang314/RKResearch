# The late-surplus full-spread four-forward/three-adjoint case is empty

**Theorem.** No real, strictly explicit, nineteen-stage order-twelve
tableau satisfies all the following hypotheses: \(bA=b(I-C)\),
\((f_5,f_6)=(5,7)\), \(F_6=F_5+CF_5\), the late adjoint surplus
\((\dim L_4,\dim L_5)=(3,5)\), and a single clock escape from
\(W=L_5=\operatorname{Ann}E_6\) with head lengths \((r,q)=(4,3)\).
Here \(r=\dim(F_6/U)\) and \(q=\dim(W/K)\), with \(U,K\) the maximal
clock-invariant subspaces. Both stationary and nonstationary cases
are covered.

**Consequence.** With \(q=3\) and the other ambient hypotheses unchanged,
only **nonneutral \(r=2\)** remains. The [neutral-case
theorem](../erk12-nineteen-late-surplus-neutral-three-complete/README.md)
had already reduced the possibilities to nonneutral \(r=2,4\).
The [seventh-rank theorem](../erk12-nineteen-late-surplus-three-adjoint-forced-seventh/README.md)
forces \(f_7=10\) in the remaining case. No unrestricted nineteen-stage
exclusion or improved stage-count bound is asserted.

## The ninth physical row must satisfy one of two equations

Use the [eighth-row theorem and its physical
normalization](../erk12-nineteen-late-surplus-four-three-eighth-must-be-model/README.md).
Write \(s=c_3,\ x=c/s,\ V=w/w_3,\ H(X)=X^2(2-X),\
P(X)=\rho(sX)/w_3,\ b_0=\beta/s\). The ordered pair \(\beta,\epsilon\)
consists of two distinct proper Lobatto nodes; \(\rho\) is minus the
monic cubic on the other three. Stage 4 is the unique nonmodel donor.
Of stages 3,6,7, two are scored model stages at \(h,a\), and one
is the first peer at the doubled clock \(b_0\), with amplitude
\(v_1=H(b_0)\ne0,P(b_0)\). Stage 5 is scored at 2.
Stage 8 is a new model site with normalized clock \(y\); the other
proper failure first appears at 10 or 11. Consequently 9 is either
another new model site or the second peer at \(b_0\).

Write \(J(X)=(X-h)(X-a)(X-2)\). The preceding result supplies a
quadratic \(L\) fixed by the first three model readings and gives
two necessary eighth-row equations:
\[
 W^\sharp(y)=0,\quad \mathcal C(y)=0,\qquad
 W^\sharp(X)\coloneqq [W_0(X)+(W_1(X)-L(X))P(X)]/J(X),              \tag{1}
\]
where \(W_0=-X^3(3X^2-15X+20)/12,\ W_1=(14-3X^2-3X)/12\).
The [Cauchy quartic](../erk12-nineteen-late-surplus-four-three-last-two-clock-reconstruction/README.md)
\(\mathcal C\) uses the four actual model labels \(sh,sa,2s,sy\).
The proof will distinguish the two possible roles of row 9, without
choosing a role for either of the next two rows.

Take the [three actual inputs](../erk12-nineteen-late-surplus-four-three-doubled-fourth-forces-third-donor/README.md)
\(z_1,z_2,z_3\): a dirty-corrected \((x-2)(V-H)\), its clock
multiple \(xz_1\), and the dirty-corrected \(W-W_0-W_1V\), respectively.
The first two vanish through 7 and the third through 8. Thus on
row 9 the true primitives of \(z_3\) and \(z_2-yz_1\) both vanish.
The scalar parts of the three inputs are \(X^2(X-2)^2\),
\(X^3(X-2)^2\), and \(-W_0\); let \(I_i\) denote their integrals
from 0 to \(X\). On model rows the true primitives are \(I_i+P C_i\)
for cubics \(C_i\). They vanish at \(h,a,2,y\) by strictness.
For each \(i\), let \(C_i^0\) be the quadratic interpolant of
\(-I_i/P\) at \(h,a,2\). Set
\[
 D_i(X)\coloneqq [I_i(X)+P(X)C_i^0(X)]/J(X),\qquad
 C_i(X)=C_i^0(X)-J(X)D_i(y)/P(y).                                  \tag{2}
\]
Each \(D_i\) has degree at most three.

**If 9 is a model site** at clock \(X\), all four former labels
\(h,a,2,y\) differ from \(X\). Its \(i\)-th primitive is
\(J(X)(X-y)Y_i(X,y)/P(y)\), where
\[
 Y_i(X,y)\coloneqq [P(y)D_i(X)-P(X)D_i(y)]/(X-y).                   \tag{3}
\]
These are polynomials of bidegree at most \((2,2)\). The two true
zeros on row 9 imply
\[
 M(y)\coloneqq\operatorname{Res}^{2,2}_X(Y_3,Y_2-yY_1)=0.            \tag{4}
\]

**If 9 is the second peer**, let \(v_2\ne v_1\) be its nonzero
amplitude. The invariant correction on the nondirty \(\beta\)-fibre
is \(k v(v-P(b_0))\), \(k\ne0\). The full primitive there equals
\(I_i(b_0)+vC_i(b_0)+k_i v(v-P(b_0))\); the localized dirty
direction is absent and the two other invariant terms are
proportional on a single fibre. Its value at \(v_1\) is zero.
Eliminating \(k_i\) shows that its value at \(v_2\) is the common
nonzero factor \(-(v_2-v_1)/(v_1(v_1-P(b_0)))\) times
\[
 v_2[I_i(b_0)+v_1 C_i(b_0)]+(v_1-P(b_0))I_i(b_0).
\]
The two vanishing combinations on row 9 therefore give
\[
 B(y)\coloneqq P(y)\big\{ I_3(b_0)[C_2(b_0)-yC_1(b_0)]
       -[I_2(b_0)-yI_1(b_0)]C_3(b_0)\big\}=0.                      \tag{5}
\]
Indeed the coefficients of the unknown pair in this two-row system
are proportional to \(I_i\) and \(C_i\), and the coefficient
\(v_1v_2\) of \(C_i\) is nonzero. Formula (2) clears the denominator
in (5). The respective degree caps are \(10\) for \(M\) and \(4\)
for \(B\). Neither argument assumes all three primitives vanish on 9.

## Exact elimination for all ordered choices of proper nodes

The necessary forms are the primary projective resultant
\(\operatorname{Res}^{2,4}_y(W^\sharp,\mathcal C)\), and one of
the two secondary projective resultants with \(B\) or \(M\)
(nominal degrees \(4,10\)). The checker constructs these from
(1)--(5). It works over the degree-eight splitting field of the
five proper Lobatto nodes, with four ordered-pair Galois orbits.
A nonzero homogeneous resultant in one good reduction proves
nonvanishing in characteristic zero; no empirical search over
real parameters or inference from lack of modular points is used.

* **First peer at 3.** Then \(s=\beta\). As in the preceding theorem,
  use the unused harmonic root \(r\),
  \(d=\rho(sr),\ w_3=d/H(r)\), and
  \(J_2=[H(r)\rho(sX)-dH(X)]/(X-r)\). In the generic case \(J_2\)
  has nonzero leading coefficient; its two roots are \(h,a\).
  They differ, but the third root may coincide with one of them.
  The checker uses nonmonic \(J_2(X)(X-2)\) and common nonzero
  interpolation denominators; it checks the exact common division
  of the cleared \(W^\sharp\) by \(r^6(r-2)\).
  The resulting \(W^\sharp,\mathcal C\) have bidegrees \((1,2)\)
  and \((2,4)\) in \((r,y)\). The primary resultant divided
  **exactly** by \(d^2\) has degree two in \(r\), with \(d\ne0\).
  It retains full degree at 1021. Its gcd with **each** original
  secondary projection there is 1, in every orbit. If the unused
  harmonic root goes to infinity, \(w_3=s^3\) and \(P-H\) is
  quadratic. For all twenty ordered pairs its two roots and the
  homogeneous forms in (1) are checked directly; those forms already
  have no common projective zero.
* **First peer at 6 or 7.** Then \(h=1,\ w_3=\rho(s)\).
  With \(\rho=r_0+r_1X+r_2X^2-X^3\), the remaining equation is
  \(\ell a^2-B_1a-r_0=0\), where
  \(\ell=\rho(s)-s^3,\ B_1=r_0+r_1s\). When \(\ell\ne0\) use
  \(T=\ell a,\ T^2=B_1T+r_0\ell\), without dividing by a
  discriminant. Repeat (1)--(5) on this monic quadratic cover.
  The remainder of every division by \(J\) is checked to vanish on
  the cover. For \(u+vT\) the norm is \(u^2+B_1uv-r_0\ell v^2\).
  The primary norm has degree 128 in \(s\). Repeated exact gcd and
  division at the known base loci
  \[
   s,\ s-\beta,\ 2s-\beta,\ \rho(s),\ \rho(2s),\
   s^5 W_0(\beta/s),\ \ell,\ \ell-B_1-r_0,\
                \ell\beta^2-B_1\beta s-r_0s^2
  \]
  leaves degree 32. The first six loci are impossible for the actual
  real labels; the last three are tested next, not assumed away.
  The remaining degree-32 polynomial retains full degree at 1021 and
  is coprime to both **raw** secondary norms in all four orbits.
  Full primary degree ensures coprimality certifies a nonzero
  homogeneous resultant even if a secondary leading coefficient drops.
* **Three exceptional moving loci.** At a zero of \(\ell\), the only
  possible harmonic root is \(a=-r_0/B_1\). At the next locus one
  sheet has the prohibited \(a=1\), and the other has
  \(a=-r_0/\ell\). At the last locus the prohibited sheet has
  \(a=\beta/s\) and the other has \(a=-r_0s/(\ell\beta)\).
  For each of the twenty ordered pairs the three cubics split
  with three distinct roots in the good reduction. Their denominators
  and all cardinal differences are nonzero, and (1) has no common
  projective zero on any of the **180** remaining sheets. These
  checks run over a splitting field, not just its rational points.

Thus both possible ninth stages are impossible, finishing the
four/three chart. The artifact is an exact arithmetic replay of a
mathematical proof, not a Lean-native theorem.
