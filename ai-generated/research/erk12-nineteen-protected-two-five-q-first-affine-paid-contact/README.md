# The pole-free regular q-first tail needs an original compensated tap by row 13

**Result.** Retain the real strict nineteen-stage ordinary rooted
ERK12 protected flags
\[
 bA=bY,\quad (bA)_{18}\ne0,\quad (f_5,f_6)=(5,7),\quad
 F_6=F_5+CF_5,\quad(\dim L_4,\dim L_5;r,q)=(4,5;2,5).
\]
In the two-layer q-first singleton chart with nonconstant
affine \(Q\) sharing no root with \(F=XD_5\) and no occupied
active nonfixed pole, retain the original guards
\(D(r)D(x)\ne0,\ x\ne1\).
Then the true repeated clean recurrence permits at most
two extra clean reads with zero compensated right side,
and the actual physical rows 12 and 13 cannot both have
that right side zero. In particular at least one of
\(A_{12,11},A_{13,11},A_{13,12}\) is nonzero.
If the actual \(A_{12,11}=0\) and \(\Delta\ne0\), the
original affine-marker quadratic divides the scale-free
clean-eleven cubic as a whole. These are necessary
conditions, not an exclusion of the leading-regular
chart or a new stage bound.

## 1. The actual homogeneous marker is never identically zero

Use the normalized clocks \(2,z,r,x,y,u,v\) of the
original physical clean rows \(5,7,9,10,11,12,13\),
with \(t=c_3\ne0\). In this actual singleton bank they
are mutually distinct and nonzero; later clocks may
coincide with a dirty clock where allowed. The old3
clock exclusion is used only for \(x\ne1\), giving
\(E(x)\ne0\). The first five dirty axes are all present
by physical 8, and no further dirty coordinate is
inserted in these tail equations.

Use \(D,E,E_r,K,B_r,B_*,C_*,\tau,\delta,\Psi,F_*\)
and the actual \(M_X=W_X-5B_r(X)\) as in the
[true rank-collapse proof](../erk12-nineteen-protected-two-five-q-first-affine-rank-collapse/README.md).
The definitions of these coefficients do not require
\(\Delta\ne0\). Define the charge of a literal clean
donor by
\[
 \Xi(X)\coloneqq P_*(X)-\tau[M_X-5E(X)]-\delta E(X).
\]
The original definitions give \(\Xi(r)=\Xi(x)=0\).
For any later actual clean receiver at normalized
clock \(X\), subtract \(\tau\) and \(\delta\) times
the two genuine marked equations from the
[clean-only recurrence](../erk12-nineteen-protected-two-five-nonfixed-pole-q-first-late-recurrence/README.md#1-original-marked-equations-with-all-extra-donor-taps-kept).
This yields the exact physical identity
\[
  \Psi(X)M_X-F_*(X)=
       \sum_{\lambda\text{ after physical 10 and before the receiver}}
                          k_\lambda\Xi(\lambda),                 \tag{1}
\]
where \(k_\lambda\) is the actual normalized \(A\)-entry
of that receiver to the indicated clean **physical** donor.
The \(r,x\) terms vanished individually by their original
calibration. This use of the recurrence does not invoke
its separate later-pole identities.

Write
\[
 \begin{aligned}
 \Lambda(X)&=D_5(2t)+(X-2)
     \frac{8D_5(zt)/(z^2P)-D_5(2t)}{z-2},\\
 H(X)&=X(X-2)(X-z)(X-r)(X-x),\\
 N(X)&=-2\Psi(X)X D_5(tX)
             -3[5B_r(X)\Psi(X)+F_*(X)]\Lambda(X).
 \end{aligned}
\]
The normalization by actual clean5 and clean7 gives
\(-2X D_5(tX)=3W_X\Lambda(X)\) on every original clean.
In particular \(\Lambda\) is proportional to the original
nonconstant \(Q(tX)\) with a nonzero scalar. Its root \(e\)
satisfies \(e\ne0,\ D_5(te)\ne0\) by no sharing, and it
is nonzero at every actual clean clock.
The genuine earlier relations at \(0,2,z,r,x\) give
\(H\mid N\), including when \(\Psi\) vanishes at an anchor.
Set \(\Upsilon=N/H\in P_2\).

This polynomial is **not** identically zero. For if
\(N\equiv0\), its coefficient at \(X\) is \(2\Psi(0)\),
because \(D_5(0)=-1\) and both \(B_r,F_*\) have a
double zero at 0. Thus \(\Psi(0)=0\).
Evaluating at the actual formal affine root \(e\) of
\(\Lambda\) gives \(\Psi(e)=0\), using
\(e D_5(te)\ne0\). The affine \(\Psi\) would then
vanish identically. The equation \(N\equiv0\) would
force \(F_*\equiv0\), impossible: after factoring
\(X^2(X-2)(X-z)\), its quotient is
\[
 \tfrac12(X-2)(X-z)+\delta\mathcal Q(X)/(12P).
\]
Its value at 2 forces \(\delta=0\) because
\(\mathcal Q(2)=-4(z-2)\ne0\); with \(\delta=0\)
the quotient is plainly nonzero.
This proof never requires an actual physical receiver at
\(e\) or signs of ordinary weights.

At each later actual clean receiver, (1) and the original
marker give exactly
\[
 \Upsilon(X)=\frac{3\Lambda(X)}{H(X)}
       \sum_{\lambda\text{ after physical 10 and before the receiver}}
                                     k_\lambda\Xi(\lambda).     \tag{2}
\]
The factor is nonzero at every such \(X\), by the actual
distinct chronology. Since \(\Upsilon(y)=0\) by strictness,
equation (2) shows that the compensated sums at physical
12 and 13 cannot both vanish: otherwise \(y,u,v\) would be
three distinct zeros in degree at most two.
If \(\Xi(y)=0\), the sum at 12 is zero and the one at 13
is exactly \(k_{13,12}\Xi(u)\ne0\); in this case both
the true charge at \(u\) and \(A_{13,12}\) are nonzero.

## 2. A zero literal tap forces both exact remainder coefficients to vanish

Assume in addition that the actual \(A_{12,11}=0\)
and \(\Delta\ne0\) with the same determinant as in the
[rank-collapse proof](../erk12-nineteen-protected-two-five-q-first-affine-rank-collapse/README.md#2-four-true-kernel-models-and-their-model-primitive-equations).
Physical 12 then uses only the same previous donors as
physical 11. In particular the true grade-seven
\(\widehat A[(\widehat C-I)(\widehat C-2I)
 (\widehat C-zI)\widehat v]\) read there is computed by
the same \((r,x)\)-tap recovery, with literally no
contribution from \(y\). The true grade-six
\(YH\) input of the prior proof is numerically zero
through physical 10 after its actual \(U\)-clearing.
Its strict advance therefore vanishes also at
physical 12 because its one additional possible input
is multiplied by \(A_{12,11}=0\).
Use the same genuinely full four-column \(F_7\)
trace and the same original coefficients solved from
the first four nonzero clean observations. It follows
that the genuine scale-free quotient
\(\mathcal N_{YH}/H\), hence its \(C_1\) numerator,
vanishes at \(u\) as well as at \(y\).
This is not inferred from a zero **compensated** tap;
the individual zero \(A_{12,11}=0\) is necessary for the
argument.

Thus \(\Upsilon\), now a genuine quadratic by its two
distinct roots \(y,u\), divides \(C_1\) in
\(\mathbb R[X]\), including the case \(C_1\equiv0\).
Equivalently, write
\(\Upsilon=u_2X^2+u_1X+u_0\) and
\(C_1=c_3X^3+c_2X^2+c_1X+c_0\).
The following **two** small exact conditions hold at the
original data, with the earned unit \(u_2\ne0\):
\[
 \begin{aligned}
 0&=u_2^2 c_1-u_2u_1 c_2+(u_1^2-u_2u_0)c_3,\\
 0&=u_2^2 c_0-u_2u_0 c_2+u_1u_0 c_3 .
 \end{aligned}
\]
They follow by reducing \(u_2^2 C_1\) modulo
\(\Upsilon\), using \(u_2X^2=-u_1X-u_0\).
No scalar factor is stripped from an unguarded
resultant. The single clean-eleven cubic and these
two literal-zero-tap remainder conditions should not
be used interchangeably.

This proof is written exact original-tableau algebra.
It uses neither the occupied-pole specializations
nor any sign normalization, modular existence claim,
or native Lean assertion.
