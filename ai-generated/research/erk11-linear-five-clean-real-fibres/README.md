# The literal prefix atom closes the true-linear seven-clean ERK11 chart

**Result.** In the maximal all-live rank-two nonhalf endpoint case, no real
17-stage ERK11 tableau has ten distinct carrier clocks, seven distinct
active clean clocks, and the genuine linear carrier profile \(t=2\).
In fact the two exact exclusions work over characteristic-zero fields.
This does not exclude a clean-clock repeat on that profile, the quadratic
profile, a different carrier count, or a different endpoint hypothesis.
The unrestricted real ERK11 interval remains **17–18**.

We use the [physical carrier-trace proof](../erk11-nonhalf-five-clean-carrier-quotient/README.md),
the [true-linear width model](../erk11-nonhalf-five-clean-linear-profile/README.md),
and the [two-generator endpoint tail](../ERK11-TWO-GENERATOR-ENDPOINT-TAIL.md).
The grade is rooted degree minus one. The ten carriers are all at
mutually distinct clocks; six are among the first eleven actual stages,
and four (rows 12, 14, 15, and 16) follow. The seven clean rows have
physical chronology \(0,r,s,u,v,\theta,1\); the first five are among
the first eleven, and the last two are rows 13 and 17. All ordinary
weights are live. The clean labels are pairwise distinct and disjoint
from the virtual clock \(\alpha\); we do not assume they are disjoint
from the physical carrier clocks. Up to nonzero scaling the selector
\(U\in E_2\) has scalar model \(Q(X)=X-\alpha\), with
\(\alpha=2r/3\), \(\theta=r-1/2\), and \(y=1-\theta\ne0\).

## 1. A paid read of the literal eleventh prefix atom

The restriction of the **actual numerical** \(E_5\) to the first
eleven physical rows has rank eleven. Choose a grade-five lift
\((V,P)\) which is zero at the first ten literal rows and 1 at row 11.
It is not assumed to be a coordinate vector on the whole tableau.
Write \(Y=1-X\). The two-generator tail supplies through grade six
two exact weighted outputs that factor on the first eleven numerical
rows, with scalar weights, up to nonzero scalars,
\[
 W_1(X)=Y^2(Y-y)^2,\qquad W_2(X)=Y(Y-y)(2y-3Y).
\]
Factoring on the prefix is needed only on \(E_6\); there is no claim
that unmodified full-tableau shifted rows vanish slotwise on the tail.

Strictness kills the **actual** \(AV\) on the first eleven physical
rows, including row 11. Its grade is at most six, and its model is
\(\mathcal I P(X)=\int_0^X P(Z)\,dZ\). The two paid reads give
\[
 0=\int_0^1 W_i\,\mathcal I P
   =\int_0^1 P\,J_i,\qquad
 J_i(X)=\int_X^1 W_i(Z)\,dZ,\quad i=1,2.                 \tag{1}
\]
The second equality is polynomial Fubini and does not require reverse
order. The rooted pairing with \(J_i(C)\) is also paid: \(J_1,J_2\)
have degrees five and four, respectively, so cost at most ten with
\(V\). Thus \(\int P J_i=\sum_j b_j V_j J_i(c_j)\).

## 2. Row 11 a carrier

Let \(f=A(C^2U)-\mathcal I(X^2 Q)(C)\in F_5\). Its actual clean values
are determined by the forward square model, and \(f(r)=-r^4/36\ne0\).
Since \(\dim E_5=11\), the scalar grade-five models are unique and
span dimension six; \(F_5\) has dimension five. The four independent
pure vectors \(\delta C^j\), \(0\le j\le3\), vanish at all clean rows.
Consequently \(V=P(C)+\delta S(C)+\gamma f\) for some \(S\) of
degree at most three. Let \(H_5=X(X-r)(X-s)(X-u)(X-v)\) and let
\(\bar f\) be the degree-at-most-four interpolant of the literal \(f\)
values at these five early clean rows. All five are in rows 1–10 in
this split, so
\[
                   P=-\gamma\bar f+\lambda H_5.           \tag{2}
\]
If \(\gamma=\lambda=0\), then \(V=\delta S(C)\). Its first five
carrier entries vanish, and their clocks are distinct and defects
nonzero; this would imply \(S=0\), contradicting \(V_{11}=1\).
Thus the coefficient vector in (2) is nonzero, even if either
individual coefficient vanishes.

Apply (1) to (2). Multiplying the two equations and subtracting gives
the scalar atom determinant
\[
 B=\left(\int J_1\bar f\right)\left(\int J_2 H_5\right)
  -\left(\int J_2\bar f\right)\left(\int J_1 H_5\right)=0. \tag{3}
\]
Nothing is divided by either of the four individual integrals.
In the frozen linear width model write \(R_f\) for the forward
barycentric numerator, \(F_8\) for the finite hull and \(K\) for its
Lagrange weight numerator. Then
\(\bar f=(R_f K^{-1}\bmod F_8)\bmod H_5\): \(H_5\) divides the
monic \(F_8\), and this reads the actual clean \(f\) values
\(R_f(x)/K(x)\), not the independent infinity coordinate.
Its computation is regular at every actual specialization:
\(D\ne0\) in the inherited reconstruction, the finite hull has
simple roots, and all finite weights are nonzero. Thus multiplication
by \(K\) in the monic quotient is invertible by Cramer's rule there.
No pivot from the symbolic Euclidean path is being imposed on a
specialized tableau.

Let \(F,G\in\mathbb Q[r,s]\) be the prior reduced numerators of the
paid square and the quadratic norm of the paid mixed pairing. The
frozen \(E=\operatorname{Res}_s(F,G)\) has degree 828. The reduced
numerator of (3) has bidegree \((11,3)\), and the replay computes
\[
 \deg E_B=216,\quad E_B=\operatorname{Res}_s(F,\operatorname{num}B),
 \qquad \gcd(E,E_B)=r^{18}\quad\text{(monic)}.
\]
A common finite \(s\) forces both padded Sylvester determinants to
vanish, including after leading-degree drops. The exact gcd leaves
only \(r=0\), which is not a distinct nonorigin clean clock. This
closes the carrier placement independently of the other split.

## 3. Row 11 a clean stage

In this split row 11 is \(v\). Its first ten physical rows include
all six early carriers. The degree-at-most-five **actual carrier
trace** of \(V\) vanishes at their six distinct carrier clocks, so
it is identically zero on all ten carriers. Thus the full \(V\)
can be supported only at \(v,\theta,1\). From the paid pairing
following (1) and \(J_i(1)=0\),
\[
 b_v J_i(v)+b_\theta V_\theta J_i(\theta)=0,\qquad i=1,2.
\]
Since \(b_v\ne0\) and \(V_{11}=1\), this forces
\(J_1(v)J_2(\theta)-J_2(v)J_1(\theta)=0\).
It imposes no nonzero assumption on the coordinate at \(\theta\)
or at 1, or on an individual backward value.

With \(w=1-v\), the backward primitives are
\[
 J_1(v)=\frac{w^3(6w^2-15yw+10y^2)}{30},\qquad
 J_2(v)=-\frac{w^2(9w^2-20yw+12y^2)}{12}.
\]
Use \(w=y\) at \(\theta\). The crossed determinant is
\[
        -\frac{w^2 y^4(w-y)^2(w-2y)}{60}.
\]
Here \(y\ne0,\ w\ne0,\ w-y\ne0\) by the actual clock
assumptions. Thus the last early clean clock is forced to
\(v=1-2y=2r-2\). This equals the clock of carrier row 12 and
is **not** treated as impossible by distinctness of clean sites.

Let \(v_0=2r-2\). The inherited hull reconstruction satisfies
\(v^2-\sigma v+\tau=0\); hence
\(C=\operatorname{num}(v_0^2-\sigma v_0+\tau)\) vanishes.
This uses the physical pivot \(D=m_0m_2-m_1^2\ne0\), whose
exact check on any genuine tableau is
\[
        D=\lambda_u\lambda_v(u-v)^2\ne0,
        \quad\lambda_i=b_iQ(i) B_5(i)\ (i=u,v),
        \quad B_5(X)=X(X-1)(X-\theta)(X-r)(X-s).
\]
Every factor is live by the distinct active hypotheses. In
particular, any projected point with \(D=0\) is not a singular
tableau missed by the reconstruction.

The exact clean projection and gcd are
\[
\begin{aligned}
 \operatorname{bideg} C&=(8,2),&
 E_C&=\operatorname{Res}_s(F,C),&\deg E_C&=164,\\
 \gcd(E,E_C)&=\operatorname{monic}(M)^6,&
 M(r)&=(4r-3)P_8(r),
\end{aligned}
\]
where
\[
 P_8(r)=9408r^8-56448r^7+144368r^6-205128r^5
   +176792r^4-94542r^3+30682r^2-5577r+447 .
\]
No isolation of its real roots and no division in those
fibres is needed. Write \(C=\sum_{j=0}^2 C_j(r)s^j\) and
\(D=\sum_{j=0}^2 D_j(r)s^j\), with rational coefficients.
The exact replay verifies
\[
 \gcd(C_2,M)=1,\qquad
 D_0C_2-C_0D_2\equiv D_1C_2-C_1D_2\equiv0\pmod M .
\]
Thus at **every** candidate \(r\), \(C_2(r)\ne0\) and
\(C_2D=D_2C\). Necessity of \(C=0\) forces \(D=0\), contradicting
the literal two-charge identity. This handles \(r=3/4\) and every
root of \(P_8\), without assuming any generic real fibre.

## Replay and proof scope

Run `python replay.py` using `python-flint==0.9.0` with assertions
active, with the frozen linear width packet as a sibling. The
`--carrier` and `--clean` switches independently replay the two
chronologies. `--emit` outputs the coefficient arrays for the
small Lean exact arithmetic certificate. The resultants and gcds
are rational computations; the two stock Lean files check the
cleared determinant, clock factor, companion identity, and exact
integer convolution/Bézout arithmetic for the surviving clean
projection. They do not formalize the inherited rooted flags or
the degree-828 resultant. No real-only ordering or root-isolation
assumption enters the mathematical exclusions.
