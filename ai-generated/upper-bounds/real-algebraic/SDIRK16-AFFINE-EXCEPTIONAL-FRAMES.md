# Exceptional clock frames in the affine SDIRK10 case

These proofs continue the [affine clock argument](SDIRK16-AFFINE-OLD-PAIR.md). Together with that argument and the [vanishing third component case](SDIRK16-AFFINE-ZERO-THIRD.md), they prove that only finitely many ordered clock frames survive in the stated no-mask chart, with no exceptional parameter values left outside the finiteness statement. They do not decide whether any of those frames support a tableau.

**Denominator-free projection.** In the third-row eliminations below the clock relation is \(E_1=TE_0\) before division. For \(R_T(i)=R_0(i)+TR_1(i)+T^2R_2(i)\), the homogenized form
\[
 R_0(i)E_0^2+R_1(i)E_0E_1+R_2(i)E_1^2=E_0^2R_T(i)
\]
vanishes at every actual third row, including \(E_0=E_1=0\). Thus the polynomial constraints are necessary even at zero pivots. The exact covers then separate the pivots before computing \(T\) or \(\tau\).

## Affine old pair with vanishing cubic coefficient

Keep the affine-old-pair hypotheses: the fixed-head real causal
physical chart, ordinary order ten, \(M\mathbf g\ne0\),
\(g_2\ne0\), no length-three mean kernel, \(b=2a-1\), both
endpoints outside the old labels. This supplement assumes
**no masks and \(\gamma=0\)** and excludes this exceptional slice.
Here \(\gamma\) denotes the cubic coefficient in \(JK+cK=\gamma Q\)
from the affine companion, not a pure mean-kernel coefficient.

The formula for \(\gamma\) leaves \(a=2,3\) (the other factors
are guarded by the actual old frame). The two cases are
\[
 \begin{array}{c|c|c|c|c}
 a &(1,a,b)&K&C&i_0\\\hline
 2&(1,2,3)&X/2&1-X/2&2\\
 3&(1,3,5)&1/2&1-X&1
 \end{array}
\]
where \(i_0\) is the unique old zero of \(C\).
The actual old-null input \(K(\mathbf x)-\mathbf g\)
has mean \(V=EK-u\), and \(U=SV=(1-C)V\)
because \(JK+cK=0\). Its paid commutator is the
nonzero old-null pure mean \(Z=(XS-SX-S^2)V\).
In both cases all old \(g_i=K(i)\) are nonzero.

For notation in the shared reconstruction condition put
\(t=V_w/Q(w)\), \(\chi=u_w p_Z(w)/(R_T(i_0)Q(w))\).
Whenever \(R_T(i_0)\ne0\), interpolation of the pure line
as in the complementary exceptional note gives
\[
 G(t,\chi)=D_w\chi R_T(i_0)-
 \sum_{i\in\{1,a,b\}}\frac{R_T(i)}{Q_i(i)}
 \left[\frac{D_w}{g_i}(k_i^*(w)-tQ_i(w))+N_i\right]=0. \tag{1}
\]
Here \(Q_i=Q/(X-i)\), \(k_i^*(w)=(K(w)-K(i))/(w-i)\),
\(N_i=\mathcal M(Q_i(X-T)(X-\tau))\). This follows
from the actual old-null quadratic and does not require
any tap reconstruction.

### First live row \(w\)

Since \(C(w)\ne0\), consistency \(U_w=V_w\) forces
\(V_w=0\). The second live row \(z\) is old and must
satisfy \(U_z=V_z\) because \(V_w=0\); hence \(z=i_0\)
(no masks make \(V_z\ne0\)). Now \(Z_w=0\) and
\(Z_{i_0}=-V_{i_0}\ne0\); therefore \(p_Z(w)=0\),
\(R_T(i_0)\ne0\), and \(t=\chi=0\).
The primitive of literal \(Q(\mathbf x)\) has model
\(JQ\). Let \(p_Q\) interpolate \(-JQ(i)/g_i\) at
the old labels, and \(B_Q=(JQ+Kp_Q)/Q\).
At \(w\) its primitive equals \(Q(w)\) because it
is the first row; since \(u_w=K(w)\), \(p_Z(w)=0\),
this gives \(B_Q(w)=1\). Direct monic reduction yields
\(B_Q(w)-1=(w-w_0)/4\), where \(w_0=4\) when \(a=2\)
and \(w_0=7\) when \(a=3\). With \(w=w_0\) the affine
terminal equation in (1) of the affine companion and
the scalar equation determine \(T,\tau\), with both
divisors separated. Equation (1) above excludes both
projected boxes.

### First live row \(i_0\)

No other old label can lead because there \(C(i)\ne0\)
and \(V_i\ne0\). At \(i_0\), \(Z_{i_0}=-V_{i_0}\ne0\),
so \(R_T(i_0)\ne0\) and \(Z=(g_{i_0}/R_T(i_0))up_Z\).
If the second row \(z\) were old, combining the
second commutator with the zero first two rows of the
primitive of literal \(Q(\mathbf x)\) would give
\[
 g_{i_0}JQ(z)-A_zg_zJQ(i_0)=0,\qquad
 A_z=1+(z-i_0-2)C(z).
\]
Its values at the two possible other old labels in
increasing order are \((-11/4,9/4)\) for \(a=2\)
and \((2,-25)\) for \(a=3\). Thus \(w\) is the second row.

Set \(A=1+(w-i_0-2)C(w)\), \(g=g_{i_0}\). The second
commutator row now gives \(At+g\chi=0\), since \(\gamma=0\).
The primitive of \(Q(\mathbf x)\) on that row gives
\(p_Q(w)t-JQ(i_0)\chi=B_Q(w)-1\), as in the complementary
exception. The two-by-two determinant and the \(t\)
numerator, by direct substitution, are
\[
 \begin{array}{c|c|c}
 a & D & D_t\\\hline
 2&-(w-2)(4w-15)/2&-(w-4)/4\\
 3&-(w-1)(29w-95)/4&-(w-7)/8 .
 \end{array}
\]
The collision \(w=i_0\) is excluded; the remaining
rank-drop root has \(D_t\ne0\), so is inconsistent.
Put \(L(w)=2(4w-15)\) or \(2(29w-95)\) in the
respective cases. The only possible fit is
\[
 t=(w-w_0)/((w-i_0)L(w)),\qquad \chi=-At/g .
\]

The old-null input with mean
\((X-i_0)V-(w-i_0)t E Q\) vanishes in its first two
live coordinates. Its model \(f\) satisfies
\[
 L(w)f=L(w)(X-i_0)K-(w-w_0)Q .
\]
Its paid primitive must agree with that input at the
third live label \(j\) (old), as well as at the first.
Reconstruction on old labels gives
\[
 (Jf(j)-(j-i_0)g_j)R_T(i_0)-Jf(i_0)R_T(j)=0 .
\]
After projecting \(T=E_1(w)/E_0(w)\), where
\(E_d=\mathcal M(X^d(J-I)(Q(X-w)))\), multiply this
row by \(L(w)E_0(w)^2\). This is a polynomial of
degree at most three in \(w\). For each of the two
old frames and each third-old label its exact cover
has three boxes. In all twelve boxes the projectors
for \(T,\tau\), the distinctness guards and the fit
divisors separate. The common reconstruction residual
(1) excludes them. Together the fourteen first-fresh
and first-old checks separate by more than \(2^{-14}\).

Run `python3 -B sdirk16-nonsparse-affine-zero-gamma.py`
beside the affine and complementary companions. This
is recorded as a written proof with exact directed
arithmetic, not a Lean theorem.

## Affine old pair with a zero old first-row coefficient

Keep the affine-old-pair hypotheses (real fixed head and causal
physical block, order ten, \(M\mathbf g\ne0\), \(g_2\ne0\), no
length-three mean kernel, \(b=2a-1\), both endpoint labels outside
the old labels). This supplement closes the **zero-mask** slice
where \(C\) vanishes at an old label, assuming \(g_b\ne0\) and
\(\gamma\ne0\). The two latter zero cases have separate proofs.

With the notation of the affine companion, \(C(i)=0\) at
\(i=1,a,b\) forces, respectively,
\[
 4a^2-7a+1=0,\quad
 a^5-14a^4+60a^3-90a^2+45a-6=0,\quad
 2a^3-14a^2+23a-9=0 .
\]
The discarded factors \(a-3,a-2\) of the first two numerators
would force \(\gamma=0\). The three covers have \(2,5,3\) real
boxes. The other two \(C(i)\)'s are nonzero in every covered
frame, as are all three \(g_i\) and \(\gamma\).
Write \(c_*\) for the old label with \(C(c_*)=0\).

### First live row \(w\)

The second row \(z\) is old. If \(z\ne c_*\), use the affine
companion's clock cubic and commutator gate: the first-row
equation fixes \(t=V_w/Q(w)=\gamma/C(w)\). After the cubic
cover, the terminal affine projection and scalar projection
determine \(T,\tau\). The 58 ordered boxes all fail the
same commutator reconstruction gate, with margin \(>2^{-8}\).
This is the affine companion's equation (3) divided by
\(C(w)\ne0\).

If \(z=c_*\), the only fresh tap from \(w\) to \(z\) is zero:
\(S_{zw}V_w=U_z-V_z=-C(z)V_z=0\), and \(V_w\ne0\) since
\(\gamma Q(w)\ne0\). Swap those two consecutive indices only
in the unprotected physical reverse block, and permute its
other data accordingly. The triangular block and all paid
word moments are unchanged, because the corresponding entry
before the swap is zero. This reduces to old first \(c_*\)
below and requires no permutation of protected physical rows.

### First live row \(c_*\)

This is the only possible old first row, by \(U_i=V_i\) and
\(U_i-V_i=-C(i)V_i\); no masks make \(V_i\ne0\) on the old
labels. Its commutator gives \(R_T(c_*)\ne0\) and scales the
pure mean line as
\[
 Z=(g_{c_*}/R_T(c_*))u p_Z.
\]
As before let \(p_f\) interpolate \(-Jf(i)/g_i\) on old labels
and let \(B_f=(Jf+Kp_f)/Q\), for either \(f=Q\) or
\(f=(X-c_*)K\). These correspond to the literal old-null input
\(Q(\mathbf x)\) and the old-null input of mean
\((X-c_*)V\), respectively, both through length three.
Both primitives are paid through length four, and have mean
\(EJf+u(p_f+\theta p_Z)\). If the input is zero at the
first old row, which holds for either input here, then
\(\theta=Jf(c_*)/R_T(c_*)\).

If the second live row \(z\) is old, define
\(A_z=1+(z-c_*-2)C(z)\). The second commutator gives
\(A_z g_zR_T(c_*)=g_{c_*}R_T(z)\). The chosen input is
zero at the first row, so its primitive at the second row
equals its own value. If \(c_*=1,a\), take \(f=Q\) and
\(\delta_z=0\); if \(c_*=b\), take \(f=(X-c_*)K\) and
\(\delta_z=z-c_*\). In either case the input's second value
is \(\delta_z V_z\), and eliminating the old model ratio
gives the cut
\[
 g_{c_*}(Jf(z)-\delta_z g_z)-A_z g_z Jf(c_*)=0 .
\]
All twenty directed evaluations separate by \(>2^{-17}\).
The \(Q\) equation alone need not separate in the \(c_*=b\)
case.

It remains that \(w\) is second. Put
\(t=V_w/Q(w),\ \chi=u_w p_Z(w)/(R_T(c_*)Q(w))\).
The second commutator is
\[
 A t+g_{c_*}\chi=B,\quad
 A=1+(w-c_*-2)C(w),\quad B=(w-c_*-2)\gamma,
\]
using \(U_w-V_w=\gamma Q(w)-C(w)V_w\).
A second row \(P t+v\chi=W\) is furnished by the same paid
primitive chosen above. Its coefficients are:
\[
 \begin{array}{c|c|c|c}
 &P&v&W\\\hline
 c_*=1,a&p_Q(w)&-JQ(c_*)&B_Q(w)-1\\
 c_*=b&p_f(w)+(w-c_*)&-Jf(c_*)&B_f(w),\quad f=(X-c_*)K .
 \end{array}
\]
In both cases its value at \(w\) equals its own input
value, since the only possible strict tap is from \(c_*\),
where the input vanishes. Substitution of
\(Jf+Kp_f=QB_f\) yields exactly the displayed rows and
does not require \(V_w\ne0\). Let
\[
 D=Av-g_{c_*}P,\quad N_t=Bv-g_{c_*}W,\quad N_\chi=AW-BP.
\]
The exact factor \(w-c_*\) of \(D\) follows from
\(C(c_*)=0\) and \(p_f(c_*)=-Jf(c_*)/g_{c_*}\).
It is a clock collision. The deflated determinant has one
remaining covering box per old frame; on all ten,
\(N_t\ne0\) by \(>2^{-9}\), so the true rank drop is impossible.
Thus \(t=N_t/D,\ \chi=N_\chi/D\) on the surviving frames.

Use the paid old-null input whose mean is
\((X-c_*)V-(w-c_*)t E Q\), vanishing in both early
coordinates by the definition of \(t\). Its model is
\(\widetilde f=(X-c_*)K-(w-c_*)tQ\). At the first old
row \(c_*\) and the third live row \(j\) (old), the primitive
agrees with the input. Thus
\[
 (J\widetilde f(j)-(j-c_*)g_j)R_T(c_*)
                  -J\widetilde f(c_*)R_T(j)=0 .
\]
Project \(T\) with the affine terminal equation in \(T\);
clearing \(D E_0(w)^2\) gives a polynomial in \(w\) of
degree at most four. The exact factor \(w-c_*\) comes
from \(D\) and the explicitly present \(w-c_*\) in the
second term of \(D\widetilde f\); remove it as the forbidden
collision, not as a numerical zero. After the directed cover,
the \(T,\tau\) projection and the fit divisors separate.
The 52 directed frames all fail the shared pure-profile
equation
\[
 D_w\chi R_T(c_*)-
 \sum_i\frac{R_T(i)}{Q_i(i)}
 [D_w(k_i^*(w)-tQ_i(w))/g_i+N_i]=0
\]
with margin \(>2^{-8}\). This equation was derived in the
complementary first-old exceptional proof and uses the
same quadratic old-null profile, with the present quadratic
\(K\).

Run `python3 -B sdirk16-nonsparse-affine-c-zero.py` beside
the affine old-pair, affine zero-third and complementary
providers. All algebraic degree bounds, finite case counts
and guard removals are in the appropriate paid chart;
the source is an exact directed replay, not a Lean result.

## Removing the affine projection's exceptional fibers

Keep the same fixed-head real causal physical chart, ordinary
order ten, \(M\mathbf g\ne0\), \(g_2\ne0\), no length-three
mean kernel, \(b=2a-1\), and both endpoints outside the old labels.
After the companion exclusions, there are only finitely many
ordered clock frames of this affine old family, without excluding
exceptional \(a\)'s by assumption. This says nothing about the
number of tableaux on a surviving frame, or about their existence.

The one-mask branch was excluded by the affine companion; two
masks are impossible by surjectivity of the old-null mean map.
Its no-mask \(g_b=0\), \(\gamma=0\), and \(C(i)=0\) guard failures
have each been excluded in separate paid arguments. Hence \(w\)
is first and any of \(z=1,a,b\) can be the second live label.

### Leading cubic coefficients

In the affine companion's clock gate \(H_z(a,w)\), the coefficient
of \(w^3\) simplifies to
\[
 [w^3]H_z=\frac{C(z)(3a-5)}{4(4a^3-24a^2+39a-17)} .
\]
For example, let \(p_2=[X^2]p_X\), \(c_1=C'\). The leading
coefficient of \(B_X\) is \(k_2(p_2+1/4)\) from
\(J(XK)+Kp_X=QB_X\). Hence the cubic coefficient is
\(-C(z)[c_1(p_2+1/4)/(c_1+1/3)-p_2]\).
The cardinal interpolation formula
\[
 p_2=-\sum_{i\in\{1,a,b\}}\frac{J(XK)(i)}{g_i Q'(i)}
\]
with the displayed affine \(K\) gives
\[
 p_2=\frac{3c_1}{4}
      +\frac{(3c_1+1)(3a-5)}{4(4a^3-24a^2+39a-17)}.
\]
These are exact rational equalities in \(a\); the arithmetic
replay does not assume their validity based on a sample.
In the unexcluded slice, \(C(z)\ne0\) and the denominator is
nonzero by the guard on \(g_b\). The only possible degree drop
is \(a=5/3\), but then \(b=7/3=4-a\) and the third old strict
tap is zero. That is the already excluded complementary chart
under the same assumptions. The clock polynomial is therefore
of degree three on every remaining frame.

### Vertical determinant

Write the terminal equations as
\[
 E_j(a,w)=A_j(a)-wB_j(a),\quad
 A_j=\mathcal M(X^j(J-I)(XQ)),\quad B_j=\mathcal M(X^j(J-I)Q),
 \qquad E_0T=E_1.
\]
An actual vertical fiber \(E_0=E_1=0\) forces
\(A_0B_1-A_1B_0=0\), a polynomial of degree at most four in \(a\).
The signed full-real cover has two old-frame boxes.
The divisor \(B_0\) separates on both, so \(w=A_0/B_0\).
The six resulting second-label clock cubics (three per box)
all fail at this \(w\) with margin greater than two. This
removes the vertical possibility, not just its generic fibers.

Thus \(T=E_1/E_0\) on all remaining frames; \(\tau\) is fixed by the
scalar equation with the nonzero single-site divisor established
in the affine companion. For each of the three second-label
choices there is a nonzero rational function of \(a\) that must
vanish (the cubic quotient norm from the affine companion);
it has only finitely many zeros. At each such \(a\), the cubic
has at most three \(w\) values, and \(T,\tau\) are then fixed.
There are only finitely many chronological arrangements of the
two remaining early sites. In particular this is clock
finiteness, not full exclusion of the affine old family.

Run `python3 -B sdirk16-nonsparse-affine-vertical.py` beside the
affine C-zero, affine zero-third, affine and complementary
providers. This is a written argument with exact directed
arithmetic, not a Lean proof or unrestricted stage result.
