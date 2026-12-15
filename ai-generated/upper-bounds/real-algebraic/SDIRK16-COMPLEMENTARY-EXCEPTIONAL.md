# First-old exception for the complementary old pair

Keep the complementary-old-pair hypotheses and notation: the real
fixed-head causal physical chart, ordinary order ten, \(M\mathbf
g\ne0\), \(g_2\ne0\), no length-three mean kernel, \(b=4-a,t=0\),
and both endpoint clocks outside the old labels. This supplement
closes the remaining **zero-mask** placements not covered by the
revised generic proof. Together with the separately checked
one-mask result and the at-most-one mask argument, this excludes
the complementary-old-pair chart under exactly those assumptions.
No assertion is made for \(b=2a-1\), a paid kernel, an old endpoint
or the unrestricted stage bound.

## Reduction to a fixed old first clock

If the first live clock is \(w\), the generic proof covers every
second-old clock \(z\) with \(C(z)\ne0\). Otherwise \(C(z)=0\)
and the only possible fresh strict tap \(S_{zw}\) is zero:
\((U_z-V_z)=S_{zw}V_w=-C(z)V_z\), and \(V_w\ne0\). Swapping
these two consecutive unprotected fresh indices in the abstract
reverse block preserves its triangularity: the corresponding
strict coefficient of its fresh block is zero by the invertible
diagonal similarity with \(S\). Simultaneously permute its
diagonal clock matrix, means and weights. Every paid word moment
and every old-clock constraint used here is unchanged. We do not
permute any protected positions or infer a new physical tableau.

It therefore suffices to put the exceptional old clock first.
Rename it \(a\), interchanging the old complementary labels in
the formulas if necessary; both old strict rows read only clock
\(1\). First-row consistency and no masks force \(C(a)=0\),
so
\[
 F(a)=a^3-9a^2+18a-6=0 .
\]
This cubic is irreducible over the rationals by the rational
root test, and has three directed real covering boxes.

At the first row \(\mathbf Z_a=-V_a\ne0\) for the paid
commutator mean of the companion. Since
\(u_a p_Z(a)=-V_aR_T(a)/s\), this gives \(R_T(a)\ne0\)
and the scaling
\[
 Z_x=(s/R_T(a))\,u_x p_Z(x). \tag{1}
\]
Here \(p_Z\) denotes the companion's old-null pure quadratic.

If the second clock \(z\) is old (\(1\) or \(b\)), the second
commutator row gives
\[
 A_z g_z R_T(a)=s R_T(z),\qquad A_z=1+(z-a-2)C(z).
\]
The literal input \(Q(\mathbf x)\) vanishes at both early rows,
so its primitive is zero there as well. Its model \(JQ\) and
the old-coordinate formula then give
\(R_T(a)JQ(z)=R_T(z)JQ(a)\). Thus
\(sJQ(z)-A_zg_zJQ(a)=0\).
In \(\mathbb Q[a]/(F)\), the left sides for \(z=1,b\) respectively
are
\[
 -26+74a-28a^2,\qquad 1024-\frac{8720}{3}a+1072a^2 .
\]
For example these residues follow by substituting
\(r=a(4-a),\ s=r/2-1,\ JQ=X^4/4-5X^3/3+(r+4)X^2/2-rX\),
and reducing \(a^3=9a^2-18a+6\). Neither quadratic can vanish
at a root of the irreducible cubic. The second row must be \(w\).

## A two-row fit and its true rank drop

Put \(t=V_w/Q(w)\) and
\(\chi=u_w p_Z(w)/(R_T(a)Q(w))\). These are defined since
\(Q(w)\ne0\), \(R_T(a)\ne0\); no division by \(V_w\) is made.
For an old-null length-at-most-three input of model \(f\), its
primitive mean has the form \(EJf+u(p_f+\theta p_Z)\), where
\(p_f\in\mathcal P_2\) interpolates \(-Jf(i)/g_i\) on the old
labels. At the first old row, if the input vanishes there,
\(\theta=Jf(a)/R_T(a)\). The output at \(w\) of such an input
is its own value, since there is only a tap from the first
row, where that input vanishes.

Set \(A=1+(w-a-2)C(w)\) and \(B=(w-a-2)/(3s)\).
The second commutator row, (1), and
\(\mu(w)+C(w)K(w)=Q(w)/(3s)\) give \(At+s\chi=B\).
Use also the primitive of \(Q(\mathbf x)\), writing
\(JQ+Kp_Q=Q B_Q\). Its second row gives
\(p_Q(w)t+s p_Q(a)\chi=B_Q(w)-1\). The explicit division
formulas are
\[
 p_Q(X)=\frac{6r^2-2r+(8-20r)X+3(r+2)X^2}{6(r-2)},\qquad
 B_Q(X)=\frac{3r-3X-1}{3(r-2)} .
\]
They follow by monic reduction from the inverse of \(K\)
modulo \(Q\).

Put \(w_*=(3a-1)/2\) and \(d=-(3a^2-4a+2)/3\ne0\).
Reducing these two rows modulo \(F(a)\), the determinant
and the two Cramer numerators factor as follows:
\[
 \begin{aligned}
 D&=d(w-a)(w-w_*),\\
 D_t&=d(w-w_*)\,(a-5)/8,\\
 D_\chi&=d(w-w_*)\,(-49+33a-4a^2)/16 .
 \end{aligned}
\]
Here \(D=s(Ap_Q(a)-p_Q(w))\),
\(D_t=s(B p_Q(a)-B_Q(w)+1)\), and
\(D_\chi=A(B_Q(w)-1)-B p_Q(w)\).
These identities are simply coefficient equalities in
\((\mathbb Q[a]/(F))[w]\); they do not divide by the vanishing
factor at \(w=w_*\).
When \(w\ne w_*\) there is therefore the exact fit
\[
 t=\frac{a-5}{8(w-a)},\qquad
 \chi=\frac{-49+33a-4a^2}{16(w-a)}. \tag{2}
\]
The other possibility \(w=a\) is a forbidden clock collision.

## The two common tests

Use the actual profile \(p_Z\) from the old kernel direction.
The identities \(u_w=K(w)-tQ(w)\),
\(D_i=D_w+(i-w)N_i\), and \(k_i^*(w)=2-(w+i)/2\) give the
necessary reconstruction equation
\[
 G(t,\chi)=D_w\chi R_T(a)-
 \sum_{i\in\{1,a,b\}}\frac{R_T(i)}{Q_i(i)}
 \left[\frac{D_w}{g_i}(k_i^*(w)-tQ_i(w))+N_i\right]=0, \tag{3}
\]
where \(Q_i=Q/(X-i)\) and \(N_i=\mathcal M(Q_i(X-T)(X-\tau))\).
Indeed \(u_w p_Z(w)\) is the quadratic interpolation sum with
terms \(R_T(i)(u_w/g_i-D_i/D_w)Q_i(w)/Q_i(i)\); the
parenthesis is
\((w-i)[(k_i^*(w)-tQ_i(w))/g_i+N_i/D_w]\).
Thus the cancelling factor is \(Q(w)\), not a possibly zero
component of a profile.

Next the old-null input with mean
\((X-a)\mathbf V-(w-a)t E Q\) has length at most three and
vanishes in its first two live coordinates. Its model
\(f=(X-a)K-(w-a)tQ\) has paid primitive. At the first
\(a\), and the third live row \(j\in\{1,b\}\), the primitive
agrees with the input because all previous input coordinates
are zero. Eliminating its single pure correction therefore
gives
\[
 H_j(t)=(Jf(j)-(j-a)g_j)R_T(a)-Jf(a)R_T(j)=0 . \tag{4}
\]
No division by these model evaluations is needed.

### Regular and rank-drop replays

In the regular case (2) gives the fixed model
\(f=(X-a)K+(5-a)Q/8\), independent of \(w\). For each of the
three \(a\) boxes and each third old label, (4) is a quadratic
in \(T\) with two covering boxes. In all twelve boxes the
companion's projection of \(w,\tau\) (equation (3) there)
has separated divisors; the clocks are distinct,
\(w-w_*\ne0\), and (3) with (2) excludes the box by more
than \(2^{-6}\).

At the rank drop \(w=w_*\), use the terminal affine equation
\(\Delta_T(Q(X-w_*))=0\) in the opposite direction to recover
\(T\), then the scalar moment to recover \(\tau\). The replay
separates both divisors on all three \(a\) boxes. Keep
\(\chi=(B-At)/s\) with free \(t\), without making the regular
Cramer division. Then (3) and (4) are two affine equations
in \(t\). Their indeterminate-free coefficient determinant
is separated by more than one for all six choices of the
third old row. This closes the rank drop.

Run `python3 -B sdirk16-nonsparse-complementary-exceptional.py`
beside the first complementary companion. The exact replay
uses only the three fixed exceptional cubic roots and the
two paid finite systems above, not a parameter scan.
This is a written proof with exact directed replay, not a Lean
theorem.
