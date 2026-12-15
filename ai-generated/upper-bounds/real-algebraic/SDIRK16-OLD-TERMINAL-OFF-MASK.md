# Old terminal, with the single mask off both endpoints

Keep the real fixed-head causal physical chart, ordinary order
ten, \(M\mathbf g\ne0\), \(g_2\ne0\) and no length-three
mean-kernel generator. Allow either old family \(b=4-a,t=0\)
or \(b=2a-1\). Assume that the terminal \(T\) is old and
that there is exactly one mask \(c\), at neither \(T\) nor
the penultimate live clock \(\tau\). This chart is impossible,
whether \(\tau\) is old or outside the old labels. No claim
is made for zero masks or a mask at either endpoint.

## Terminal and penultimate models

Use \(Q=\prod_{i\ \mathrm{old}}(X-i)\),
\(D_x=q_xB_6'(x)=\mathcal M(B_6/(X-x))\), and
\(u_x=\lambda/D_x\). At the mask \(c\), \(k_c\ne0\);
both normalized endpoint means vanish at \(c\).
Thus each endpoint's coefficient of the pure kernel is zero
by (1) of the complementary companion. Let \(d\) be the
old label other than \(T,c\). The terminal model then satisfies
\(R_T(d)=0\) since \(d\) is unmasked with zero terminal
mean. The old terminal \(T\) and \(d\) are affine functions
of \(a\), so this is a polynomial of degree at most six in
\(a\) for each ordered pair of roles \((T,c)\).
Its full real root cover is used before any assumptions on the
smaller endpoint fibers.

The penultimate model has form \(F_\tau=R_\tau+\eta V_T\).
If \(\tau\) is non-old, it vanishes at both \(T,d\), so
\[
 R_\tau(d)V_T(T)-R_\tau(T)V_T(d)=0.
\]
This gives a quadratic cover of \(\tau\) on each old
frame. If \(\tau\) is old, its only possibility is
\(\tau=d\). Then \(F_\tau(T)=0\) fixes the model
\(F_\tau=R_\tau-R_\tau(T)V_T/V_T(T)\). The divisor separates
on the whole replay. These deductions use only the grouped
last two columns and the five paid model rows.

## A common scalar normalization system

For an unmasked old endpoint \(x\) with normalized
mean \(\mathbf e_x/q_x\) and model \(F_x\), the vanishing
kernel coefficient gives
\[
 (1-\rho_x)F_x(x)+\rho_x/q_x=0,\qquad
 \rho_x=g_xD_x/\lambda.
\]
Using \(\lambda=D_c g_c\), this becomes the extra scalar row
\[
 (D_c g_c-D_x g_x)F_x(x)+g_x B_6'(x)=0. \tag{1}
\]
The equation holds without division by the endpoint model value.

If \(\tau\) is non-old, write \(B_6=Q(X-\tau)P\) with
\(P\) the unknown monic quadratic of the other two non-old
labels. If \(\tau\) is old, write \(B_6=QP\) with \(P\)
the monic cubic of the three non-old labels.
In either case write \(B_6=H P\), where \(H\) is the known
hull (the old labels, plus \(\tau\) only when non-old).
Then
\[
 D_i=\mathcal M((H/(X-i))P),\qquad B_6'(i)=(H/(X-i))(i)P(i)
\]
for old \(i\). Thus (1) is linear in the free coefficients
of \(P\), as is \(\mathcal M(HP)=0\). The non-old
penultimate branch uses scalar exactness and the terminal
normalization, a two-by-two system. The old penultimate
branch uses both normalizations as well as scalar exactness,
a three-by-three system. All their determinants separate.

The first live row cannot be an old unmasked label:
\(U_i=V_i\) there would require \(C(i)=0\), and all old
\(C(i)\)'s separate on these finite endpoint frames.
Nor can the mask itself be first, since \(V_i=Z_i=0\)
there would contradict the nonzero entry of the old-null
pure mean at a mask (all old \(g_i\) also separate).
Consequently the first row must be one of the non-old
roots \(y\) of \(P\), excluding the fixed penultimate
\(\tau\) when it is non-old. The paid first row requires
\[
 D_y (JK-K)(y)+D_cK(c)C(y)=0,\qquad
 D_y=\mathcal M(H(P/(X-y))).
\]
Test all possible first rows by this equation, without
reconstructing any strict tap.

## Exact covers

For complementary old labels the non-old-penultimate branch
has 36 endpoint boxes and 72 first-row cuts (all quadratic
discriminants positive), with margin \(>2^{-8}\).
For affine old labels it has 46 endpoint boxes; three
quadratic discriminants are negative, and the 86 first-row
cuts separate by \(>2^{-14}\).

For the old-penultimate branch the complementary and affine
families have 20 and 24 endpoint frames. Two and three,
respectively, do not supply three distinct real roots of
the monic cubic; derivative separation in every root box
certifies the root count upper bound. The other frames
give 54 and 63 first-row cuts, with margins \(>2^{-11}\)
and \(>2^{-14}\), respectively. This covers every terminal
and permitted mask placement inside the stated scope.

Run `python3 -B sdirk16-nonsparse-old-terminal-off-mask.py`
beside the affine-old-pair and complementary providers.
This is a written proof with exact directed arithmetic,
not a Lean proof or an unrestricted stage bound.
