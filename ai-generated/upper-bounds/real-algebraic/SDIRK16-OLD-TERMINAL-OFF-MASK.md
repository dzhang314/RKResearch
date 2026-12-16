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

## Old penultimate mask after two non-old first labels

Keep the fixed-head real ordinary order-ten causal physical
six-site chart, with nonzero quadratic-defect mean, no
pure length-three mean-kernel generator, and all prior
feed, isolation, adjoint and live-site hypotheses.
The first two live labels \(y,z\) are non-old. The
terminal \(T\) and penultimate \(\tau\) are old, and
the single mask is \(\tau\). This companion excludes
the chart in both old-clock families. It does not treat
another mask placement or zero masks; the preceding
terminal-mask and off-endpoint-mask proofs have distinct
scopes.

### Old clocks from a terminal evaluation

Let \(d\) be the third old label, other than \(T,\tau\).
The normalized terminal input has zero mean at mask
\(\tau\). Its coefficient of the pure mean-kernel
generator is therefore zero. If all old \(g_i\ne0\),
the shared corrected terminal vector itself vanishes,
since its only remaining correction is a quadratic
multiple of \(\mathbf g\) vanishing on the three old
labels. Thus
\[
 \mathbf e_T/q_T=E R_T-u\,E F_T,
\]
where \(F_T\) interpolates \(R_T(i)/g_i\) at the old
labels. At the unmasked \(d\), the normalized terminal
mean is zero; therefore \(R_T(d)=0\).

This is precisely the finite old-parameter polynomial
already used by the old-terminal off-mask companion,
with the roles of its two nonterminal old labels
interpreted here differently. Its exact cover contains
20 complementary and 24 affine frames. No other
conclusion of that off-mask proof is assumed here.

### Scalar completion and a quadratic second lift

Assume \(\gamma\ne0\). Put \(Q=\prod_{i\ {\rm old}}(X-i)\),
\(K\) for the old defect interpolant, and
\(U_T=(KF_T-R_T)/Q\).
The first calibration gives
\(u_y=-\mu K(y)/C(y)\), with \(C(y)\ne0\), and
\(V_y=\gamma Q(y)/C(y)\ne0\).
The vanishing corrected terminal value at \(y\) therefore
requires the quadratic
\[
 B_T(y)=0,\qquad B_T=C U_T/\gamma-F_T.
\]
The centered interpolation and quotient formula used
here has no extra paid primitive. Each old frame has
two exact real boxes for this first label.

Let \(w\) be the third non-old label, and write
\(U=\mathcal M(Q(X-y)(X-z))\) and
\(W=\mathcal M(XQ(X-y)(X-z))\).
Scalar precision gives \(Uw=W\) and \(U=D_w\ne0\).
For
\[
 \Omega(t)=\mathcal M(XQ(X-t))^2
         -\mathcal M(Q(X-t))\,\mathcal M(X^2Q(X-t)),
\]
one has \(UD_y=\Omega(z)\) and \(UD_z=\Omega(y)\).
Hence \(u_z\Omega(y)=u_y\Omega(z)\); this equality
does not use a moment sign or require fitting any taps.
The terminal corrected value at the second row is also
zero. It gives the quartic
\[
 u_y \Omega(z) F_T(z)-\Omega(y)R_T(z)=0.
\]
Its two exact forbidden roots are \(z=y\), by the
first calibration and \(B_T(y)=0\), and \(z=d\), by
\(R_T(d)=F_T(d)=0\). They are distinct; the exact
quotient is just quadratic. The replay uses its full
real cover and separates all retained early-label
distinctness guards. No root is discarded by an
approximate collision test.

### A genuinely paid second-row primitive

The scalar first-mask identity should not be used as a final
cut here; on the corrected cover it does not separate any
of the lifts. Use instead the literal old-null polynomial
\(Q\) (length three), and its actual primitive, still paid at
length four. Put \(R=JQ\), with its old interpolation \(F\)
and quotient \(U_R=(KF-R)/Q\). The corrected mean
\[
 \mathbf W_R=S(EQ)-ER+u\,EF
\]
is on the actual old-null pure mean line. At the first row,
\(S(EQ)_y=Q(y)\), so
\[
 \frac{W_{R,y}}{V_y}=\frac{C(y)(1+U_R(y))-\gamma F(y)}{\gamma}.
\]
Write \(\beta=C(y)(1+U_R(y))-\gamma F(y)=\gamma B_R(y)+C(y)\).
Since \(Z_y=-V_y\), the actual common line gives
\(\gamma W_{R,z}+\beta Z_z=0\).

Let \(S_{zy}\) be the only possible earlier strict grouped tap
at row \(z\). The paid \(S V\) identity and the first row give
\[
 S_{zy}V_y=\gamma Q(z)-C(z)V_z,\qquad Q(y)/V_y=C(y)/\gamma.
\]
Hence the exact second-row corrected mean is
\[
 W_{R,z}
 =Q(z)(1+C(y)+U_R(z))
  -V_z\bigl(F(z)+C(y)C(z)/\gamma\bigr).
\]
Use \(Z_z=-A_zV_z+(z-y-2)\gamma Q(z)\),
\(A_z=1+(z-y-2)C(z)\), and
\(V_z^h=\Omega(y)K(z)-u_y\Omega(z)=\Omega(y)V_z\). The cut is
\[
 Q(z)\Omega(y)\,[\gamma(1+C(y)+U_R(z))+\beta(z-y-2)\gamma]
 -V_z^h\,[\gamma F(z)+C(y)C(z)+\beta A_z]=0.
\]
It uses neither a fitted tap nor division by a completed
cardinal on any lifted box. The ordinary polynomial
\(\Omega(t)\) is assembled as \((q_2-tq_1)^2-
(q_1-tq_0)(q_3-tq_2)\) for \(q_i=\mathcal M(X^iQ)\),
with ordinary ascending coefficients. The corrected exact
covers give 72 complementary cuts of margin \(>2^{-10}\)
and 96 affine cuts of margin \(>2^{-14}\).

### Exceptional old defects

For the affine cases with \(\gamma=0\), the already
verified six-cut primitive-scale argument excludes two
non-old initial labels and any old terminal; it does not
require a mask. For the affine case \(g_b=0\), the
terminal's pure kernel coefficient is still zero
because \(\tau\) is masked. At the physical old row
\(b\), the old defect value is zero, so the terminal
model must satisfy \(R_T(b)=0\) directly. This conclusion
uses the mask, not an assumption on the unknown kernel
generator's other old values. The three roots of
\(4a^3-24a^2+39a-17\) and all three old terminal
choices give nine exact evaluation cuts, separated by
more than 16.

Run `sdirk16-nonsparse-old-penultimate-mask-two-fresh.py`
with assertions enabled. It shares the existing
off-mask proof provider and the same sealed model.
For the complementary family, this and the earlier
off-endpoint and terminal-mask exclusions exhaust
nonzero mask inventories in this chronology; the
zero-mask proof is a separate question. For the
affine family the ordinary nonzero-scale terminal mask
and zero-mask cases remain outside this proof.
No Lean certificate or global stage-bound improvement
is asserted.
