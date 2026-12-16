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

## Non-old terminal, old penultimate, mask off the endpoints

**Result.** In the same real ordinary order-ten fixed-head physical
chart with nonzero grouped defect mean and no pure mean kernel
through length three, let the terminal \(T\) be non-old and the
penultimate \(\tau\) old. A sole old mask \(c\ne\tau\) is
impossible in both old families, regardless of the first two
live clocks. Keep the shared feed, protected isolation, weighted
adjoint and distinct nonzero-share hypotheses.

| Terminal/penultimate | Mask inventory | Initial chronology | Coverage |
| --- | --- | --- | --- |
| \(T\) non-old, \(\tau\) old | Sole mask \(c\ne\tau\) | Any | This proof |
| \(T\) non-old, \(\tau\) old | No mask or sole mask at \(\tau\) | Old first, non-old second | [Old-first biquadratic proof](SDIRK16-OLD-TERMINAL-NEEDS-TWO-NEW-STARTS.md#non-old-terminal-after-an-old-first-and-a-non-old-second) |
| \(T\) old | Sole mask off both endpoints | As above | Original proof earlier in this file |
| Both endpoints non-old | Any allowed inventory | Any | [Earlier neither-endpoint-old theorem](SDIRK16-NONZERO-MEAN-NO-EARLY-KERNEL.md) |

### The terminal zeros fix finitely many old frames

At \(c\) both endpoint means vanish. The old-null equation at
a mask, where its pure-kernel entry is nonzero, forces the
pure-kernel coefficient of each normalized endpoint input to
be zero. Since \(T\) is non-old, its model \(R_T\) vanishes
at **both** unmasked old labels \(i,j\), by their old-null
equations. This argument does not divide by either old
defect; in particular it still applies at affine \(K(b)=0\).

Use the two quadratics in \(T\), \(R_T(i)\) and the exact
divided difference \((R_T(j)-R_T(i))/(j-i)\). Their padded
Bézout matrix is
\[
 \begin{pmatrix}c_{10}&c_{20}\\c_{20}&c_{21}\end{pmatrix},
\qquad c_{uv}=P_u Q_v-P_v Q_u ,
\]
where \(P,Q\) are those two quadratics in ascending coefficients.
A common finite \(T\) makes it singular by the defining
difference quotient, including when a degree drops.
If one label is \(1\), each entry has old degree at most
three. Otherwise, the old degree-four and degree-three
leading terms of \(P,Q\) are both multiples of the same
coefficient \([X^4]R_T\), so the wedge loses its degree-seven
term and each matrix entry has old degree at most six.
The old projection has degree at most six or twelve.
The replay covers all old roots and lifts both quadratic
conditions in \(T\). Every remaining affine box separates
\(D,S_2,E_b\) and the old collisions, so the subsequent use
of the nonzero old defects is valid. The mask argument
above did not assume that separation.

### Reconstruct the other two non-old clocks from the penultimate

Let \(r\) be the unmasked old label other than \(\tau\).
Write the actual normalized penultimate model as
\(P_\tau=R_\tau+\eta V_T\), and \(v=V_T(r)\).
Since \(P_\tau(r)=0\), its homogeneous model is
\[
 H_\tau=vP_\tau=vR_\tau-R_\tau(r)V_T .
\]
This relation does not divide by \(v\).
For the monic quadratic \(P\) of the other two non-old
clocks set \(B_6=Q(X-T)P\). The mask fixes
\(\lambda=K(c)D_c\), where \(D_x=\mathcal M(B_6/(X-x))\).
The kernel-free normalized penultimate mean at \(\tau\)
gives
\[
 (K(\tau)D_\tau-K(c)D_c)H_\tau(\tau)
       =vK(\tau)B_6'(\tau).
\]
Both this equation and \(\mathcal M(B_6)=0\) are linear in
the two free coefficients of \(P\); solve them for each
old/T frame and each possible \(\tau\). Every determinant
separates.

The fresh-terminal normalization alone would not give the
second equation here. Indeed write \(R_T=Q_c A\), with
\(Q_c=Q/(X-c)\); its old interpolant is \(A(c)Q_c/K(c)\).
Using \(\mathcal M(X^jR_T)=T^j\) for \(j\le2\), the terminal
normalization coefficients reduce to \(Q_c(T)\) times moments
with weight \(X^jQ_c(X)\) of
\[
 A(T)(X-c)-A(c)(X-T)-(T-c)A(X).
\]
This quadratic vanishes at \(c,T\), so its factor \(X-c\)
completes \(Q_c\) to \(Q\), giving just a multiple of the
scalar precision row. The penultimate
test above is genuinely independent on the exact boxes.

### The actual first row excludes every lift

A masked first old row is impossible by the old-null pure
commutator line. On all unmasked old choices in the
retained boxes \(C\) separates, so an old first row is
impossible as well. If \(P\) has two real roots, either
could be the first live clock \(y\). The paid first row
requires \(D_y(JK-K)(y)+\lambda C(y)=0\).
Evaluate this on both roots.

| Old family | Mask \(c\) | Old/T frames | Negative quadratic discriminants | Strict first-row cuts, margin \(>\) |
| --- | --- | ---: | ---: | --- |
| Affine | \(1,a,b\), respectively | \(4,6,6\) | \(2,0,1\) | \(12,24,22;\ 2^{-12},2^{-13},2^{-8}\) |
| Complementary | \(1,a,b\), respectively | \(8,6,6\) | \(4,0,0\) | \(24,24,24;\ 2^{-7},2^{-9},2^{-9}\) |

Thus there are 36 projected old/T frames, 72 penultimate
normalizations, and 130 strict first-row cuts. No candidate
is dropped by a clock proximity test. Run the existing
`sdirk16-nonsparse-old-terminal-off-mask.py` with
`--fresh-terminal`; its original old-terminal default is
unchanged. This is a written exact-arithmetic chart exclusion,
not a general width-sixteen or Lean result.

## Non-old terminal, sole mask at the old penultimate

**Result.** Keep the same real ordinary order-ten fixed-head causal
physical six-site chart, with \(M\mathbf g\ne0\), no pure mean kernel
through length three, and the shared feed, isolation, share and
weighted-adjoint hypotheses. If the terminal \(T\) is non-old and
the penultimate \(\tau\) is old, the sole mask cannot be \(\tau\).
This holds for both old families and every initial chronology,
without assuming that the second strict coefficient vanishes.

### Keep the terminal projection; use a different second-row test

The normalized terminal mean vanishes at the mask \(\tau\).
The old-null equation (1) of the complementary companion, with
\(\rho_\tau=1\) and \(k_\tau\ne0\), forces its pure-kernel
coefficient to be zero. Its two unmasked old means also vanish,
so \(R_T(i)=R_T(j)=0\) at the two old labels other than \(\tau\).
These are exactly the same \(6/12\)-degree old-parameter projection
and quadratic \(T\) lifts as above, using \(\tau\) as the mask index.
The argument does not assume nonzero \(K(i)\) or nonzero scale.
On every retained box the old and terminal labels are distinct,
the affine \(D,S_2,E_b\) and the needed old defect values
separate, and
\[
 JK+(C-1)K=\gamma Q,\qquad \gamma=[X^2]K\,([X]C+1/3)
\]
has separated \(\gamma\). Thus singular affine parameters and zero
scale cannot lie in a retained box. The first live clock \(y\)
cannot be the penultimate itself. An unmasked old first clock
would have \(V_y\ne0\) and \(C(y)=0\); both unmasked old
\(C\)-values separate. Hence \(y\) is non-old.

For a model \(R\), let \(F_R\) interpolate \(R(i)/K(i)\)
on the three old labels, and put
\[
 U_R=(KF_R-R)/Q,\qquad B_R=CU_R/\gamma-F_R .
\]
For an actual old-null input with mean \(\mathbf v\), its corrected
mean \(\mathbf W_R=\mathbf v-ER+u\,EF_R\) lies on the pure line
spanned by \(\mathbf Z=(XS-SX-S^2)\mathbf V\), where
\(\mathbf V=EK-u\). The terminal's zero pure-kernel coefficient
makes \(\mathbf W_{R_T}=0\): only a quadratic multiple of
\(\mathbf g\) remains after correction, and its three old
values vanish. At the first row \(C(y)V_y=\gamma Q(y)\ne0\).
Since the terminal mean is zero there, evaluation of its
correction gives \(0=W_{R_T,y}/V_y=B_{R_T}(y)\). Use the full
real cover of this quadratic; its leading coefficient separates
on every retained old/\(T\) box.

The third non-old label \(w\) is determined from \(y,T\) by
\[
 w=\frac{\mathcal M(XQ(X-T)(X-y))}{\mathcal M(Q(X-T)(X-y))}.
\]
Indeed scalar exactness gives \(\mathcal M(B_6)=0\), and the
denominator is \(D_w\), nonzero in the chart and separated
in the replay. The six labels are now enclosed, with all
pairwise differences separated. Write
\(D_x=\mathcal M(B_6/(X-x))\) and
\(\lambda=K(\tau)D_\tau\) by the mask condition. The actual
second live label \(z\) is one of the two unmasked old labels
or \(w\); \(T,\tau\) are last and \(y\) is first.

Use the actual length-four primitive \(S(X\mathbf V)\), whose
model is \(R_X=J(XK)\). At \(y\) its corrected value is
\((y+B_{R_X}(y))V_y\). Thus the corrected mean is
\(-p_X(y)\mathbf Z\), where \(p_X(y)=y+B_{R_X}(y)\) and
\(Z_y=-V_y\ne0\). At the actual second row, the only
possible earlier strict tap contributes
\(\delta=S_{zy}V_y=\gamma Q(z)-C(z)V_z\), by the paid
\(S\mathbf V\) row. The mean of the primitive there is
\(zV_z+y\delta\), and \(Z_z=(z-y-2)\delta-V_z\).
Multiplying the corrected comparison by \(D_z\) gives
\[
 zV^h+y\delta^h-D_zR_X(z)+\lambda F_{R_X}(z)
 +p_X(y)\bigl((z-y-2)\delta^h-V^h\bigr)=0,\qquad
 V^h=D_zK(z)-\lambda,\quad
 \delta^h=\gamma D_zQ(z)-C(z)V^h .
\]
This is a necessary relation for the physical second row.
It needs no division by a tap, second response, or model
value at \(z\).

| Old family | Mask \(\tau\) | Old/\(T\) boxes | First-clock boxes | Second-row cuts | Margin \(>\) |
| --- | --- | ---: | ---: | ---: | ---: |
| Affine | \(1,a,b\), respectively | \(4,6,6\) | \(6,12,12\) | \(18,36,36\) | \(2^{-2},2^{-19},2^{-4}\) |
| Complementary | \(1,a,b\), respectively | \(8,6,6\) | \(16,12,12\) | \(48,36,36\) | \(2^{-7},2^{-11},2^{-11}\) |

All 210 second-row cuts separate over the 70 first-clock boxes.
The replay uses directed real interval covers, without a clock
proximity filter or a premise on the tap. Run the existing
`sdirk16-nonsparse-old-terminal-off-mask.py` with
`--fresh-terminal-penultimate-mask`. Its old default and
its off-\(\tau\) mode are unchanged.

**Scope of the union.** With \(T\) non-old, the
[neither-endpoint-old theorem](SDIRK16-NONZERO-MEAN-NO-EARLY-KERNEL.md)
already excludes a non-old \(\tau\). For old \(\tau\), the
preceding and present arguments exclude a sole mask off or
at \(\tau\), respectively. The shared mean rank permits at
most one mask. Thus no positive mask inventory survives a
non-old terminal in this fixed-head chart. This conclusion
does not exclude the zero-mask chart with an old penultimate
or improve the unrestricted width bound.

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

## Complementary SDIRK10: no masks, terminal 1, and zero second strict coefficient

**Result.** Keep the real ordinary order-ten fixed-head causal physical
six-site chart, a nonzero grouped mean \(M\mathbf g\), no pure mean-kernel
generator through length three, and the feed, isolation, protected
adjoint and nondegeneracy hypotheses of the complementary old-terminal
companions. In the complementary family \(b=4-a,\ t=0\), there is
no zero-mask tableau with terminal live clock \(1\), two initial
non-old live labels \(y,z\), and zero strict coefficient from \(y\)
to \(z\). The result allows either type of penultimate label. It does
not address the linked nonzero second coefficient or any unrestricted
stage-count bound.

The proof first derives the same two-clock conditions and paid third-row
condition for either penultimate label. We then use whichever condition
is stronger in each chronology to recover the product \(yz\).

### Shared endpoint and scalar conditions

Use \(Q=(X-1)(X-a)(X-b)\), \(s=(ab-2)/2\ne0\),
\(K=-X^2/2+2X-1\), \(H_C=3sC=(5-X)s-2(X-1)\), and
\(\mu=J-I\), where \(J\) integrates from zero. The old defect
values are \(K(1)=1/2\), \(K(a)=K(b)=s\). For a quartic model
\(R\), the old interpolation \(F_R\) has values \(R(i)/K(i)\).
Set \(U_R=(KF_R-R)/Q\). The shared corrected mean of an input
with model \(R\) and grouped mean \(\mathbf v\) is
\[
 \mathbf W_R=\mathbf v-E R+\mathbf u\,E F_R,\qquad
 B_R=H_C U_R-F_R .
 \tag{1}
\]
Here \(E\) evaluates on the six live clocks and \(\mathbf u=M\mathbf g\).
The corrected mean lies on the one-dimensional old-null pure-mean line.
Since the second strict coefficient is zero, the first two coordinates
of the common commutator are \(-V_y,-V_z\), where
\(H_C(x)V_x=Q(x)\ne0\) at \(x=y,z\). If \(\mathbf v\) vanishes
at these rows, its corrected entry there is \(V_x B_R(x)\).
Thus \(B_R(y)=B_R(z)\) for any input supported after them.

In the complementary family \(B_R\) is quadratic, and its coefficients
are independent of \(a\) for a fixed \(R\). Specifically, for
\(r_j=[X^j]R\), \(r_\Sigma=R(1)\), put
\(u_0=-(r_1+r_2-r_3-9r_4-3r_\Sigma)/2\) and
\(u_1=-(r_2+5r_3+19r_4+r_\Sigma)/2\).
Expanding \(sF_R=\operatorname{rem}_Q R+R(1)(X-a)(X-b)\)
gives \(sU_R=u_0+u_1X\) and the three coefficients of \(B_R\):
\[
 5u_0-2(r_3+5r_4+r_\Sigma),\quad
 5u_1-u_0+2r_3+8r_4,\quad -u_1+2r_4 .
\]
For the terminal model \(R_1\), write these coefficients
\(B_0,B_1,B_2\). The replay separates \(B_2\), so
\[
 S\coloneqq y+z=-B_1/B_2,\qquad
 P\coloneqq yz,\qquad
 \mathcal L(R)\coloneqq [X]B_R+S[X^2]B_R .
 \tag{2}
\]
At the penultimate label \(\tau\), the five paid moment rows give
the model \(R_\tau+\eta V_1\) of the normalized mean
\(\mathbf e_\tau/q_\tau\). The same row equality gives
\(\mathcal L(R_\tau+\eta V_1)=0\); the replay separates
\(\omega=\mathcal L(V_1)\). Thus \(\bar R_\tau
=\omega R_\tau-\mathcal L(R_\tau)V_1\) has mean
\(\omega\mathbf e_\tau/q_\tau\). In particular, for
\[
 G_\tau\coloneqq B_{R_1}(y)\bar R_\tau-B_{\bar R_\tau}(y)R_1 ,
 \tag{3}
\]
the corrected mean vanishes at \(y\), hence everywhere by (1)
and \(V_y\ne0\). Its actual grouped mean equals
\(EG_\tau-\mathbf u\,EF_{G_\tau}\). At any old clock other
than \(1,\tau\) that mean is zero. Since the clock is unmasked,
\(G_\tau\) vanishes there. On either of the first two clocks,
\(B_R(x)=[X^0]B_R-P[X^2]B_R\) when \(\mathcal L(R)=0\).
Consequently the model in (3) is affine in \(P\).

Let \(\mathcal M\) be the sealed scalar moment functional,
and \(D_x=\mathcal M(B_6/(X-x))\) the cardinal numerator
of live clock \(x\) for the full six-clock hull \(B_6\).
The third non-old clock \(w\) is fixed by scalar precision:
\[
 U\coloneqq D_w=\mathcal M(Q(X-y)(X-z))\ne0,\qquad
 Uw=\mathcal M(XQ(X-y)(X-z)).
\]
With
\[
 \Omega(x)\coloneqq
 \mathcal M(XQ(X-x))^2-
 \mathcal M(Q(X-x))\mathcal M(X^2Q(X-x)),
 \tag{4}
\]
one has \(UD_y=\Omega(z)\) and \(UD_z=\Omega(y)\).
The replay checks the ascending coefficients of (4) symbolically
against the direct expression. For \(m_j=\mathcal M(X^jQ)\) they are
\(m_2^2-m_1m_3,\ m_0m_3-m_1m_2,\ m_1^2-m_0m_2\).

The weighted mean identities give \(u_x=\lambda/D_x\).
The zero strict coefficient gives
\(u_x=-3s\,\mu K(x)/H_C(x)\) at \(x=y,z\).
Eliminating \(\lambda\) yields
\(f(y)g(z)-f(z)g(y)=0\), where \(f=\mu K\) and \(g=H_C\Omega\).
After division by \(y-z\ne0\) this is \(E_0+P E_1+P^2 E_2=0\), with
\[
 \begin{aligned}
 E_0&=[1,0]+S[2,0]+S^2[3,0],\\
 E_1&=-[3,0]+[2,1]+S[3,1],\\
 E_2&=[3,2],\qquad [i,j]=[X^i]f[X^j]g-[X^j]f[X^i]g .
 \end{aligned}
 \tag{5}
\]
Each coefficient has degree at most six in \(a\).

### The shared paid third-row condition

Let \(S_{\rm live}\) denote the normalized causal grouped operator
with diagonal one. The input \((S_{\rm live}-I)^2\mathbf V\) has
length at most four, starting from \(\mathbf V\) of length at most
two. Both primitives are paid. Its mean vanishes in the first
three live rows: the first two entries of
\((S_{\rm live}-I)\mathbf V\) are zero by the zero second
strict coefficient, and \(S_{\rm live}-I\) is strictly lower triangular.

This input has model \(R_*=\mu^2K=-X^4/24+2X^3/3-3X^2+4X-1\).
The replay checks \(sU_{R_*}=(7-X)/12\) and \(B_{R_*}=3/4\)
from the common old interpolation. Its corrected mean and the
terminal corrected mean have corresponding first entries
\(V_y (3/4)\) and \(V_y B_{R_1}(y)\).
At the third clock \(x\), both actual input means are zero.
Put \(B_T=B_0-PB_2\) and
\[
 L(x)\coloneqq B_T R_*(x)-\tfrac34 R_1(x),\qquad
 F_*(x)\coloneqq B_T\,sF_{R_*}(x)-\tfrac34 sF_{R_1}(x).
\]
Comparing corrected means gives \(L(x)-(u_x/s)F_*(x)=0\).
If \(x\) is old, the nonmask condition and old interpolation reduce
this to \(L(x)=0\). If \(x=w\), use \(D_w=U\) and
\(\lambda=-3s\,\mu K(y)D_y/H_C(y)\) to obtain
\[
 H_C(y)U^2 L(w)+3\,\mu K(y)\Omega(z)F_*(w)=0 .
 \tag{6}
\]

### Old penultimate label

By symmetry of the complementary formulas in \(a,b\), take
\(\tau=a\), so the middle two live clocks are \(b,w\) in some
order. By (3), \(G_a(b)=0\). Write \(G_a=G_0+P G_1\).
The polynomials \(G_0(b),G_1(b)\) have degree at most six in \(a\)
and both vanish at \(a=1\): there \(\bar R_a=\omega R_1\) and
both coefficients of (3) vanish. Let \(g_0,g_1\) be their exact
quotients by \(a-1\). Then \(g_0+P g_1=0\). The five real
cover boxes of \(g_1\) all separate \(g_0\). Otherwise substitute
\(P=-g_0/g_1\) into (5); the degree-sixteen polynomial is
\(E_0g_1^2-E_1g_0g_1+E_2g_0^2\).

The factor \(H_C(b)=-a^3/2+3a^2/2+3a-7\) has three distinct
real roots by sign changes on \((-3,-2),(1,2),(3,4)\).
At any of these roots put \(P_b=b(S-b)\).
One has \(f(b)=-H_C(b)/3=0\) and \(g(b)=0\), so \(P_b\)
satisfies (5) by using the two clocks \(b,S-b\); the replay
separates \(2b-S\). Moreover, at this product (3) evaluated at
\(b\) is
\(H_C(b)(U_{R_1}(b)\bar R_a(b)-U_{\bar R_a}(b)R_1(b))=0\),
because \(F_R(b)=R(b)/s\) and those terms cancel.
The replay separates \(a-1\) and \(g_1\) at all three roots,
so \(P=P_b\) is the only product there; one initial label
would be old. This proves exact divisibility of the projection
by \(H_C(b)\), and forbids the full three fibres.

The degree-thirteen quotient has eleven cover boxes.
Two give negative discriminant \(S^2-4P\). In each of the
other nine, the candidate \(b\) as third clock fails \(L(b)=0\),
and the candidate \(w\) fails (6) for both orders of \(y,z\).
All 27 cuts separate by more than \(2^{-4}\) in these normalizations.

### Non-old penultimate label

Now \(\tau=w\), and the middle two live clocks are \(a,b\).
By the same symmetry, let \(a\) be third. The shared condition
\(L(a)=0\) gives \(P=g_0/g_1\), where
\(g_0=B_0R_*-\tfrac34 R_1\) and \(g_1=B_2R_*\), evaluated at \(a\).
The four real cover boxes of \(g_1\) are inconsistent by
\(g_0\ne0\). Substituting into (5) gives degree at most
\(6+2\cdot4=14\). The replay separates its leading coefficient
and covers fourteen real boxes.

Two boxes give negative discriminant. In the other twelve,
recover the unordered pair \(y,z\) and the scalar penultimate
clock \(w\), then use (3). Both \(G_w(a)\) and \(G_w(b)\)
would have to vanish; one separates by more than \(2^8\) on
every box. This final test is symmetric in the early pair, so
checks both orders at once. It does not divide by any difference
between an early and an old clock. No near-collision interval
is discarded.

### Replay

Run `sdirk16-nonsparse-zero-mask-one-zero-tap.py` beside
`sdirk16-nonsparse-masked-one-two-fresh.py`. The combined
source loads the sealed head once and uses the same scalar
and cubic-defect calibration in the two branches. These
are exact directed enclosures and a written chart exclusion,
not a Lean certificate. This combined version replaces the
earlier independently scoped zero-tap notes for integration.

## Complementary side old terminals with no mask and zero second strict coefficient

**Result.** Keep the real ordinary order-ten causal physical fixed-head
six-site chart, \(M\mathbf g\ne0\), no pure mean-kernel generator through
length three, and the feed, isolation, weighted-adjoint, distinctness and
nonzero-share hypotheses of the preceding companions. Use
\(b=4-a,\ t=0\), no masks, and two initially non-old clocks \(y,z\)
with zero strict coefficient from \(y\) to \(z\).
Neither \(a\) nor \(b\) can be terminal. There is no restriction
on the penultimate clock. Together with the terminal-\(1\) companion
and the prior ingress theorem requiring two new initial clocks,
this excludes every complementary **old-terminal, no-mask,
zero-second-strict-coefficient** chronology in this chart.
It does not cover the linked nonzero second coefficient, the affine
old family, a non-old terminal, or an unrestricted stage-count bound.

The formulas used below are symmetric in the two side old labels:
\(K(a)=K(b)=s\), and \(K,Q,H_C\) and (1) of the terminal-\(1\)
companion do not distinguish their names. We therefore write \(T=a\).
This relabels the scalar formulas only; it does not permute the
physical old rows.

### Cancel the shared product denominator first

Use \(B_R,F_R,U_R\) from the companion. Write
\((B_0,B_1,B_2)\) for the coefficients of \(B_{R_a}\).
The equality of the two early corrected-mean ratios for the terminal
input gives \(B_1+(y+z)B_2=0\), since \(y\ne z\).
The two real cover boxes of \(B_2\) separate \(B_1\).
Put
\[
 \delta\coloneqq B_2,\qquad \nu\coloneqq -B_1,\qquad
 S\coloneqq y+z=\nu/\delta,\qquad
 \widehat P\coloneqq\delta yz .
 \tag{1}
\]
The same ordered cubics \(f=\mu K,\ g=H_C\Omega\) as in the
terminal-\(1\) companion give the divided difference of the scalar
two-row equation. With its notation
\([i,j]=[X^i]f[X^j]g-[X^j]f[X^i]g\), this is, in homogeneous product
coordinates,
\[
 \begin{aligned}
 A_0+A_1\widehat P+A_2\widehat P^2&=0,\\
 A_0&=\delta^2[1,0]+\nu\delta[2,0]+\nu^2[3,0],\\
 A_1&=\delta([2,1]-[3,0])+\nu[3,1],\qquad A_2=[3,2].
 \end{aligned}
 \tag{2}
\]
These coefficients have degrees at most \(10,8,6\) in \(a\).
All formulas use the same direct \(\Omega\) and its checked coefficient
orientation.

For a model \(R\), write
\(\ell(R)=\delta[X]B_R+\nu[X^2]B_R\). The normalized
penultimate model is \(R_\tau+\eta V_a\) and must satisfy
\(\ell(R_\tau)+\eta\ell(V_a)=0\).
Hence with
\(\bar R_\tau=\ell(V_a)R_\tau-\ell(R_\tau)V_a\), its grouped
mean is \(\ell(V_a)\mathbf e_\tau/q_\tau\), including if
\(\ell(V_a)=0\). There is no division by this coefficient.
The quadratic coefficient of \(B_{\bar R_\tau}\) has an exact
factor \(\delta\):
\[
 [X^2]B_{\bar R_\tau}=\delta W,\qquad
 W\coloneqq [X]B_{V_a}[X^2]B_{R_\tau}
            -[X]B_{R_\tau}[X^2]B_{V_a}.
 \tag{3}
\]
Indeed the two terms containing \(\nu[X^2]B_{V_a}[X^2]B_{R_\tau}\)
cancel. The source checks this identity symbolically using the same
wedge function as the computation. The zero-corrected endpoint
combination from the companion is consequently
\[
 G_\tau=(B_0-\widehat P)\bar R_\tau
           -\bigl([X^0]B_{\bar R_\tau}-\widehat P W\bigr)R_a .
 \tag{4}
\]
It is affine in \(\widehat P\) and vanishes at every unmasked
old clock other than \(a,\tau\). This construction is homogeneous
in the penultimate model before the correction. Equations (2)–(4)
cancel the apparent factor \(\delta^2\) of a projection in the
unscaled product: the coefficient of \(P=yz\) in (4) carries
one \(\delta\), and clearing the denominators of \(S\) in the
scalar row contributes the other factors. Equivalently one works
throughout with \(\widehat P\), so no rounded polynomial degree
is discarded.

### Non-old penultimate

The two middle clocks must be \(1,b\), so the third one \(j\)
is either \(1\) or \(b\). The shared paid third-row calculation
gives
\[
 (B_0-\widehat P)R_*(j)-\tfrac34 R_a(j)=0,\qquad R_*=\mu^2K .
\]
It determines \(\widehat P\) unless \(R_*(j)=0\).
For \(j=1\), \(R_*(1)=5/8\); for \(j=b\), the four real
cover boxes of \(R_*(b)\) separate the other numerator.
Substituting into (2) gives projections of degrees ten and
eighteen. The directed cover has, respectively, ten and fourteen
boxes. One and three have negative discriminant. On all the
remaining nine and eleven boxes, scalar precision gives the
third non-old clock \(w=\tau\) from the two early clocks.
By (4), \(G_w(1)=G_w(b)=0\) would be necessary. At least
one separates by more than \(2^{11}\) for each unordered
early pair. No collision is inferred just from overlapping
intervals.

### Old penultimate

If \(\tau=1\), evaluate (4) at \(b\). Its constant and
linear coefficients as polynomials in \(\widehat P\)
are exactly divisible by \(a-1\): at \(a=1\),
\(R_\tau=R_a\), making (4) identically zero. After the
division the two polynomial coefficients \(g_0,g_1\) have
degrees at most eight and six, so (2) gives a degree-twenty-two
projection \(A_0g_1^2-A_1g_0g_1+A_2g_0^2\).
The three real simple roots of \(H_C(b)\) are again forbidden
fibres. At one of them put \(P_b=b(S-b)\).
Then \(f(b)=g(b)=0\), so \(P_b\) satisfies the scalar row
by the divided difference at the two distinct clocks
\(b,S-b\). Formula (4) at \(b\) and this product is
\(H_C(b)(U_{R_a}(b)\bar R_\tau(b)-U_{\bar R_\tau}(b)R_a(b))\);
the \(F_R(b)=R(b)/s\) terms cancel. It therefore vanishes.
The replay separates \(a-1,\delta,g_1\) and \(2b-S\) at
all three roots. Thus \(P_b\) is the only possible product
there, forcing an old initial clock. This proves the exact
cubic factor and excludes the full fibres before using the
degree-nineteen quotient.

If \(\tau=b\), evaluate (4) at \(1\). The combination (4)
vanishes identically when its penultimate model is \(R_a\).
Writing \(R_t=R^{[0]}+tR^{[1]}+t^2R^{[2]}\), we may replace
\(R_b\) by the divided difference
\((R_b-R_a)/(a-2)=-2(R^{[1]}+4R^{[2]})\); this is constant
in \(a\). Thus the evaluated coefficients have degrees at
most five and three, and the projection degree is sixteen.
This use of \(a-2\) is allowed because \(a,b\) are distinct.

In each case the equation is \(g_0+\widehat P g_1=0\).
The four real product-pole boxes in the first case and the
single one in the second are inconsistent by \(g_0\ne0\).
The retained projections have nine and ten boxes; the second
has one negative discriminant. Each branch has nine positive
frames. In each of them the actual third row is the remaining
old clock (\(b\) or \(1\)) or the non-old clock \(w\).
The companion's shared
\((S_{\rm live}-I)^2\mathbf V\) calculation excludes the old
clock by its unmasked evaluation, then excludes \(w\) in
both orientations. For each branch all nine old cuts and
eighteen non-old cuts separate by more than \(2^{-12}\).
The shared recovery guard and distinctness of the recovered new clocks are checked. Distinctness of the three old labels is a standing hypothesis.

### Replay

Run `sdirk16-nonsparse-zero-mask-side-zero-tap.py` beside
`sdirk16-nonsparse-zero-mask-one-zero-tap.py`, with the latter's
third-row check parameterized by terminal and remaining old clock.
The existing helper's defaults still give its terminal-\(1\) replay.
The side replay loads the same sealed head once, checks the
common \(\Omega\) and \(\mu^2K\) identities, and checks the
new cancellation (3). This is an exact directed replay of a
written chart exclusion, not a Lean certificate.

## Affine SDIRK10: an old terminal cannot have zero second strict coefficient

**Direct scope.** Keep the real ordinary order-ten causal physical
fixed-head six-site chart, \(M\mathbf g\ne0\), no pure
mean-kernel generator through length three, and the preceding
feed, protected isolation, weighted-adjoint, distinctness and
nonzero-share hypotheses. Use the affine old family \(b=2a-1\).
Suppose an old label \(T\in\{1,a,b\}\) is terminal and \(y,z\)
are the two non-old initial live labels. The replay excludes zero
strict coefficient from \(y\) to \(z\), with no restriction on
the penultimate label: in the regular case it needs only that
any old third live label is unmasked. The case \(K(b)=0\)
does not need that additional proviso.

The [published ingress](SDIRK16-OLD-TERMINAL-NEEDS-TWO-NEW-STARTS.md)
supplies the two non-old starts when the terminal is old. The
[at-most-one-mask argument](SDIRK16-COMPLEMENTARY-OLD-PAIR.md)
and [off-endpoint mask exclusion](SDIRK16-OLD-TERMINAL-OFF-MASK.md)
ensure that the third live row is unmasked in any remaining
one-mask case, because it is neither endpoint. Thus under these
same published assumptions the result also excludes zero second
coefficient with a mask at \(T\) or at the penultimate label.
It does not address nonzero second coefficients or an unrestricted
stage-count bound.

### Guards and common scalar recovery

Use the affine-old-pair formulas for \(K,C,\gamma\), the old hull
\(Q=(X-1)(X-a)(X-b)\), the primitive \(J\), and \(\mu=J-I\).
In particular
\[
 JK+(C-1)K=\gamma Q,\qquad
 D=a^3-7a^2+10a-2,\quad S_2=a^2-4a+2,\quad
 H=4a^3-24a^2+39a-17,
\]
and the symbolic replay checks
\[
 \gamma=\frac{(a-3)(a-2)^2(a-1)^3}{3S_2D^2},\qquad
 K(b)=-\frac{S_2 H}{2D}.
\]
The old-family guard is \(D\ne0\); also \(a\ne1\) and
\(S_2\ne0\) since the old labels are distinct and \(g_2\ne0\).
The latter is forced in the no-short-kernel case.
The case \(\gamma=0\) is not sent through this replay:
the published affine zero-primitive-scale corollary in
`SDIRK16-MASKED-ONE-TWO-NEW-STARTS.md` already excludes it
with two non-old starts and any old terminal, without a mask or
penultimate restriction. At \(a=5/3\), the correction to
\(K_0=-X^2/2+2X-1\) vanishes, \(b=4-a\), and the third
old-row strict coefficient \(t\) satisfies
\(K(b)=K_0(b)+(a-1)t\); hence \(t=0\).
That intersection is the complementary case, covered by the
existing complementary zero-tap and mask packets.
The nonzero-scale affine replay below separates the required
guards whenever it lifts a clock.

Let \(w\) be the third non-old clock and \(D_x\) the six-clock
cardinal numerator. As in the complementary proof, the real
scalar moment relations give
\[
 U=D_w=\mathcal M(Q(X-y)(X-z))\ne0,\qquad
 Uw=\mathcal M(XQ(X-y)(X-z)),\qquad
 UD_y=\Omega(z),\quad UD_z=\Omega(y),
\]
where \(\Omega(x)=\mathcal M(XQ(X-x))^2-
\mathcal M(Q(X-x))\mathcal M(X^2Q(X-x))\).
The three nonzero old defect values are not needed for this
scalar recovery. On the first two rows the zero strict coefficient
gives
\[
 C(x)V_x=\gamma Q(x),\qquad u_x=-\mu K(x)/C(x),\qquad x=y,z.
 \tag{1}
\]
In particular \(C(x)\ne0\) because \(Q(x)\ne0\) and
\(\gamma\ne0\). The paid mean identities give \(u_x=\lambda/D_x\)
with \(\lambda\ne0\) and \(D_x\ne0\) by the actual nonzero pooled
masses and distinct live labels. Hence \(u_x\ne0\) and
\(\mu K(x)\ne0\) at both early rows. Writing \(f=\mu K\),
\(g=C\Omega\), we obtain
\(f(y)g(z)-f(z)g(y)=0\). Its divided difference is the same
quadratic in \(P=yz\) as in the complementary note.

### Regular case \(H\ne0\): one terminal equation, then the third row

Here all old defect values are nonzero. For a model \(R\), use
\(F_R(i)=R(i)/K(i)\) at the old labels, \(U_R=(KF_R-R)/Q\), and
\[
 B_R=C U_R/\gamma-F_R .
 \tag{2}
\]
On the first two non-old rows the same corrected-mean formula
applies as in the complementary companion. In particular
\(B_R(y)=B_R(z)\) for any input whose first two grouped means
vanish.

Let \(R_*=\mu^2K\), the model of the paid old-null input
\((S_{\rm live}-I)^2\mathbf V\). Its length is at most four.
Its first three grouped means vanish: the first two entries
of \((S_{\rm live}-I)\mathbf V\) are zero, and \(S_{\rm live}-I\)
is strictly lower triangular. The symbolic old interpolation
gives
\[
 [X]B_{R_*}=\frac{(a+1)(3a-5)}{2H},\qquad
 [X^2]B_{R_*}=-\frac{3a-5}{4H}.
\]
For \(a\ne5/3\), the equality at \(y,z\) forces
\(S=y+z=2(a+1)\). Apply the same equality to the normalized
terminal input with model \(R_T\). The single necessary row is
\[
 [X]B_{R_T}+2(a+1)[X^2]B_{R_T}=0 .
 \tag{3}
\]
After multiplying by \((a-3)(a-2)^2(a-1)^3/D\), the coefficients
of this linear functional on \(1,X,\ldots,X^4\) are the five
polynomials
\[
 \begin{gathered}
 (a-3)^2(a^2-6a+7),\quad
 (a-3)(a-2)(a^2-5a+5),\quad
 2(a-3)(a-2)^2(a-1),\\
 6(a-2)^2(a-1)^2,\qquad 24(a-1)^4.
 \end{gathered}
 \tag{4}
\]
The symbolic replay verifies (2)–(4) directly over
\(\mathbb Q(a)[X]\). Since \(R_T\) is quadratic in \(T\),
the three terminal equations have degrees \(4,6,6\)
for \(T=1,a,b\). There are \(2,4,4\) real cover boxes.
After lifting the scalar product polynomial at each, there are
\(4,6,8\) product cover boxes, with one negative discriminant in
each terminal case.

For a retained pair set
\[
 L(x)=B_{R_T}(y)R_*(x)-B_{R_*}(y)R_T(x),\qquad
 N(x)=B_{R_T}(y)F_{R_*}(x)-B_{R_*}(y)F_{R_T}(x).
\]
Both early polynomial values can be computed as the corresponding
constant coefficient minus \(P\) times the quadratic coefficient.
At the third live row \(x\), both input means vanish; the corrected
line comparison gives \(L(x)-u_x N(x)=0\).
If \(x\) is old and unmasked, this reduces to \(L(x)=0\)
by (2). If \(x=w\), use (1) to get the cleared equation
\[
 C(y)U^2L(w)+\mu K(y)\Omega(z)N(w)=0.
 \tag{5}
\]
The replay checks the two nonterminal old possibilities and both
orders for \(w\) on every retained pair. All \(12,20,28\) cuts
separate by more than \(2^{-9}\). These tests deliberately do not
require finding the penultimate label.

### Exceptional case \(H=0\): remove the vanished-mean factor

There are three real fibres of \(H\). Their other guards separate,
including \(\gamma\ne0\), and \(K(b)=0\) precisely. The old-null
pure mean line is now \(\mathbb R\,\mathbf u Q_2\), where
\(Q_2=(X-1)(X-a)\). Indeed the old pure space has rank three
on the old rows, so the mean-kernel generator has a nonzero
entry at \(b\); otherwise all old pure vectors would vanish
there. Old-nullness forces its coefficient to be zero, and
the two nonzero old defect coordinates force the remaining
quadratic numerator to vanish at \(1,a\).

The common commutator is \(-V_x\) at \(x=y,z\) and is
a fixed nonzero multiple of \(u_x Q_2(x)\).
Since \(\mu K(b)=0\), put \(f_2=\mu K/(X-b)\), a quadratic.
Using (1) in the commutator comparison gives
\(f_2(y)=f_2(z)\). Its leading coefficient \(K_2/3\)
is nonzero, so the sum \(S\) is minus its linear coefficient
divided by its quadratic coefficient. Neither \(f_2(y)\)
nor \(f_2(z)\) can vanish: both \(\mu K(x)\ne0\) by the
actual normalization in (1), and neither early clock is \(b\).
The two initial scalar equations therefore give the **linear**
product condition
\[
 g_0+b(g_1+Sg_2+S^2g_3)-\bigl(g_2+(b+S)g_3\bigr)P=0,
 \qquad g_j=[X^j](C\Omega).
 \tag{6}
\]
This is the divided difference of \((y-b)g(z)-(z-b)g(y)\).
Equivalently the original quadratic has the forbidden factor
\(f_2(y)=f_2(z)=[X^0]f_2-P[X^2]f_2\); its root is not
an admissible lift. The linear coefficient in (6) separates
on all three fibres. One discriminant is negative, and the
other two determine the unordered early pairs.

For each remaining pair and each old \(T\), take the actual
old-null linear combination of the paid \(R_*\) input and the
normalized terminal input with model
\[
 \bar R=R_T(b)R_*-R_*(b)R_T .
\]
The same five model rows give \(R_T\) for the actual terminal
unit mean; no value at \(b\) is set to zero or divided by, and
no endpoint mask formula is used. The combined input has zero
first and second mean entries, and \(\bar R(b)=0\) by construction.
Let \(F\) be affine with \(F(i)=\bar R(i)/K(i)\) at \(1,a\).
Subtracting the literal model and adding \(F\mathbf g\) gives
a pure old-null vector: these operations cancel the old values
at \(1,a\), and at \(b\) both \(\bar R(b)\) and \(K(b)\) vanish.
Its mean lies on \(\mathbf u Q_2\). Comparing its common
coefficient at \(y,z\), with (1), requires
\[
 \begin{aligned}
 n_y d_z-n_z d_y&=0,\\
 n_x&=\mu K(x)F(x)+C(x)\bar R(x),\qquad
 d_x=\mu K(x)Q_2(x).
 \end{aligned}
 \tag{7}
\]
The replay separates all six cuts by more than \(16\).
This is a separate two-row constraint, not a re-use of the
removed scalar factor or a masked terminal normalization.

### Replay and scope

Run `sdirk16-nonsparse-affine-zero-tap-old-terminal.py` beside
the canonical complementary zero-tap provider. It loads the
same sealed head once and verifies the coefficient identities,
all old labels \(T\), the three exceptional fibres, and the
flagged nonzero divisors in directed arithmetic. This is a
written scoped chart exclusion, not a Lean certificate.
The published \(\gamma=0\) and complementary intersection
arguments are used only to combine the scopes; this replay
does not repeat them.

## Affine zero second tap with a non-old terminal

**Result.** Keep the real ordinary order-ten width-sixteen fixed-head
physical chart with nonzero grouped defect mean, no length-three
pure mean kernel, and the same feed, protected isolation,
weighted adjoint and distinct nonzero-share hypotheses. Take
\(b=2a-1\), two non-old initial live labels \(y,z\), and a
genuinely non-old terminal \(T\). The other three live labels
are therefore old. In the regular affine family with nonzero
old defects and \(3a-5\ne0\), if the actual third live label
is unmasked, then the second strict tap is nonzero. This
includes zero masks or a sole penultimate mask.
The affine zero-primitive-scale case is also excluded below.
The complementary intersection and vanishing old defect
\(K(b)=0\) are not covered by the regular projection.

### The first two zero-tap reads are symmetric

Suppose \(S_{zy}=0\). At both first sites, \(S\) acts as the
identity on any input, and the pure commutator has
\(Z_x=-V_x\), \(x=y,z\). For \(\gamma\ne0\) the primitive of
\(\mathbf V\) gives \(C(x)V_x=\gamma Q(x)\), hence \(C(x),V_x\ne0\).

Write \(B_R=C U_R/\gamma-F_R\) for the corrected-line
polynomial, where \(F_R\) is the old interpolant and
\(U_R=(KF_R-R)/Q\). At these two sites the normalized terminal
input has mean zero; comparison of its corrected line with
\(\mathbf Z\) gives \(B_{R_T}(y)=B_{R_T}(z)\).
For the actual grade-four primitive of \(X\mathbf V\), the
two means are \(yV_y,zV_z\), so the analogous equality is
\(p_X(y)=p_X(z)\), with \(p_X=X+B_{J(XK)}\).
In its \(4E_b\) scale \(p_X\) has quadratic and linear
coefficients \(3a-5\) and \(-2(a+1)(3a-5)\). Thus
\[
 s:=y+z=2(a+1),\qquad p:=yz .
\]
The replay checks the exact \(p_X\) model identity. The
terminal equality, after dividing by \(z-y\), is a quadratic
\(\Theta(T)\) in \(T\). More precisely with
\(\widetilde B_R=(2HE_b/D)B_R\), use
\(\Theta_R=(\widetilde B_{R,1}+s\widetilde B_{R,2})/(2E_b)\).
This is an exact polynomial of old degree at most four
for independent model coefficients, checked symbolically.
Here \(H=(a-3)(a-2)^2(a-1)^3\), and the \(T\)-dependence is
only the quadratic dependence of \(R_T\).

### A direct second quadratic in the terminal

Use \(m_i=\mathcal M(X^i Q)\), and abbreviate
\[
 U=m_2-sm_1+pm_0,\qquad V=m_3-sm_2+pm_1 .
\]
The paid scalar equation gives \(UT=V\), with \(U\ne0\)
because its hull isolates the \(T\) site. Put
\[
 b_T=m_2-Tm_1,\qquad c_T=m_3-Tm_2,\qquad
 \ell=Tm_0-m_1,\qquad g=c_T-sb_T .
\]
In particular \(\ell p=g\), without dividing by \(\ell\).
Modulo the pair hull \(X^2-sX+p\), the cardinal quadratic
\(\Omega\) reduces to \(U(b_T+\ell X)\), by its three
explicit moment coefficients.

The zero-tap primitive calibrations give
\(u_x=-f_n(x)/(2D C(x))\) at \(x=y,z\), with \(f_n=(J-I)K_n\).
Using \(u_y\Omega(z)=u_z\Omega(y)\) and the preceding remainder,
the reduced polynomials \(C_n(b_T+\ell X)\) and \(f_n\)
must have zero wedge at the two pair roots.
Write \(C_n=C_0+C_1X\), \(f_n=\sum f_iX^i\).
The affine remainder of \(C_n(b_T+\ell X)\) has entries
\(A_0=C_0b_T-C_1 g\), \(A_1=C_1b_T+(C_0+sC_1)\ell\).
Multiply the wedge by \(\ell\), again using \(\ell p=g\).
Its resulting terminal quadratic is
\[
 \begin{aligned}
 E(T)={}& f_1\ell A_0-f_0\ell A_1\\
       &+f_2(C_0\ell c_T+gC_1b_T)
        +f_3\big(sC_0\ell c_T+g(C_1c_T-C_0b_T)\big).
 \end{aligned}
\]
The expansion is checked exactly. It is a necessary equation
even when \(\ell=0\). There is no inversion of a reciprocal
cardinal factor or restoration of a divided fibre.

Each \(m_i\) has old cap two, \(C_i\) cap five, \(f_i\) cap
three, and \(s\) cap one. The displayed form gives old cap
thirteen for \(E(T)\). The padded quadratic resultant of
\(\Theta(T),E(T)\) therefore has degree at most \(34\) in
\(a\). Its leading coefficient separates. This is a direct
terminal projection: no larger norm followed by graph-factor
cancellation is needed.

### The actual third read rules out all positive lifts

For a projected old parameter, lift the two necessary
quadratics in \(p\): the original cardinal wedge and
\(U^2\Theta(V/U)\) in homogeneous form. In the first, set
\(A=C_n\Omega\) and \(c_{ij}=A_i(f_n)_j-(f_n)_iA_j\).
The symmetric wedge after the exact division by \(z-y\) is
\[
 c_{01}+s c_{02}+(s^2-p)c_{03}
             +p c_{12}+s p c_{13}+p^2 c_{23}.
\]
Both choices of first clock are kept when \(s^2-4p>0\).

Because the second tap is zero, the actual mean of
\((S-I)^2\mathbf V\) vanishes up to the third live row:
the strictly triangular \(S-I\) acts on a vector whose first
two coordinates are zero. Scale its model to
\(F=(J-I)^2K_n\). At an actual unmasked old third label \(i\),
comparison of its corrected line with the terminal correction
requires
\[
 \widetilde B_{R_T}(y)F(i)-\widetilde B_F(y)R_T(i)=0 .
\]
Indeed both actual means at \(i\) are zero, so their
corrected values there are their old interpolants times
\(-V_i\); at the first site the corresponding ratios use
\(B\). Both old divisors \(V_i,K(i)\) are nonzero.
The replay represents \(R_T\) by \(U^2R_{V/U}\), a homogeneous
quadratic, and checks all three possible third labels
without dividing by a projected \(U\).

The exact degree-34 old cover has 24 boxes and 24 product
lifts; five discriminants are negative. All 114 comparisons
for the two orders of each positive lift and all three old
third labels separate by more than \(2^{-8}\). No collision
is filtered by proximity. The old guards separate on the
whole cover.

### The zero-scale affine clocks

At affine \(\gamma=0\) with nonzero old defects, the two
possibilities are \(a=2\) and \(a=3\). The root of \(C\) is
old in both. At two non-old starts with zero connecting tap
we therefore have \(V_y=V_z=Z_y=Z_z=0\).
Apply the actual length-four primitive of the literal
old-null input \(E Q\). Its first two reads are \(Q(y),Q(z)\);
its corrected line must vanish there. Thus
\(U_{JQ}(y)=U_{JQ}(z)=-1\). The exact quotients
\(U_{JQ}=-X/4\) and \(U_{JQ}=-(X-3)/4\) in the two cases
have nonzero slope, contradicting distinctness. This
short argument does not use either endpoint.

Run the existing `sdirk16-nonsparse-affine-zero-tap-old-terminal.py`
with `--fresh-terminal`. Its old-terminal default is
unchanged. The complementary \(p_X\) is constant, so the
argument fixing \(s\) does not apply there. These are scoped
chart exclusions, not an unrestricted stage bound.

## Complete the fresh-terminal zero-tap chart

Keep the same real ordinary order-ten, fixed-head, nonzero-mean
chart without a length-three pure mean kernel. The first two
live clocks \(y,z\) and the terminal \(T\) are non-old, so the
penultimate \(\tau\) and both possible third clocks are old.
We exclude a zero connecting tap in the complementary family
and in the affine missing-third-defect case. The established
feed, isolation, adjoint, distinctness and nonzero-share
hypotheses remain in force.

### A paired endpoint equation in the complementary family

Put \(r=a(4-a)\), \(s_0=r/2-1\), and
\(K=-X^2/2+2X-1\). The old nonzero second defect gives
\(s_0\ne0\). In this family \(C_n=3s_0 C=2(1-X)+s_0(5-X)\),
and \(3s_0(J-I)K+C_nK=Q\).
Write \(s=y+z,\ p=yz\). Let \(m_j=\mathcal M(X^jQ)\) as before and
put \(b_T=m_2-Tm_1,\ c_T=m_3-Tm_2,\ \ell=Tm_0-m_1\).
Scalar precision gives \(\ell p=c_T-sb_T\).

The two zero-tap rows have the calibration
\(C(x)V_x=\gamma Q(x)\) for \(x=y,z\), and their commutator
values are \(-V_x\). As in the affine argument, the normalized
terminal line gives \(B_{R_T}(y)=B_{R_T}(z)\), or
\(B_1(T)+sB_2(T)=0\), where \(B_i(T)=[X^i]B_{R_T}\).
In the complementary family these two quadratics in \(T\)
are **independent of \(r\)**. To verify this normalization,
\(K(1+Q_1)\equiv s_0\bmod Q\) with \(Q_1=Q/(X-1)\);
hence \(s_0F_R\) is the remainder of \(R(1+Q_1)\) modulo
\(Q\). The exact computation of \(s_0 B_R\) then gives the
two \(r\)-independent coefficients after the common \(s_0\)
factor. It also gives \(p_X=1/4\); that primitive alone
cannot fix \(s\) as it did for the regular affine family.

Use the reduced endpoint expression from the
[fresh-terminal biquadratic proof](SDIRK16-OLD-TERMINAL-NEEDS-TWO-NEW-STARTS.md#two-endpoint-equations-with-only-biquadratic-degree).
The true endpoint mean plane has a nonzero zero-corrected-line
combination, yielding the same \(Q_\tau A\) with \(A(\tau)=1\).
The two old labels other than \(\tau\) must be unmasked for
this step. At each \(Y=y,z\) substitute the zero-tap
calibration, clearing \(C(Y)\), and use the other non-old
nonterminal label in the scalar cardinal formula. With
\(F^\tau=L_0+\tau B\), \(L_0=b_T X-c_T\), \(B=b_T+\ell X\),
the resulting equation at **both** roots is \(E(Y,T)=0\), where
\[
 E(Y,T)=(C_n(Y)K[Y,\tau]-Q_\tau(Y))\Delta_T(QF^\tau)
 +K(\tau)C_n(Y)\Delta_T(Q_\tau[F^\tau+(Y-X)B]).
\]
It is quadratic in \(Y\). If \(e_j=[Y^j]E\), distinctness
therefore gives \(e_1+s e_2=e_0-p e_2=0\). Combining with
the two scalar relations gives necessary terminal polynomials
\[
 \Xi(T)=\ell e_0-b_T e_1-c_T e_2,\qquad
 \Pi(T)=B_2 e_1-B_1 e_2.
\]
Their pads in \(T\) are three and four. This elimination
does not invert \(e_2,B_2\) or \(\ell\).

### Exact degree caps for both old penultimate types

For \(\tau=1\), set \(Q_\tau=X^2-4X+r\). The first
multiplier in \(E\) is \(1+s_0(Y^2-8Y+11)/2\), and the
second is \(1-Y+s_0(5-Y)/2\). The part independent of the
explicit \(s_0\) factors is
\(\Delta_T(Q_\tau(X-Y)(L_0+YB))\).
It contributes zero to \(\Xi\) by the exact identity
\(\ell X L_0-b_T(XB-L_0)+c_TB=0\).
Use \(\Xi/s_0\), which has old cap three in \(r\);
\(\Pi\) has the same cap. Their padded outer degree is
\(4\cdot3+3\cdot3=21\).

For a side penultimate, name its actual label \(\tau=a\);
interchanging the two root labels leaves \(K,C,Q\), the
old interpolants and these equations fixed. No physical
old stages are swapped. Here
\[
 C_n(Y)K[Y,\tau]-Q_\tau(Y)=s_0(5-Y)K[Y,\tau],
 \qquad K(\tau)=s_0 .
\]
Use the exactly divided \(E/s_0\). Let
\(A_Y=(5-Y)K(Y)+2(1-Y)\). The expression inside its
paid \(\Delta_T\) can be written
\[
 Q_\tau\{A_Y F^\tau+
       (X-Y)[(5-Y)K[Y,\tau](L_0+YB)-A_Y B]\}.
\]
This follows from \(K(\tau)+K[Y,\tau](X-\tau)=K(Y)+(X-Y)K[Y,\tau]\);
it proves old cap four in \(a\) for the endpoint coefficients.
Then \(\Xi,\Pi\) have old caps six and four, respectively,
and the outer degree is \(4\cdot6+3\cdot4=36\).
Both exact leading coefficients separate.

### Actual third-site cuts and the missing old defect

The exact covers lift both terminal equations and recover
\(s,p\) using a separated member of each alternative pair of
linear rows. The third-read comparison is the same as above:
the actual \((S-I)^2\mathbf V\) vanishes at the third clock
because the zero connecting tap annihilates the first two
inputs to its final strict multiplication. Compare its
model \((J-I)^2K\) with the actual normalized terminal
model at the first site and each possible unmasked old
third site.

| Old penultimate | Outer degree | Old/T/product lifts | Negative discriminants | Strict third cuts |
| --- | ---: | ---: | ---: | ---: |
| \(1\) | 21 | 13 | 0 | \(52>2^{-2}\) |
| Side | 36 | 20 | 3 | \(68>2^{-6}\) |

The last column gives the number of comparisons and the
strict lower bound on their absolute margins. Run
`sdirk16-nonsparse-zero-mask-side-zero-tap.py` with
`--fresh-terminal`; its historical old-terminal mode is
unchanged.

For affine \(K(b)=0\), the earlier exceptional first-pair
projection (6) did not use the terminal. It gives three
old boxes, one negative discriminant. Both surviving
early clocks are non-old and the scalar completion in
that same replay returns the third non-old clock. Here
that clock is the **actual \(T\)**, not an assumed old
terminal. Substitute its normalized model in the unchanged
mixed-model subtraction \(\bar R=R_T(b)R_*-R_*(b)R_T\) and
two-row comparison (7). Both cuts separate by \(>1/2\).
This proof does not need division by the vanishing
old defect or an assumption on the third live row.
Run `sdirk16-nonsparse-affine-zero-tap-old-terminal.py`
with `--fresh-terminal-zero-third`; both prior modes are
unchanged.

For the regular third-site comparison, no mask or a sole
mask at \(\tau\) leaves both possible old third sites
unmasked. Any other sole old mask is already ruled out
by the [fresh-terminal off-endpoint mask proof](#non-old-terminal-old-penultimate-mask-off-the-endpoints),
and the paid rank permits at most one. Together with the
affine regular and zero-scale arguments, this covers the
two-non-old-start, non-old-terminal zero-tap chart. The
affine \(a=5/3\) intersection is the complementary
\(t=0\) family itself. This is an exact-arithmetic
exclusion under the stated fixed-head hypotheses, not
an unrestricted real stage bound or a claim about another
physical chart.

## Linked complementary terminal 1 and an old penultimate: two singular guards

**Scope.** Keep the real ordinary order-ten causal fixed-head six-site
chart with \(M\mathbf g\ne0\), no pure mean-kernel generator through
length three, no masks, and the preceding feed, protected isolation,
weighted-adjoint, distinctness and nonzero-share hypotheses. Use
\(b=4-a,\ t=0\), old terminal \(T=1\) and old penultimate label.
The first two live labels \(y,z\) are non-old and their strict
coefficient is nonzero, so the paid complementary split gives
\(z=(3y-1)/2\). By symmetry of the complementary scalar formulas
write the penultimate label as \(a\). Then the third and fourth
labels are \(b,w\), where \(w\) is the other non-old label. This
note excludes a singular penultimate-model pivot and a singular
first-three right-prefix matrix in this chronology. It does not
exclude the nonsingular linked cases or prove a stage-count bound.

### Shared second-row equation

Write \(r=a(4-a)\), \(s=(r-2)/2\), \(h=3s\),
\(K=-X^2/2+2X-1\), \(Q=(X-1)(X-a)(X-b)\),
and \(H_C(X)=(5-X)s-2(X-1)\).
The old interpolation and quotient for a model \(F\) are
\(F_F(i)=F(i)/K(i)\) and \(U_F=(KF_F-F)/Q\); put \(U_F^\#=sU_F\)
and \(B_F=H_CU_F-F_F\). To distinguish model and interpolation,
below \(R\) is the normalized terminal model at \(1\) and \(V_1\)
is the corresponding affine-in-terminal correction basis model of
the five paid moment rows. Write \(f_0=(J-I)K\),
\(H_y=H_C(y)\), \(\nu=z-y-2\), and let \(\Omega\) be the
scalar quadratic in the zero-tap companion. Define
\[
 \begin{aligned}
 N&=H_y\Omega(y)K(z)+h\,f_0(y)\Omega(z),\\
 \Delta&=\frac{f_0(y)H_C(z)\Omega(z)-f_0(z)H_y\Omega(y)}{y-z},\\
 \mathcal L&=[X]B_R+(y+z)[X^2]B_R,\qquad
 \mathcal T=3U_R^\#(z)+\nu B_R(y).
 \end{aligned}
 \tag{1}
\]
The quotient in \(\Delta\) is polynomial. At a genuine tableau
\(H_y\ne0\), \(D_x\ne0\) on every live clock, and
\(\Omega(y)=D_zD_w\ne0\). The first calibration and scalar
cardinal formulas give \(N=H_y\Omega(y)V_z\).
Using \(h f_0+H_C K=Q\) gives
\(H_C(z)N-H_y\Omega(y)Q(z)=h(y-z)\Delta\);
in particular \(N,\Delta\) do not both vanish.

At the second live site the terminal corrected mean is
\(Q(z)U_R(z)-V_z F_R(z)\).
Its first entry is \(V_y B_R(y)\). Using
\(Z_z=-[1+\nu C(z)]V_z+\nu Q(z)/h\) for the common commutator
therefore gives
\[
 V_z\bigl(F_R(z)+[1+\nu C(z)]B_R(y)\bigr)
 =Q(z)\bigl(U_R(z)+\nu B_R(y)/h\bigr).
\]
By (1) this is \(N\mathcal L+\Delta\mathcal T=0\).
The replay evaluates its multiple by \(y-z\) without dividing
any scalar recovery factors.

### The penultimate pivot cannot vanish

Define
\(\mathcal A(F)=B_R(y)F(b)-B_F(y)R(b)\).
The normalized penultimate model is \(R_a+\eta V_1\).
The corrected combination with the terminal has zero corrected
mean at \(y\), hence everywhere, and its actual mean at \(b\)
vanishes. Since \(b\) is unmasked,
\(\mathcal A(R_a)+\eta\mathcal A(V_1)=0\).
Put \(\omega=\mathcal A(V_1)\).

If \(R(b)=0\), the replay separates \(R(a)\) and \(V_1(b)\)
on all four real boxes. The first-row terminal coefficient
\(B_R(y)\) cannot vanish: otherwise the terminal corrected
mean would vanish everywhere, forcing both \(R(a)=0\)
and \(R(b)=0\) at the unmasked old nonterminal sites.
Thus \(R(b)=0\) implies
\(\omega=B_R(y)V_1(b)\ne0\).

It remains to take \(R(b)\ne0\).
If \(\omega=0\), then \(\mathcal A(R_a)=0\).
Replace \(R_a\) by \((R_a-R)/(a-1)\), which is affine
in \(a\) as a quartic model. The two equations are quadratic
in \(y\); their padded Sylvester degree is 18 in \(a\).
The factor \(R(b)^2\) is exact: each shifted row pair consists
of multiples of the same shifted \(B_R\) plus multiples of
\(R(b)\). In the determinant any term with fewer than two
\(R(b)\) contributions has a dependent row pair.
After this division the degree is ten.

At a root of \(H_C(b)\), the value \(y=b\) is a common
solution since \(B_F(b)=-F(b)/s\) for every model \(F\).
The three roots of \(H_C(b)=-a^3/2+3a^2/2+3a-7\) are
simple, and the replay separates \(R(b)\) there.
The further exact quotient by this cubic has degree seven
and is nonzero on all three cubic fibres. Thus the common
root \(y=b\) is the only finite common root in each such
fibre: two distinct finite roots would give two independent
evaluation vectors in the padded Sylvester kernel, forcing
the determinant and its derivative to vanish. All these
fibres are forbidden by the non-old start.
The remaining seven lifts fail the actual terminal second-row
equation by more than \(2^7\). Hence \(\omega\ne0\).

### The right-prefix rank cannot drop

The three paid old-null inputs of length at most three are
\(\mathbf V,X\mathbf V,EQ\), with independent models \(K,XK,Q\).
Their first two mean rows are independent because \(V_y\ne0\),
\(y\ne z\), and \(Q(z)\ne0\) (including when \(V_z=0\)).
The unique direction killed by both rows has model and mean
\[
 \begin{aligned}
 \kappa&=(s+2)N-h\Delta,\qquad
 \ell(X)=\kappa(X-y)-NH_y,\\
 F&=\ell K+NQ,\qquad
 \mathbf w=EF-\mathbf u\,E\ell .
 \end{aligned}
 \tag{2}
\]
Indeed \((z-y)\kappa=H_yN-H_y\Omega(y)Q(z)\), which
gives \(\mathbf w_z=0\), and its first mean is zero by
\(H_yV_y=Q(y)\).
A singular third-row prefix means exactly \(\mathbf w_{x_3}=0\).
Then its paid primitive agrees with the input at both the
third and fourth rows, independently of any other strict entries.

The symbolic replay verifies
\(B_{JK}=-1\), \(B_{J(XK)}=1/4-X\), and
\(B_{JQ}+H_C=r-5/2\). Thus
\(B_{JF}(y)=\kappa/4+N(r-5/2)\).
At an unmasked old \(b\) where \(S_{\rm live}\mathbf w=\mathbf w\),
comparison of the corrected primitive with the terminal gives
\[
 B_R(y)\bigl[J F(b)-\ell(b)K(b)\bigr]
       -\bigl[\kappa/4+N(r-5/2)\bigr]R(b)=0.
 \tag{3}
\]
Here \(S_{\rm live}\mathbf w_b=\mathbf w_b=\ell(b)V_b\),
and the nonzero factor \(1-u_b/K(b)\) cancels. At a non-old
fourth clock the replay instead uses the actual undivided
corrected-mean comparison, clearing its cardinal denominator.

### Third clock \(b\)

Since \(V_b\ne0\), singularity gives
\(\ell(b)=-H_C(b)N-h(b-y)\Delta=0\).
Together with the terminal row this requires
\(h(b-y)\mathcal L-H_C(b)\mathcal T=0\).
Also \(N\ne0\) since \(b\ne y\), so after scaling (2) let
\(F=H_y(X-b)K+(b-y)Q\). Equation (3) for this model supplies
the second cubic.

The degree-30 padded projection has an exact
\(H_C(b)^2\) factor. To see the second power, express its
two cubics as
\(h(b-y)\mathcal L-H_C(b)\mathcal T\) and
\[
 H_y P_R(y)+(b-y)Q_R(y),\qquad
 \begin{cases}
 P_R(y)=B_R(y)\bigl[J(XK)(b)-bJK(b)\bigr]-R(b)/4,\\
 Q_R(y)=B_R(y)JQ(b)-(r-5/2)R(b).
 \end{cases}
\]
At a root of \(H_C(b)\), \(B_F(b)=-F(b)/s\), and the
three symbolic identities above give \(P_R(b)=Q_R(b)=0\).
Also \(H_y=H_C(b)+(s+2)(b-y)\).
The first cubic has a simple \(y=b\) root there,
since \(h\mathcal L\ne0\) by the checked guard. Its lifted
root has \(y-b=O(a-a_0)\) near each such real \(a_0\).
On it the second cubic vanishes to order at least two.
Factor the first cubic by the monic analytic root and use
resultant multiplicativity; this proves the second power
even though its padded leading coefficient can vanish at
\(a_0\). The quotient is nonzero on each of the three
fibres. If another finite common root existed there, it would
force the resultant of the remaining analytic factor to
vanish as well, giving order at least three. Thus precisely
the forbidden \(y=b\) can occur on each removed fibre.

The remaining degree-24 projection has ten real lifts.
Four fail the terminal second-row equation by more than
\(2^{10}\); the other six fail the genuinely paid fourth
row at \(w\) by more than \(2^{16}\).

### Third clock \(w\)

In this case singularity is exactly
\(\mathcal M(QF)=0\). Indeed scalar precision applies to
\(QF\) of degree at most six, and the weighted pairing with
\(Q\mathbf u\,E\ell\) vanishes by the degree-four cardinal
identity. Only the remaining non-old mean contributes,
with nonzero factor \(q_w Q(w)\).

Set
\(m_j=\mathcal M(X^jQK)\) for \(j=0,1\),
\(m_2^\#=\mathcal M(Q^2)\),
\(v=m_1-y m_0\), and
\(A=(s+2)m_1+m_2^\#-(5s+2)m_0\).
Then singularity requires \(A N-hv\Delta=0\).
Eliminate \(N,\Delta\) with the terminal row to get
\(hv\mathcal L+A\mathcal T=0\).
For (3) at fourth clock \(b\), take
\((\kappa,N)=(H_y m_0-m_2^\#,v)\).
This is a homogeneous normalization using \(\mathcal M(QF)=0\);
if it is zero, the normalized equation is still necessary
and its fibre is handled separately. The resulting
fourth-row equation is cubic in \(y\), since
\(y\kappa+H_yN=H_y m_1-y m_2^\#\) is affine.

Both cubics are exactly divisible by \(s\). At \(s=0\)
one has \(Q=H_C K\), \(A=0\), and
\(\kappa=2N\), so the normalized \(F\) vanishes identically,
as does the first cubic. The quotient cubics give degree 24.
The remaining factor \(A/s\) is quadratic with two
distinct real roots. On these fibres \(m_0\ne0\), and
\(y=m_1/m_0\) gives the common root through the zero
normalization. The degree-22 quotient separates at both
roots, proving as above that neither fibre has any other
finite common root. At each, the actual terminal row fails
by more than \(2^{13}\). All fourteen other lifts fail the
same terminal row by more than \(2^8\).

Run `sdirk16-nonsparse-linked-one-old-penultimate-singular.py`
beside the shared complementary zero-tap provider. These
are exact directed replays of the two singular guards, not
a classification of the nonsingular linked tableaux or a Lean proof.

## Linked complementary terminal 1 and an old penultimate: the zero-mask case

**Result.** Retain the real ordinary order-ten causal physical
fixed-head six-site chart, \(M\mathbf g\ne0\), no pure mean-kernel
generator through length three, and its feed, protected isolation,
weighted-adjoint, distinctness and nonzero-share hypotheses.
Use the complementary old family \(b=4-a,\ t=0\), no masks, old
terminal \(T=1\) and old penultimate label. If the first two live
labels \(y,z\) are non-old and their strict coefficient is nonzero,
this chart is impossible. The companion zero-coefficient proof
therefore finishes this terminal and penultimate type. Neither case
addresses a non-old penultimate, another terminal label, an affine
old family, or an unrestricted stage-count bound.

The complementary split forces \(z=(3y-1)/2\).
By symmetry of the scalar formulas take the penultimate label to
be \(a\). The other two live labels in positions three and four
are then \(b,w\) in either order, with \(w\) the third non-old clock.
We will project the first two rows and use one divided endpoint
condition or the third-row primitive on each remaining pair.

### A homogeneous endpoint comparison

Write \(r=a(4-a)\), \(s=(r-2)/2\), \(h=3s\),
\(K=-X^2/2+2X-1\), \(Q=(X-1)(X-a)(X-b)\) and
\(H_C=(5-X)s-2(X-1)\). Let \(R=R_1\) be the normalized
terminal model, and \(V_1\) the model correction used in the
five paid rows for the penultimate \(R_a+\eta V_1\).
For a model \(F\), use the known old interpolation
\(F_F(i)=F(i)/K(i)\), \(U_F=(K F_F-F)/Q\),
\(U_F^\#=sU_F\), and \(B_F=H_C U_F-F_F\).
A model with actual mean \(\mathbf v\) has corrected mean
\(\mathbf W_F=\mathbf v-EF+\mathbf u\,E F_F\) on the
one-dimensional old-null pure line. If \(v_y=0\), its first
entry is \(V_yB_F(y)\), with \(V_y\ne0\).

For a model \(F\) write
\(\mathcal A(F)=B_R(y)F(b)-B_F(y)R(b)\).
The combination of terminal and penultimate inputs that gives
zero first corrected entry also has zero mean at \(b\).
Since \(b\) is unmasked, this implies
\(\mathcal A(R_a)+\eta\mathcal A(V_1)=0\).
Put \(\omega=\mathcal A(V_1)\) and \(n=\mathcal A(R_a)\).
The homogeneous combination
\[
 G=\omega R_a-nV_1+
      \bigl[B_{V_1}(y)R_a(b)-B_{R_a}(y)V_1(b)\bigr]R
 \tag{1}
\]
is an actual combination of the two endpoint models, because
\(\omega(R_a+\eta V_1)=\omega R_a-nV_1\). No division
by \(\omega\) occurs. Direct cancellation gives
\(G(b)=B_G(y)=0\), so \(\mathbf W_G=0\) everywhere.
In particular \(G(z)-u_z F_G(z)=0\) at the second live row.
This also permits a useful exact division: both polynomials
\(G\) and \(F_G\) vanish at \(b\), whereas the actual second
label \(z\) is non-old and therefore \(z\ne b\).

### Project the first two rows

Use \(f_0=(J-I)K\) and the same \(\Omega\) as the complementary
zero-coefficient companion. Scalar precision fixes \(w\) by
\(U=\mathcal M(Q(X-y)(X-z))=D_w\ne0\),
\(Uw=\mathcal M(XQ(X-y)(X-z))\) and
\(UD_y=\Omega(z),\ UD_z=\Omega(y)\).
The actual first calibration fixes
\(u_y=-h f_0(y)/H_C(y)\). Set \(H_y=H_C(y)\),
\(\nu=z-y-2\), and
\[
 \begin{aligned}
 N&=H_y\Omega(y)K(z)+h f_0(y)\Omega(z),\\
 D&=\frac{f_0(y)H_C(z)\Omega(z)-f_0(z)H_y\Omega(y)}{y-z},\\
 L_F&=[X]B_F+(y+z)[X^2]B_F,\qquad
 T_F=3U_F^\#(z)+\nu B_F(y).
 \end{aligned}
 \tag{2}
\]
Here \(N=H_y\Omega(y)V_z\) and
\(H_C(z)N-H_y\Omega(y)Q(z)=h(y-z)D\).
Thus \(N,D\) cannot both vanish, since the actual
\(H_y,\Omega(y),Q(z)\) are nonzero.

For every endpoint-supported model the second-row corrected line,
with \(Z_z=-[1+\nu C(z)]V_z+\nu Q(z)/h\), gives
\(N L_F+D T_F=0\). Apply this to \(R\) and \(G\).
Since \(B_G(y)=0\), their elimination gives the necessary pair
\[
 N L_R+D T_R=0,\qquad
 L_R\bigl(3U_G^\#(z)\bigr)-L_G T_R=0 .
 \tag{3}
\]
Use \(Y=y-1\) and inner parameter \(A=a-2\). The first polynomial
has degrees at most \((6,7)\) in \((A,Y)\): \(N\) has \(Y\)-degree
at most five, and the highest total-degree-six term cancels in the
antisymmetric numerator of \(D\), so its \(Y\)-degree is at most four.
The coefficients of \(G\) have \(A\)-degree at most six and
\(Y\)-degree at most two. As a polynomial in a separate clock \(X\)
and \(y\), \(B_G(X)\) is the alternating determinant of the
two \(B\)-evaluation rows and the fixed evaluation row at \(b\).
Its quotient by \(X-y\) is in the span of \(1,X+y,Xy\).
Consequently \(L_G\) has \(Y\)-degree at most two, whereas
\(U_G^\#(z)\) has degree at most three. The second polynomial in
(3) has \(Y\)-degree at most five and is identically zero at \(a=1\),
where \(R_a=R\). Dividing that row by \(a-1\) gives degree bounds
\((5,5)\). Thus the padded Sylvester determinant has \(A\)-degree
at most \(5\cdot6+7\cdot5=65\).

At each of the three simple real roots of \(H_C(b)\), \(y=b\)
is a common root of (3): \(H_y=f_0(y)=0\) at that specialization,
and \(B_F(b)=-F(b)/s\) makes (1) zero. The check separates
\(s,a-1,y-z\) there. This proves the cubic factor in the projection.
The degree-62 quotient is nonzero at all three factors' roots.
A second finite common root would give two independent evaluation
vectors in the padded Sylvester kernel, forcing the determinant
to have zero derivative and contradicting this simple-factor check.
The full three fibres are therefore forbidden old-first collisions.

### Last cuts on the directed lifts

The remaining real cover has 46 old-clock boxes, each with one
directed second-coordinate lift. At a true pair the second-row
identity of \(G\) proved above can be divided by \(z-b\) before
any evaluation. In the replay it is tested in the cleared form
\[
 H_y\Omega(y)\left(\frac{G}{X-b}\right)(z)
   +3 f_0(y)\Omega(z)\left(\frac{s F_G}{X-b}\right)(z)=0 .
 \tag{4}
\]
The divisions are exact polynomial divisions, not small
denominator tests. This rejects six lifts by more than \(2^{18}\).
No claim about the location or multiplicity of their exact roots
is needed.

For the other lifts use a paid cubic input whose mean vanishes
at both initial rows. Put
\[
 k=H_y\bigl(N-\Omega(y)Q(z)\bigr),\qquad
 n'=(z-y)N,\qquad \ell(X)=k(X-y)-n'H_y,\qquad
 F_*=\ell K+n'Q .
\]
The corresponding actual old-null input is
\(k(X-y)\mathbf V+n'(EQ-H_y\mathbf V)\), with mean
\(EF_*-\mathbf u\,E\ell\). Its first two entries vanish
by (2), even if a coefficient vanishes. Its length is at
most three, so one primitive is paid. If \(x\) is third,
the primitive agrees there with the input, and the
corrected mean can again be compared to the terminal
using the first entry. Write \(B_*=B_{JF_*}(y)\)
and \(B_T=B_R(y)\). If \(x=b\), unmasked old interpolation
reduces the comparison to
\[
 B_T\bigl(JF_*(b)-\ell(b)K(b)\bigr)-B_* R(b)=0 .
 \tag{5}
\]
If \(x=w\), set
\(L=B_T(J-I)F_*-B_*R\) and
\(P=B_T(s\ell-sF_{JF_*})+B_*sF_R\).
Since \(u_w=-h f_0(y)\Omega(z)/(H_y U^2)\),
the necessary cleared comparison is
\[
 sH_y\,\operatorname{Hom}_4(L;Uw,U)
   -h f_0(y)\Omega(z)\operatorname{Hom}_2(P;Uw,U)=0 ,
 \tag{6}
\]
where \(\operatorname{Hom}_d(F;W,U)=U^dF(W/U)\).
This form needs no division by the recovered clock.
All forty cuts of (5) and all forty of (6) separate,
respectively by more than \(2\) and \(2^{-8}\).
Thus neither third site is possible. The proof does not rely
on the separately established regularity of the penultimate
pivot or the fourth-row prefix.

### Exact coverage

Run `sdirk16-nonsparse-linked-one-old-penultimate.py` adjacent
to the canonical complementary zero-coefficient provider and
the existing affine-generic completion provider. The latter's
same-root refinement verifies a radius \(2^{-650}\) box
inside the archived sealed head using 896-bit directed
arithmetic. The five sealed model rows are solved again
in that same box, so no lower-precision model coefficients
are substituted into the refined projection.

The projection calculation evaluates 66 directed determinants
at distinct rational points and uses Newton interpolation
at the proved degree bound 65. No coefficients above the
proved bidegrees are used. Full-real signed Bernstein coverage
produces the old-clock boxes. Taylor interval Newton intersections
preserve every root while shrinking those boxes. At each box a
directed polynomial division chain in \(Y\) gives the common
linear root enclosure, with a full-real cover of one equation as
fallback when a pivot cannot be certified. Only separation of a
necessary equation discards a lift. The cut counts are three
analytic collision fibres, 46 retained lifts, six exact second-row
quotient cuts and forty plus forty actual third-row cuts.
This is a written scoped chart exclusion with an exact replay,
not a Lean certificate.

## Complementary linked side terminal and other side old penultimate

**Result.** Keep the real ordinary order-ten causal fixed-head
six-site chart with \(M\mathbf g\ne0\), no pure mean-kernel
generator through length three, and the preceding feed,
protected-isolation, weighted-adjoint, distinctness and
nonzero-share hypotheses. In the complementary old family
\(b=4-a,\ t=0\), assume no masks, two initial non-old labels
\(y,z\), and a nonzero strict coefficient from the first
to the second live row. It is impossible for a side old
label to be terminal and the other side old label to be
penultimate. This does not cover penultimate \(1\) or a
non-old penultimate, the affine family, or an unrestricted
stage-count bound.

The fixed complementary formulas used below are symmetric
in \(a,b\): \(K(a)=K(b)=s\), and the old hull, old
interpolation, and first two live-row identities depend on
their set, not their physical row order. Thus write terminal
\(T=a\), penultimate \(\tau=b\), and unused old label \(d=1\).
This relabels those scalar formulas, not the actual old rows.
The linked relation is \(z=(3y-1)/2\); the third and fourth
live labels are \(1,w\) in either order.

### Use the same endpoint projector

Use \(N,D,L_F,T_F\) of the terminal-one linked proof, and let
\(R=R_a,\ V=V_a\). In the homogeneous endpoint construction
replace the penultimate basis model by
\[
 A\coloneqq \frac{R_b-R_a}{b-a}=R^{[1]}+4R^{[2]},
 \quad R_t=R^{[0]}+t R^{[1]}+t^2 R^{[2]}.
\]
This is permitted since \(a\ne b\). The alternating endpoint
combination is linear in that basis model, and vanishes if it
equals \(R_a\), so this replacement only rescales its necessary
equations. With \(d=1\), the resulting model \(G\) has
\(G(1)=B_G(y)=0\) and zero corrected mean. Its first two
actual means vanish. The same two projector rows are
\[
 \mathcal F=N L_R+D T_R,\qquad
 \mathcal G=3L_R U_G^\#(z)-L_G T_R.
 \tag{1}
\]
In the inner variable \(a-2\), \(R_a,V_a,A\) have coefficient
degrees at most \(2,1,0\). Evaluation at \(d=1\) adds no
degree, so the coefficients of \(G\) have degree at most
three. The same alternating divided difference as before
gives \(Y=y-1\) degree at most two for \(L_G\).
Consequently the bidegrees of \(\mathcal F,\mathcal G\)
are bounded by \((8,7),(5,5)\) in \((a-2,Y)\), and their
padded resultant degree is at most \(5\cdot8+7\cdot5=75\).
The replay verifies the leading coefficient is nonzero.

### Two exact factors and their complete fibres

Put \(\delta=[X^2]B_R\) and \(T_0=T_R|_{Y=0}\).
At \(Y=0\) both clocks are \(1\) and \(N=0\) since
\(H_C(1)K(1)+3s(J-I)K(1)=0\).
Also \(G(1)=B_G(1)=0\), which forces \(U_G^\#(1)=0\)
from \(B_G(1)=4U_G^\#(1)-2G(1)\).
Thus both rows in (1) have a common \(Y=0\) root on every
\(T_0=0\) fibre. This proves the exact factor \(T_0\).
It is a quadratic with two simple real roots, on which
\(\delta\ne0\). The final saturated quotient separates
on both fibres. A second finite common root would give
two independent evaluation vectors in the padded Sylvester
kernel and make the projection vanish to higher order.
Thus only the forbidden \(y=z=1\) occurs on these fibres.

To handle the drop in leading degree at \(\delta=0\),
reverse the polynomials in \(Y\) using their padded
degrees. With reciprocal coordinate \(\xi\), put hats
on \(N,D,L_R,T_R,U_G^\#,L_G\) using padded degrees
\(5,4,1,3,3,2\), respectively. The reversed rows are
\[
 \widehat{\mathcal F}
   =\xi\,\widehat N\widehat L_R+\widehat D\widehat T_R,
 \qquad
 \widehat{\mathcal G}
   =3\xi\,\widehat L_R\widehat U_G^\#-\widehat L_G\widehat T_R .
 \tag{2}
\]
Both \(\widehat L_R(0)\) and \(\widehat T_R(0)\) are
multiples of \(\delta\). At a root \(a_0\) of \(\delta\),
\(\widehat T_R\) has a simple root at \(0\): its linear
coefficient is \([X]B_R/2\), which separates.
The analytic root \(\xi_T(a)\) through zero therefore satisfies
\(\xi_T(a)=O(a-a_0)\). Also
\(\widehat L_R(\xi_T(a))=O(a-a_0)\).
By (2) both reversed rows evaluated at this root vanish
to at least second order in \(a-a_0\).
The reverse first row itself has a simple root at zero
(the checked coefficient of \(Y^6\) in \(\mathcal F\)
is nonzero). Its analytic root \(\xi_F(a)\) differs from
\(\xi_T(a)\) by \(O((a-a_0)^2)\), by the nonzero derivative.
Thus \(\widehat{\mathcal G}(\xi_F(a))\) also vanishes
to at least second order.
Factoring the first row by this monic analytic factor and
using resultant multiplicativity proves an exact
\(\delta^2\) factor, even at a padded-degree drop.
Padded reversal changes the resultant only by a fixed sign.

The replay verifies that \(\delta\) has two simple real roots,
distinct from the \(T_0\) roots, and checks the stated
derivatives. The final quotient separates on both reciprocal
fibres. If another projective common root lay there, it
would remain a common root after the analytic factor for
\(\xi_F\) is removed. The remaining padded determinant
would vanish too, giving at least third order, a contradiction.
So these fibres have only the root at reciprocal zero,
not a finite \(Y\). This also guards any extra finite root
without assuming that a numerical leading-coefficient drop
eliminates the fibre.

After removing \(T_0\delta^2\), the degree-69 polynomial
has 31 real cover boxes. The replay uses the same 896-bit
enclosure of the sealed head, directed determinant evaluations
and provable interpolation, full-real Bernstein cover,
Taylor interval Newton intersections, and checked linear
remainder lifting as the terminal-one linked proof.

### Final rows

The actual model \(G\) in (1) and its old interpolation
\(F_G\) have the exact factor \(X-1\).
At the actual second non-old label \(z\), the necessary
zero-corrected comparison is therefore tested as
\[
 H_C(y)\Omega(y)\left(\frac{G}{X-1}\right)(z)
   +3 f_0(y)\Omega(z)\left(\frac{s F_G}{X-1}\right)(z)=0,
 \quad f_0=(J-I)K .
 \tag{3}
\]
Here the division is polynomial, allowed by \(z\ne1\), and
no interval is discarded just because it resembles a
clock collision. Two lifts fail (3) by more than \(2^{20}\)
in the replay normalization.

For each remaining 29 lift, apply the same paid cubic input
whose first two means vanish as in the terminal-one linked
proof. If the third clock is the unmasked old \(1\), compare
its actual primitive (which agrees there with its own mean)
with the terminal using their corrected first-row values.
If the third is \(w\), use the other comparison in
homogeneous cardinal coordinates, without dividing by \(U\).
The shared helper is parameterized only by terminal \(a\)
and remaining old clock \(1\). All 29 old cuts separate
by more than \(2^{-3}\), and all 29 non-old cuts by
more than \(2^{-20}\). Thus neither third clock works.
This uses no previously frozen linked singular-rank lemma
as a premise.

Run `sdirk16-nonsparse-linked-side-terminal-other-side-penultimate.py`
beside the modularized terminal-one linked provider. The
provider's terminal-one specialization keeps its original
projectors and all prior acceptance counts. This is an exact
directed replay of a scoped written exclusion, not a Lean
certificate.

## Complementary linked side terminal with either old penultimate

Keep the real ordinary order-ten causal fixed-head six-site chart, with nonzero
grouped mean of the quadratic defect, no pure mean-kernel generator through length
three, and the same feed, protected-isolation, weighted-adjoint, distinctness,
and nonzero-share hypotheses as the published terminal-one linked theorem.
In the complementary old family \(b=4-a,\ t=0\), assume zero masks, two initial
non-old labels \(y,z\), and a nonzero strict coefficient from the first
to the second of those live rows. If a side label is terminal, **neither old
penultimate label is possible**. This theorem does not cover a non-old
penultimate, affine old clocks, or an unrestricted stage lower bound.

The orientation with the other side old penultimate is proved in the previous
side-linked section, with the same 31 ordinary lifts and exact cuts. What
follows is its companion for penultimate \(1\). In both orientations use the
published parameterized provider, which does not change its terminal-one
default. We may call the terminal \(a\), since the complementary scalar
formulas use the set of side clocks, and \(K(a)=K(b)=s\). No physical old rows
are interchanged. The linked relation remains \(z=(3y-1)/2\).

### Penultimate 1: one shared projector of degree 96

Let \(R=R_a\), \(V=V_a\), and use \(d=b\) for the remaining old label.
In the homogeneous endpoint comparison use
\[
 A\coloneqq\frac{R_1-R_a}{1-a}
       =R^{[1]}+(1+a)R^{[2]},\qquad
 R_t=R^{[0]}+tR^{[1]}+t^2R^{[2]}.
 \tag{1}
\]
The comparison is alternating in terminal and penultimate models before
the actual penultimate correction is removed, and \(1-a\ne0\).
Thus the usual homogeneous calculation gives a model \(G\) with
\(G(b)=B_G(y)=0\) and zero corrected mean. More explicitly its coefficients
are the cofactors of the two rows of \(B_F(y)\) and \(F(b)\) evaluated
on \((R,V,A)\). No penultimate pivot is divided out.
Use the same necessary equations
\[
 \mathcal F=N L_R+D T_R=0,\qquad
 \mathcal G=3L_R U_G^\#(z)-L_G T_R=0.
 \tag{2}
\]
The new degree issue is the moving evaluation \(d=b\). In the alternating
model \(G\) only, one may replace \(R_a\) by \(R_1\) because
\(R_a=R_1+(a-1)A\). The three model coefficient degrees
in \(a-2\) are then bounded by \(0,1,1\), and evaluation at \(b\) adds at most
four in just one row. Thus \(G\) has degree at most six in \(a-2\).
The same \(B_G(X)\) alternating divided-difference identity bounds the
\(Y\)-degree of \(L_G\) by two, where \(Y=y-1\). Both \(B_F\) and \(U_F^\#\)
are fixed linear maps in the coefficients of \(F\) in this complementary
family. Consequently (2) has bidegrees at most \((8,7),(8,5)\) in
\((a-2,Y)\), and the padded Sylvester determinant has degree at most 96.
Its leading coefficient separates in the replay.

### Guard every removed fibre

First remove \(H_C(b)\), not the \(Y=0\) factor used for penultimate \(b\).
At a root of \(H_C(b)\), choose \(y=b\).
The complementary identity gives \(f_0(b)=-H_C(b)/3=0\).
The exact relation \(b\ne1\) follows from \(H_C(b)=0\) and \(s\ne0\)
there; hence \(y\ne z\). Both \(N,D\) vanish, and
\(B_F(b)=-F(b)/s\) makes the alternating endpoint combination \(G\)
zero. Thus (2) has the forbidden root \(y=b\) on every such fibre.
The cubic has three distinct simple real roots, by sign changes on
\((-3,-2),(1,2),(3,4)\) for \(a\); the replay also checks its derivative.
The final quotient separates at all three, and so does \(\delta=[X^2]B_R\).
Two different finite common roots at one of these values of \(a\)
would give two independent evaluation vectors in the padded Sylvester
kernel, contradicting simplicity of the resultant factor.

Next remove \(\delta^2\) using the reciprocal-root proof in the
preceding side-terminal section. The reversed second row has exactly
the same form as (2) there. The same derivative and nonzero-quotient
guards again show these fibres have no finite root.

The final quotient has degree 89. To preserve directed enclosures
one may divide by the reversed coefficient array of \(\delta\)
from the low-degree end and reverse the quotient back. The nonzero
constant pivot is checked. This is exactly the same algebraic division,
not a new saturation; the two roots in \(a-2\) have magnitude greater
than one, so it avoids needless interval growth in the degree-96
interpolation.

### Use the same two last comparisons

The ordinary real cover now has 53 old-clock boxes, with one accepted
directed \(Y\) enclosure for each. Since both \(G\) and \(F_G\) vanish
at \(d=b\), divide the actual second comparative identity by \(X-b\)
before evaluating at the non-old \(z\). In its cleared form the necessary
identity is
\[
 H_C(y)\Omega(y)\left(\frac{G}{X-b}\right)(z)
       +3f_0(y)\Omega(z)\left(\frac{sF_G}{X-b}\right)(z)=0.
 \tag{3}
\]
Ten lifts separate by more than \(2^{17}\).
The remaining 43 use the existing paid cubic input whose first two
means vanish. Its third clock is \(b\) or the other non-old clock \(w\).
The shared old third comparison at \(b\) separates on all 43 by more
than \(1/2\); the shared non-old third comparison separates on all 43
by more than \(2^{-24}\), in the same replay normalizations.

The combined runner replaces the source adjacent to the already-published
side-linked section, but with no flags retains its original orientation and
same output. Pass `--penultimate-one` for the new orientation alone
or `--both` to prepare one sealed head and check both orientations.
Expected counts are:
- Other side old penultimate: 2 finite forbidden and 2 reciprocal-only
  fibres; 31 lifts, 2 exact second-row quotients, 29 + 29 actual third cuts.
- Penultimate 1: 3 finite forbidden and 2 reciprocal-only fibres;
  53 lifts, 10 exact second-row quotients, 43 + 43 actual third cuts.

This is a scoped written theorem with exact directed replays, not a Lean
certificate.

## Linked complementary terminal 1 with a non-old penultimate

**Result.** Keep the real ordinary order-ten fixed-head causal physical six-site chart, nonzero \(M\mathbf g\), no pure mean kernel through length three, and the same feed, protected isolation, weighted adjoint, distinctness and nonzero-share hypotheses. Use \(b=4-a,\ t=0\), **no masks**, terminal old clock \(1\), two non-old first live clocks \(y,z\) with nonzero second strict coefficient, and a **non-old penultimate**. This chart is impossible. It is separate from affine clocks, side terminals, and the unrestricted width-16 question.

The complementary split gives \(z=(3y-1)/2\). Write \(r=ab\), \(s=(r-2)/2\), \(h=3s\), \(Q_2=(X-a)(X-b)\), \(Q=(X-1)Q_2\), \(K=-X^2/2+2X-1\), \(f_0=(J-I)K\), \(H_C=3sC=(5-X)s-2(X-1)\). Here \(s\ne0\), as in the shared no-early-kernel entrance. Use the terminal-one linked proof's canonical \(\Omega\), definitions \(N,D,L_R,T_R\), and exact terminal second-row equation
\[
             \mathcal F=N L_R+D T_R=0
\]
for \(R=R_1\). The third and fourth live labels are \(a,b\) in either order; the penultimate \(w\) is the remaining non-old label. Swapping names \(a,b\) in these symmetric formulas does not reorder the physical old rows.

### A two-factor exact saturation

For an old-null input of model \(F\), write \(F_F\) for the old interpolant \(F(i)/K(i)\) and \(B_F=H_C(KF_F-F)/Q-F_F\). Its corrected mean is on the one-dimensional actual pure line. For an input with zero first-row mean, its first corrected entry is \(V_y B_F(y)\), \(V_y\ne0\). If the terminal coefficient \(B_R(y)=0\), take \(G=R\). Otherwise take the actual normalized penultimate model \(F_w=R_w+\eta V_1\) and \(G=B_R(y)F_w-B_{F_w}(y)R\). In both cases its corrected mean vanishes at \(y\) and hence globally, and its actual mean is nonzero and supported on the last two labels (the terminal in the first case, and a nonzero \(w\)-read in the second). At the two unmasked old zero-mean labels \(a,b\) this gives \(G(a)=G(b)=0\), so \(G=Q_2 H\), \(H\in\mathcal P_2\), and \(F_G=2H(1)Q_2\). Cancel the two exact old factors before testing the two non-old zero-mean rows. This yields \(H(y)=2H(1)u_y,\ H(z)=2H(1)u_z\). If \(H(1)=0\), the three distinct roots \(1,y,z\) force \(G=0\), contradicting the nonzero \(w\)-mean and zero corrected line. Normalize \(H(1)=1\).

For \(\Delta_1(F)=\mathcal M((X-1)(JF-F))\), one has \(\Delta_1(Q_2H)=0\). In fact the actual grouped primitive of its two-endpoint-supported mean changes it only at the terminal; the two paid left marked primitive rows and the first moment rows give exactly this difference. No normalized model coefficient at the penultimate is divided out.

### Two low-degree endpoint cuts

Put \(v=X-1,\ Y=y-1,\ Z=z-1=3Y/2\), and \(d_i=\Delta_1(Q_2v^i)\), \(i=0,1,2\). Then
\[
 H=1+\frac{t}{H_y}v+h_2 v(v-Y),\quad H_y=H_C(y),\quad
 t=sY^2-6sY+4s+2 .
\]
Indeed \(2u_y=-2h f_0(y)/H_y=1+Yt/H_y\). The actual cardinal ratio gives \(u_z/u_y=\Omega(z)/\Omega(y)\), and the second normalized read gives
\[
 h_2=\frac{(H_y+Yt)\Omega[z,y]-t\Omega(y)}{Z H_y\Omega(y)},\qquad
 \Omega[z,y]=[X]\Omega+(y+z)[X^2]\Omega.
\]
This is an exact divided difference, using that \(Y,Z,Z-Y,H_y,\Omega(y)\) are nonzero in the actual chart. Define \(D_*=d_2-Yd_1,\ E_*=H_y d_0+t d_1\). The true penultimate condition is \(E_*+H_y D_* h_2=0\), so a first endpoint projector is
\[
 \mathcal P=Z\Omega(y)E_*+
 D_*[(H_y+Yt)\Omega[z,y]-t\Omega(y)]=0.
\]
The \(Y^5\) terms cancel: with \(Z=(3/2)Y\), their two coefficients are \(+(3/2)s d_1[X^2]\Omega\) and its negative. Thus \(\mathcal P\) has bidegrees at most \((4,4)\) in \((r,Y)\), and \(\mathcal F\) at most \((3,7)\) by the earlier projector bounds (there is no side-terminal \(a\)-dependence). Their padded resultant has degree at most \(7\cdot4+4\cdot3=40\).

A second endpoint test does not use numerical divisions in \(D_*\) or any \(\Omega\). Let \(H_z=H_C(z)\), \(T=T_R\), \(L=L_R\), and \(C_R=H_zT-h(Z-Y)L\), so the actual second terminal row is \(C_R V_z=Q(z)T\). Write \(S_*=t+(Z-2)H_y\). The normalized second read gives \(V_z=-(Z/(2H_y))[S_*+H_y h_2(Z-Y)]\). Use the penultimate condition to eliminate \(h_2\) from the last row, obtaining
\[
 C_R[D_*S_*-(Z-Y)E_*]+2D_*H_yQ_2(z)T=0.
\]
Here \(t=-2Q_2(y)-(Y-2)H_y\). Consequently
\(H_z S_*+2H_yQ_2(z)=(Z-Y)F_c\), where
\(F_c=H_zH_y+2[H_y(Y+Z-2)+(s+2)Q_2(y)]\).
Substitute \(C_R\) and cancel \(Z-Y\ne0\), giving the exact pointwise cut
\[
 T[D_*F_c-H_zE_*]-hL[D_*S_*-(Z-Y)E_*]=0.                 \tag{*}
\]
This cancellation needs no model-rank or prefix-rank guard.

### Real fibres and the actual third row

At a root of \(r^3+9r^2-72r+84\), take \(Y=4s/(s+2)\); the existing exact complementary identity
\((s+2)^2Q_2(1+Y)=(r^3+9r^2-72r+84)/4\) holds there at this value. The replay guards \(s,s+2\). Thus \(H_y=f_0(y)=0\) and \(t=0\), so both \(\mathcal F,\mathcal P\) vanish. This supplies an exact cubic factor. Its three real roots are simple by sign changes on \((-15,-14),(1,2),(3,4)\). The degree-37 quotient separates at all three roots; if another finite \(Y\) occurred on one of these fibres, two independent evaluation vectors in the padded Sylvester kernel would force a second power of its factor, contradicting that separation. The only finite root there is the forbidden old first clock.

The remaining full-real cover has 29 \(r\) boxes. One is entirely \(r>4\), impossible since \(r=4-(a-2)^2\). On each of the other 28 boxes the exact linear-remainder lift, or a full-real cover fallback, encloses every \(Y\). Thirteen lifts separate (*). On each of the other fifteen, take the same actual paid cubic input vanishing at the first two live rows as in the terminal-one old-penultimate proof. At the third site its grouped primitive must agree with its own mean. The same unmasked old interpolation cut applies at either \(a\) or \(b\) (each with nonzero old defect); both cuts separate on all fifteen lifts. No actual rank reconstruction of a putative survivor is needed.

Run `sdirk16-nonsparse-linked-one-nonold-penultimate.py` beside the canonical terminal-one linked provider. It keeps the latter's same-root sealed head, terminal projector, exact interpolation/cover/lift, and parameterized paid third-row cuts. The new projector adds only the displayed two-old-factor cancellation and penultimate \(\Delta_1\) test. This is a written scoped chart exclusion with directed arithmetic, not a Lean certificate or a new unrestricted stage bound.

## Complementary linked side terminal with a non-old penultimate

**Result.** In the real ordinary order-ten causal fixed-head six-site chart,
assume a nonzero quadratic-defect mean, no pure mean-kernel generator through
length three, and the established feed, protected-isolation, weighted-adjoint,
distinctness and nonzero-share hypotheses. Let \(b=4-a,\ t=0\), use zero masks,
and suppose the first two live clocks are non-old with a nonzero strict
coefficient from the first to the second live row. A side old terminal
and a non-old penultimate are impossible. This is separate from affine old
clocks and from the unrestricted width-sixteen problem.

By symmetry of the complementary scalar formulas, call the terminal \(a\)
without permuting the actual old rows. The initial clocks satisfy
\(z=(3y-1)/2\). The third clock is \(1\) or \(b\); the penultimate
\(w\) is the third non-old clock. Use the shared complementary notation
\[
 Q_2\coloneqq (X-1)(X-b),\qquad Q=(X-a)Q_2,\qquad
 s=(ab-2)/2,\quad h=3s,\quad H_C(X)=(5-X)s-2(X-1).
 \tag{1}
\]
In particular \(s\ne0\). We use the unchanged \(K=-X^2/2+2X-1\),
\(f_0=(J-I)K\), and terminal model \(R=R_a\). Let \(H_y=H_C(y)\),
\(H_z=H_C(z)\), \(Y=y-1\). Keep \(N,D,L_R,T_R,\Omega\) from the
earlier terminal linked projector, so
\(\mathcal F=N L_R+D T_R=0\) is still necessary.

### First normalize an endpoint combination

As before, for a model \(F\), \(F_F\) is the old interpolant and
\(\mathbf W_F=\mathbf v_F-EF+\mathbf u\, E F_F\) is its corrected mean,
on one common one-dimensional pure line. An input with first actual mean
zero has first corrected entry \(V_y B_F(y)\), where \(V_y\ne0\).
If \(B_R(y)=0\) take \(G=R\). Otherwise use the actual normalized
penultimate \(P=R_w+\eta V_a\) and take
\(G=B_R(y)P-B_P(y)R\). In either case \(\mathbf W_G=0\) everywhere
and its actual mean is nonzero and supported in \(\{a,w\}\):
in the first case use the terminal, and in the second use the nonzero
penultimate component. This argument does not require \(B_R(y)\ne0\).

The two unmasked old labels \(1,b\) now give \(G(1)=G(b)=0\).
Thus \(G=Q_2H\) with \(\deg H\le2\) and
\(F_G=Q_2 H(a)/s\), using \(K(a)=s\).
The first two non-old means vanish and \(Q_2(y)Q_2(z)\ne0\);
therefore \(H(y)=H(a)u_y/s\), \(H(z)=H(a)u_z/s\).
If \(H(a)=0\), the three distinct roots \(a,y,z\) force \(G=0\);
then the corrected mean equation would force its actual mean to vanish.
Normalize \(H(a)=1\).

The five model rows give
\(\Delta_a(R_t)=0\) and \(\Delta_a(V_a)=0\), where
\[
 \Delta_a(F)\coloneqq\mathcal M((X-a)(JF-F)).
 \tag{2}
\]
Indeed the first two moments of \(JR_t\) and \(R_t\) agree, and the
corresponding two differences for \(V_a\) are proportional to
\((1,a)\). Thus \(\Delta_a(Q_2H)=0\). This uses the established paid
terminal and penultimate rows, not a separate higher-word assumption.

### A small polynomial for the penultimate

The actual first calibration is \(u_y=-h f_0(y)/H_y\). The polynomial
identity
\(-3 f_0(X)-H_C(X)=(X-a)(X-b)(X-5)/2\) gives
\[
 \rho(X)\coloneqq (X-b)(X-5)/2,\qquad
 H(X)=1+(X-a)\bigl[\rho(y)/H_y+h_2(X-y)\bigr].
 \tag{3}
\]
This fixes its value at both \(a\) and \(y\); \(h_2\) is the remaining
quadratic coefficient. Set
\[
 \begin{aligned}
 D_*&\coloneqq\Delta_a((X-y)Q),\\
 E_0&\coloneqq H_y\Delta_a(Q_2)+\rho(y)\Delta_a(Q),\\
 E_*&\coloneqq(5-y)\Delta_a(KQ_2)-2(y-1)\Delta_a(Q_2)
          =E_0-\tfrac{5-y}{2}D_*.
 \end{aligned}
 \tag{4}
\]
The last equality uses \(K=s-(X-a)(X-b)/2\).
The condition \(\Delta_a(Q_2H)=0\) is \(H_yD_*h_2+E_0=0\).

The actual second terminal row is \(C_R V_z=Q(z)T_R\), with
\(C_R=H_zT_R-3s(z-y)L_R\).
Also \(V_z=K(z)-sH(z)\). Factoring its exact \(z-a\) gives
\[
 \frac{H_yV_z}{z-a}=\psi-s(z-y)H_yh_2,\qquad
 \psi\coloneqq-\tfrac12 H_y(z-b)-s\rho(y)
             =(y-1)(z-b)-\tfrac{5-y}{2}s(z-y).
 \tag{5}
\]
Multiply the terminal equation by \(H_yD_*\), cancel the legitimate
factor \(z-a\), and substitute \(H_yD_*h_2=-E_0\).
The resulting left-hand side is
\[
 C_R\bigl[D_*\psi+s(z-y)E_0\bigr]-D_*H_y(z-1)(z-b)T_R.
\]
By (4) and (5) this is \(s(z-y)\Pi\), where
\[
 \begin{aligned}
 \Pi&\coloneqq E_* C_R
       -(z-b)D_*\bigl[4T_R+3(y-1)L_R\bigr]\\
    &=T_R A_2-3L_R B_3,\\
 A_2&\coloneqq H_zE_*-4(z-b)D_*,\qquad
 B_3\coloneqq (y-1)(z-b)D_*+s(z-y)E_*.
 \end{aligned}
 \tag{6}
\]
So \(\Pi=0\); no division by \(D_*\) or a rank pivot has occurred.
For the algebra note \(H_z(y-1)-H_y(z-1)=-4s(z-y)\).

The bidegrees of \(D_*,E_*\) in \((a-2,Y)\) are at most \((3,1),(2,1)\):
\(Q_2\) adds only one side degree, and \(\Delta_a\) only one.
Thus \(A_2,B_3\) have bounds \((4,2),(4,3)\). Since \(T_R,L_R\)
have bounds \((2,3),(2,1)\), \(\Pi\) has bound \((6,5)\).
The unchanged \(\mathcal F\) has bound \((8,7)\).
The padded resultant in \(Y\) has degree at most \(5\cdot8+7\cdot6=82\)
in \(a-2\); its leading coefficient separates.

### Cover finite and reciprocal specializations

At each simple root of \(H_C(b)\), put \(y=b\). Then \(H_y=f_0(y)=0\),
so \(N,D\) vanish. We have \(\rho(y)=E_0=\psi=0\); the identity
preceding (6) forces \(\Pi=0\) since \(s(z-y)\ne0\) on these fibres.
The three simple real roots of this cubic are certified by the same
sign intervals as in the companion \(a\) terminal, \(1\) penultimate proof.

At each simple root of \(T_0=T_R|_{Y=0}\), put \(y=z=1\).
Then \(N=0\), \(B_3=0\), and both projectors vanish.
In both of these finite cases the final quotient separates, and the
factors are mutually disjoint. A further finite common root would give
two independent evaluation vectors in the padded Sylvester kernel,
so the resultant would vanish to higher order. Thus these five values
only yield the indicated forbidden old first rows.

Finally put \(\delta=[X^2]B_R\). Reverse the two projectors in \(Y\)
with degrees \(7,5\), as in the two side-old penultimate proofs.
Here the reversed second projector is
\(\widehat T_R\widehat A_2-3\xi\widehat L_R\widehat B_3\),
where the padded degrees of \(A_2,B_3\) are two and three.
The preceding reciprocal-root proof still applies: evaluating each
reversed row at the analytic root branch of \(\widehat T_R\) gives
second-order vanishing, since \(\xi\) and \(\widehat L_R\) both
vanish there to first order. The replay checks the same derivative
and nonzero-quotient guards. Thus \(\delta^2\) is an exact factor
and these two fibres have no finite candidates. Directed division by \(\delta\)
is carried out from the low-degree end to keep widths small.

### Finish the 35 ordinary lifts using paid comparisons

The saturated degree-73 polynomial has a full-real cover of 35 boxes,
with one directed \(Y\) enclosure for each. Use the shared paid cubic
input whose first two actual means vanish. Its third-row primitive must
agree there with its actual mean. The unmasked old third comparisons
at both \(1\) and \(b\) separate on 27 lifts by more than \(1/32\).

The apparent second-label collision on the other eight boxes cannot be
discarded just because it looks like \(z=b\). Instead, on
\(\mathcal F=0\), the shared identity
\(H_zN+3s(z-y)D=H_y\Omega(y)Q(z)\) gives
\(NC_R=H_y\Omega(y)Q(z)T_R\).
Multiply (6) by \(N\) and divide the **exact polynomial factor** \(z-b\),
legitimate for an actual non-old second clock. The necessary quotient is
\[
 E_* H_y\Omega(y)(z-a)(z-1)T_R-
          N D_*\bigl[4T_R+3(y-1)L_R\bigr]=0.
 \tag{7}
\]
Every one of the eight boxes separates (7) by more than \(12\).
No model-pivot nondegeneracy is assumed, and (7) is not obtained by
dividing an interval by the small clock difference.

Run the adjacent companion source
`sdirk16-nonsparse-linked-side-terminal-nonold-penultimate.py`
beside the shared `sdirk16-nonsparse-linked-one-old-penultimate.py`
provider. It uses the same refined sealed head, directed determinant
interpolation, complete signed Bernstein cover and linear-remainder
lifts. The result is a scoped written proof with exact arithmetic replay,
not a Lean certificate or a stage-count bound outside these hypotheses.

## The affine linked terminal rows cannot vanish together

Keep the real order-ten fixed-head six-site chart with nonzero defect
mean, no length-three pure mean kernel, and the usual physical
distinctness, feed and adjoint hypotheses. Here \(b=2a-1\), \(T\) is
old, the first live labels \(y,z\) are non-old with a nonzero second
strict coefficient, and the three old defect values and \(\gamma\)
are nonzero. Set aside \(a=5/3\), the complementary intersection.
This is a rank guard for the zero-mask analysis, not a clock-frame
exclusion. The proof does not use the mask inventory or penultimate
placement.

Use the [affine \(K,C,\gamma\)](SDIRK16-AFFINE-OLD-PAIR.md) and the
same five-row model \(R=R_T\) as above. For a model \(F\), let
\(F_F(i)=F(i)/K(i)\) at the three old clocks, interpolated quadratically.
Put \(U_F=(K F_F-F)/Q\), \(B_F=CU_F/\gamma-F_F\),
\(\nu=z-y-2\), and write \(B_F[y,z]\) for the polynomial divided
difference. Let \(d=((S-I)\mathbf V)_z\). The actual first calibration
gives \(V_y=\gamma Q(y)/C_y\ne0\), so \(d\ne0\) by the nonzero actual
tap. The actual corrected line has first two commutator reads
\(-V_y,-V_z+\nu d\). For a model whose input means vanish at both
rows, its first correction is \(V_y B_F(y)\), and its second is
\(Q(z)U_F(z)-V_z F_F(z)\). Using \(C_zV_z+d=\gamma Q(z)\) gives
\[
 (L_F,T_F)=\bigl(B_F[y,z],\,U_F(z)/\gamma+\nu B_F(y)\bigr),
 \qquad (z-y)L_F V_z+ T_F d=0 .
\]
The terminal supplies this row for \(F=R_T\).
The paid primitive of \(X\mathbf V\), with \(J_x=J(XK)\), has
means \(yV_y,zV_z+yd\). Its row on the same pair
\(((z-y)V_z,d)\) is
\[
 (L_X,H_X)=\bigl(p[y,z],\,y+U_{J_x}(z)/\gamma+\nu p(y)\bigr),
 \qquad p=X+B_{J_x}.
\]
If \(L_R=L_X=0\), the true nonzero \(d\) forces \(T_R=H_X=0\).

To rule that out write \(D=a^3-7a^2+10a-2\), \(S_2=a^2-4a+2\),
\(E_b=4a^3-24a^2+39a-17\), \(H=(a-3)(a-2)^2(a-1)^3\).
The affine entrance gives \(D\ne0\), \(K(a)=-S_2/2\),
\(K(b)=-S_2E_b/(2D)\) and \(\gamma=H/(3S_2D^2)\), so all
\(D,S_2,E_b,H\) are nonzero. Exact old interpolation gives
\[
 L_X=(3a-5)(y+z-2(a+1))/(4E_b).
\]
Set \(z=2(a+1)-y\). Then \(L_R=B_R'(a+1)\), and the checked
monomial basis formula is
\[
 (H/D)B'_R(a+1)=\sum_{j=0}^4[X^j]R_T\,v_j(a),
\]
with
\[
 \begin{split}
 v_0&=(a-3)^2(a^2-6a+7),\qquad
 v_1=(a-3)(a-2)(a^2-5a+5),\\
 v_2&=2(a-3)(a-2)^2(a-1),\qquad
 v_3=6(a-2)^2(a-1)^2,\quad v_4=24(a-1)^4.
 \end{split}
\]
The three polynomials at \(T=1,a,b\) have degree \(4,6,6\)
and complete real covers with \(2,4,4\) boxes. In these same
fibres the checked identity
\[
 2E_b H_X=(a+y-4)
 [(5-3a)y^2+(12a^2-26a+10)y-8a^3+12a^2+11a-15]
\]
gives one linear and two quadratic lifts each. All discriminants
and old divisors separate; all thirty lifted \(T_R\) values have
absolute lower bound greater than \(5/4\). Thus at least one
first component is nonzero. The single shared row
\[
 (L_X^2+L_R^2,\ L_XH_X+L_RT_R)
\]
is available with positive first component, without dividing by
an individual model row or reconstructing the strict tap.

Run `sdirk16-affine-linked-no-common-row-zero.py` adjacent to the
tracked `sdirk16-nonsparse-linked-one-old-penultimate.py`. The script
checks the basis identities in the rational function field and
uses the same refined sealed head and exact directed real covers.

## Finite affine linked zero-mask clocks with a non-old penultimate

**Result, not an exclusion.** Keep the real ordinary order-ten width-sixteen
causal fixed-head six-site chart with its true old/fresh representation,
feed, weighted adjoint, protected isolation, distinctness and nonzero-share
hypotheses, nonzero grouped quadratic-defect mean and no length-three pure
mean kernel. Use the affine old family \(1,a,b=2a-1\), no masks, an old
terminal \(T\), and two non-old first live clocks \(y,z\) with a nonzero
second strict coefficient. The penultimate is the third non-old clock \(w\).
With the regular guards \(K(1)K(a)K(b)\gamma\ne0\), these ordered clock
frames are finite, for every old terminal choice. Set aside \(a=5/3\) as
the complementary intersection (already handled by the complementary
zero-mask old-terminal result). No regular root cover, tap finiteness,
realizable frame, or wider chart exclusion is claimed.

Use the published affine \(K,C,\gamma\) and the actual corrected-line
model rows \(r_X=(L_X,H_X)\), \(r_R=(L_R,T_R)\) from the preceding common affine rank guard. Both annihilate
\(((z-y)V_z,d)\), where \(d=((S-I)\mathbf V)_z\ne0\).
Write \(f=(J-I)K\), so \(f+CK=\gamma Q\), \(Q=(X-1)(X-a)(X-b)\).
All derivatives and quotients in the formulas are polynomials in the
indicated clock, with the old-family coefficients held fixed. Let
\(\mathcal M\) be the sealed scalar functional, \(k=K(T)\),
\(Q_T=Q/(X-T)\), and \(\Omega\) the published scalar cardinal
quadratic built from \(\mathcal M(X^jQ)\), \(j=0,\ldots,3\).
In particular
\[
  u_y=-f(y)/C_y,\quad
  u_z\Omega(y)=u_y\Omega(z),\quad
  \Omega(y)\Omega(z)\ne0,\quad C_y\ne0.
\]

### Exact linear-second-clock projection

The actual normalized terminal input has model \(R_T\); the actual
normalized penultimate has model \(P=R_w+\eta V_T\), with the same
five model rows as in the published bank. Kill the first corrected
entry by taking their combination
\(G=B_R(y)P-B_P(y)R\) if \(B_R(y)\ne0\); otherwise take \(G=R\).
Its nonzero actual mean is supported on \(\{T,w\}\), and its whole
corrected line vanishes because \(V_y\ne0\). At the other two
unmasked old labels \(i\), \(V_i\ne0\) then forces \(G(i)=0\).
Thus \(G=Q_T H\), \(\deg H\le2\), and its old interpolant is
\(F_G=H(T)Q_T/k\). The zero first two actual means give
\(H(y)=u_y H(T)/k,\ H(z)=u_z H(T)/k\); \(H(T)=0\) would give
three distinct roots and make the actual mean zero. Normalize \(H(T)=1\).

Use the paid difference \(\Delta_T(F)=\mathcal M((X-T)(J-I)F)\).
It vanishes on every \(R_t\) and on \(V_T\) by the five model
rows, hence on \(G\). Set
\[
\begin{aligned}
 \rho(X)&=\frac{-f(X)/k-C(X)}{X-T},&
 H(X)&=1+(X-T)[\rho(y)/C_y+\theta(X-y)],\\
 D_*&=\Delta_T(XQ)-y\Delta_T(Q),&
 E_*&=C_y\Delta_T(Q_T)+\rho(y)\Delta_T(Q).
\end{aligned}
\]
The first quotient is exact by \(f(T)+kC(T)=0\); the second
formula follows from the first calibration. The paid primitive
condition is \(C_y D_*\theta+E_*=0\).
Put
\[
 A=f(y)D_*[X^2]\Omega-k\Omega(y)E_*,
 \qquad
 \Phi=\frac{k C_y\Omega(y)+f(y)\Omega(T)}{y-T}.
\]
The latter is an exact quadratic quotient with this **positive**
numerator. Multiply the second scalar calibration for \(H(z)\)
by \(C_yD_*\), and divide the exact polynomial factor \(z-y\).
The result is
\[
                      (z-T)A=D_*\Phi . \tag{1}
\]
In detail, for arbitrary \(\theta\), the left minus right of
(1) equals
\[
 D_*\frac{k C_y\Omega(y)H(z)+f(y)\Omega(z)}{z-y}
    -k\Omega(y)(z-T)(C_yD_*\theta+E_*).
\]
This is an exact symbolic identity checked in the replay.
No \(D_*\), \(A\), or small interval difference has been divided out.

Write \(k_2=[X^2]K,\ C_1=[X]C\), and define
\[
\begin{aligned}
 W&=D_*\bigl(\gamma Q_T(y)+C_y k_2(z-y)\bigr)+k(z-y)E_*,\\
 D'&=D_*\bigl(\gamma C_y Q_T[y,z]-\gamma C_1Q_T(y)
                    -C_y C_z k_2\bigr)-k C_z E_* .
\end{aligned}
\]
Here \(Q_T[y,z]\) is the polynomial divided difference.
The actual \(V_z=K(z)-kH(z)\), \(d=\gamma Q(z)-C_zV_z\)
and the paid \(\theta\)-equation give
\[
                 (W,D')=\frac{C_yD_*}{(z-T)(z-y)}
                                    ((z-y)V_z,d).
\]
Both relevant cross-multiplied identities, before setting
\(C_yD_*\theta+E_*=0\), are checked symbolically. This proves
\(L_XW+H_XD'=L_RW+T_RD'=0\) with no pivot assumption.

### Finite old parameters: three nonidentity tests per terminal

**Ordinary graph.** If \(D_*A\ne0\), put \(N=TA+D_*\Phi\) and
\(z=N/A\). Form the two univariate first-clock polynomials
\(P_X=A^2(L_XW+H_XD')|_{z=N/A}\) and
\(P_R=A^2(L_RW+T_RD')|_{z=N/A}\).
They have degree at most ten in \(y\). In fact \(A,N\) have
degree at most three (the leading \(y^4\) of \(A\) cancels),
\(W\) has bidegrees at most \((2,1)\) in \((y,z)\), and
\(D'\) has bidegrees at most \((1,1)\). The latter cancellations
use \([X^3]f=k_2/3\), \(\gamma=(C_1+1/3)k_2\) and
\([y^2]\rho=-k_2/(3k)\), and are likewise checked in the
rational identity guard. Thus \(AW|_{z=N/A}\) has degree
at most five, \(AD'|_{z=N/A}\) at most four; the multiplied
first row components have degree at most four and the
second components at most six. This is a structural degree
cutoff, not dropping an interval coefficient which contains zero.

**\(D_*=0\)** (including \(D_*=A=0\)). The actual \(E_*=0\).
The published \(\Delta_T(Q),\Delta_T(XQ)\) common-zero check
rules out both zero and does not use a mask. Consequently here
\(d_1=\Delta_T(Q)\ne0\) and the sole possible first clock is
\(y=d_2/d_1\), \(d_2=\Delta_T(XQ)\). Its necessary condition is
the homogeneous quadratic evaluation
\(E_D=d_1^2 E_*(d_2/d_1)=0\), represented without division.

**\(D_*\ne0,\ A=0\).** Equation (1) forces \(A(y)=\Phi(y)=0\).
Both are exact polynomials of degrees at most three and two.

For each \(T=1,a,b\), take the padded degree-\((10,10)\)
Sylvester determinant of \((P_X,P_R)\), the rational
function \(E_D\), and the padded degree-\((3,2)\)
determinant of \((A,\Phi)\), respectively. All are rational
functions in \(a\) over the exact sealed coefficient field.
The only denominators are old-family/model denominators and \(k\),
already guarded. No specialized leading coefficient is inverted
in any necessary resultant. At exact \(a=0\) all three samples
of the first determinant, \(E_D\), and the last determinant
separate in the sealed head's directed enclosure. They
are therefore nonzero functions: actual \(a\)'s in the three
branches belong to finite sets. This is only the old-parameter
step, not yet clock finiteness.

### Fixed-a guards: no vanishing first- or second-clock fibre

**Ordinary graph first-clock rows.** It suffices that \(P_X\)
is not identically zero for any eligible \(a\). Here write
\(Y=y-T\), \(Z=z-T\), \(c=C(T)\), \(s=C_1\),
\(\ell=K'(T)\), \(q=Q_T(T)\); let \(f_i,\omega_i\) denote
the coefficients of \(f(T+Y),\Omega(T+Y)\).
Set \(d_0=\Delta_T(Q_T)\), \(e=d_2-Td_1\),
\(m=f_3e-ksd_0\). The exact high coefficients are
\[
 \begin{aligned}
 A_3&=m\omega_2+f_3\omega_1d_1,&
 \Phi_2&=ks\omega_2+f_3\omega_0,\\
 \delta_0&=mc-s(c\ell-\gamma q)d_1,&
 \delta_1&=ms+(sf_2-cf_3)d_1 .
 \end{aligned}
\]
The last two are the \(Y,YZ\) coefficients of \(D'\).
Thus the \(Y^4\) coefficient of the homogenized \(D'\) is
\[
                  D_4=\delta_0 A_3-\delta_1d_1\Phi_2 .
\]
The \(Y^{10}\) coefficient of \(P_X\) is
\(-[X^2](X+B_{J(XK)})\,A_3D_4\): the other row product has
degree at most nine, and \(AH_X\) after substitution has
leading term \(-[X^2](X+B_{J(XK)})A_3Y^6\).
The displayed head curvature is nonzero away from the
complementary intersection. Symbolic construction of
\(A_3,D_4\), clearing the old scales and dividing only
exact factors in the already guarded old-family polynomials,
gives degrees \((11,21),(10,20),(13,23)\) for the three \(T\)'s.
The complete real covers have respectively
\((5,11),(4,10),(7,11)\) boxes. At each of these 48 boxes
an exact first-clock sample of \(P_X\) separates, so even
there \(P_X\) is a nonzero polynomial. Every eligible
ordinary fixed-\(a\) fibre has finitely many \(y\)'s,
and \(z=N/A\) is unique.

**\(D_*=0\) or \(D_*\ne0,A=0\): first-clock finiteness.**
The first case has the unique \(y=d_2/d_1\).
In the second case \(\Phi\) is nonzero on a physical
exceptional fibre. Indeed if \(\Phi\equiv0\) then
\(kC\Omega+f\Omega(T)\equiv0\) and \(\Omega(T)\ne0\).
The whole second-calibration polynomial for the actual
\(H\) is zero when \(A(y)=\Phi(y)=0\) and \(D_*\ne0\), by
the same exact identity proving (1). Hence \(H=\Omega/\Omega(T)\).
This gives \(f+kCH=0\). The affine \(C\) is nonconstant
because \(f\) has degree three. Its unique zero is an old
label \(i\) by \(f+CK=\gamma Q\); this would give
\(kH=K-\gamma(Q/(X-i))/C_1\). If \(i=T\), this contradicts
\(H(T)=1\). For \(i\ne T\) it fails the already published
twenty evaluations of \(\Delta_T\) on exactly this proposed
model times \(Q_T\) (affine terminal-mask first-calibration
degree-drop test in `SDIRK16-MASKED-ONE-TWO-NEW-STARTS.md`).
This reuse is scalar only: the present \(H\) is the actual
zero-corrected endpoint combination and satisfies the
same paid primitive row without a terminal mask.
Thus \(\Phi\) gives at most two \(y\)'s in this case.

**Shared second-clock finiteness, in all regular branches.**
For any eligible fixed \(a,y,T\), define the cardinal reads
\[
 N_0=C_y\Omega(y)K(z)+f(y)\Omega(z),\qquad
 D_0=\frac{C_y\Omega(y)f(z)-f(y)C_z\Omega(z)}{z-y}.
\]
The quotient is exact, both have degree at most two in \(z\),
and \(N_0(y)=\gamma Q(y)\Omega(y)\ne0\). Also
\(C_zN_0+(z-y)D_0=C_y\Omega(y)\gamma Q(z)\).
Both \(E_X=L_XN_0+H_XD_0\) and \(E_R=L_RN_0+T_RD_0\)
are paid cubic-or-lower necessary equations in \(z\).
If both were zero polynomials, eliminating \(D_0\) using
\(N_0\ne0\) gives \(L_XT_R-H_XL_R\equiv0\).

Write \(B=B_R,\ u=U_{J(XK)}/\gamma,\ U=U_R/\gamma\)
and \(\Theta=B'(a+1)\). If \(\Theta=0\),
\(L_R=(B_2/p_2)L_X\) and \(B-(B_2/p_2)p\) is constant.
After cancelling \(L_X\), the \(z\)-slope of
\(p_2T_R-B_2H_X\) must vanish. It is the \(y\)-independent
\(p_2(U_1+B_0)-B_2(u_1+p_0)\).
This separates by more than \(1/32\) in the same \(2+4+4\)
centre-derivative boxes of the preceding rank guard.

If \(\Theta\ne0\), set \(z_0=2(a+1)-y\). Here \(L_X=0\)
and \(L_R=\Theta\), so \(H_X(z_0)=0\).
Cancelling \(z-z_0\) in \(E_X\equiv0\) makes \(D_0\)
proportional to \(N_0\); if \(H_X\) is the zero polynomial,
\(E_X\equiv0\) instead directly contradicts \(N_0\ne0\).
The cubic identity now makes \(N_0\) a quadratic factor of
\(Q\), since the other factor is affine. Let its distinct
old roots be \(j,k\), and \(i\) the remaining old clock.
The first read at \(j\) forces \(\Omega(j)\ne0\); the two
reads give \(K(j)\Omega(k)-K(k)\Omega(j)=0\).
These ratio polynomials, scaled by \(2D\) and deflated
only by guarded old factors, have degrees \(5,8,7\)
and complete real covers of \(5,6,5\) boxes.

Set \(\zeta=[X^2](\Omega(j)K-K(j)\Omega)\).
The polynomial inside the coefficient has roots \(j,k\),
so equals \(\zeta(X-j)(X-k)\), also when it is zero. By
\(f+CK=\gamma Q\),
\[
 \Omega(j)f(Y)+K(j)C(Y)\Omega(Y)
   =(Y-j)(Y-k)\bigl(\gamma\Omega(j)(Y-i)-\zeta C(Y)\bigr).
\]
The left side vanishes at \(Y=y\) by \(N_0(j)=0\).
Both first-clock differences \(y-j,y-k\) are nonzero.
The remaining affine equation has slope
\(\gamma\Omega(j)-\zeta C_1\) with absolute value \(>2^{-14}\)
on all 16 ratio boxes. At its unique possible \(y\),
the required \(H_X(2(a+1)-y)=0\) separates by more than
\(1/64\) on every box.

This proves the \(z\)-fibre guard without any penultimate
model or mask assumption. The prior replay checked only
the two exceptional branches via 58 branch-specific
determinants; the shared guard replaces those checks.
Every eligible fixed \(a,y,T\) has at most three candidate
second clocks from these rows, including the \(A=D_*=0\)
branch. This is a finiteness result, not a frame exclusion.

| Actual branch | Finite \(a\) witness | Fixed \(a\): finite \(y\) | Fixed \(a,y\): finite \(z\) |
| --- | --- | --- | --- |
| \(D_*A\ne0\) | \(\operatorname{Res}_y(P_X,P_R)\) | Nonzero \(P_X\), including the 48 leading-drop boxes | Unique \(z=N/A\) |
| \(D_*=0\), including \(A=0\) | \(E_D=0\) | Unique \(y=d_2/d_1\), since \(d_1\ne0\) | At least one nonzero cubic-or-lower row \(E_X,E_R\), by the shared cardinal guard |
| \(D_*\ne0,\ A=0\) | \(\operatorname{Res}_y(A,\Phi)\) | Nonzero \(\Phi\), using the paid first-calibration degree-drop guard | Same shared cardinal guard |

Finally each \(a,y,z\) fixes \(w\) uniquely by scalar
precision, dividing \(\mathcal M(XQ(X-y)(X-z))\)
by \(\mathcal M(Q(X-y)(X-z))=D_w\ne0\).
This yields finite ordered clock frames, not finite taps.

Run `sdirk16-affine-linked-nonold-penultimate-finite.py` adjacent
to the shared `sdirk16-nonsparse-linked-one-old-penultimate.py`. It checks the scalar and leading-coefficient identities symbolically.
Within the same directed enclosure of the sealed bank, it cross-checks
both paid-row substitutions against the original scalar calibration,
then records the nonidentity samples, 48 first-clock boxes, and the
shared fixed-second-clock guard separately. It does
not isolate the roots of the high-degree finite-a determinant.

## The affine linked zero-mask non-old penultimate: a shorter physical projection

Keep the regular real ordinary order-ten fixed-head six-site chart,
with nonzero grouped defect mean, no length-three pure mean kernel,
and the established physical feed, isolation, adjoint, distinctness
and share hypotheses. There are no masks, the old clocks are
\(1,a,b=2a-1\), the old terminal is \(T\), and the second strict tap
is nonzero. Retain the regular old defect and affine denominators;
in particular the intersection \(a=5/3\) is not part of this result.
The penultimate is the third non-old clock \(w\).

The six legal live orders are \(y,z,i,j,w,T\), one for each
\(T\in\{1,a,b\}\) and \(i\) among the two other old clocks; \(j\)
is the remaining old clock. The two non-old starts follow
from the established entrance theorem. No order here has a
non-old physical third clock.

### The forbidden terminal interpolation

Write \(R=R_T,\ k=K(T),\ f=(J-I)K,\ Q_T=Q/(X-T)\), and set
\[
 s=C_y\Omega(y),\qquad \sigma=-f(y)/s,\qquad
 N_T=s k+f(y)\Omega(T),\qquad \Phi=N_T/(y-T).
\]
These use the actual first calibration and the degree-two cardinal
polynomial \(\Omega\); the three non-old means satisfy
\(u_x=\sigma\Omega(x)\). Both \(s\) and \(\sigma\) are nonzero.
The quotient in \(\Phi\) is exact since \(f(T)=-C(T)k\).

In an actual frame \(N_T\ne0\). Otherwise the degree-four paid model
\(F=\sigma Q_T\Omega\) has the old interpolant \(F_F=Q_T\).
The actual old-null input \(EF-\mathbf g\,EF_F\) has mean
\(\mathcal E(F)=EF-\mathbf u\,EF_F\), zero at all three non-old
sites and at the other old sites. Its value at \(T\) is
\(Q_T(T)(k-u_T)\ne0\) because \(T\) is unmasked.
The bijective old-null mean map makes this physical input a
nonzero multiple of the normalized terminal input. In particular
\(F\) must be the same multiple of \(R_T\). On the other hand its
literal-corrected line is zero, which at the first site with zero
mean reads \(V_y B_F(y)=0\). This forces \(B_{R_T}(y)=0\), contrary
to the independent two-old-evaluation guard for a zero-mask
terminal. Thus \(\Phi(y)\ne0\) at every actual frame. No such
guard is assumed on a merely projected candidate.

### One affine endpoint row, with no high-degree expansion

Use the genuine two-endpoint combination \(G=Q_T H\) with its
corrected line zero and \(H(T)=1\), from the finite-frame theorem.
The first two actual zero means determine \(H(y),H(z)\), so exact
quadratic interpolation gives
\[
 kH(X)=\sigma\Omega(X)
       +\frac{k-\sigma\Omega(T)}{(T-y)(T-z)}(X-y)(X-z).
\]
Let \(m_\ell=\Delta_T(X^\ell Q_T)\) for \(\ell=0,1,2\), and
\(L=\Delta_T(Q_T\Omega)\). After clearing the true non-old
divisors, the paid \(\Delta_T(G)=0\) becomes \(G_0+zG_1=0\), where
\[
 \begin{aligned}
 G_0&=\Phi(m_2-y m_1)+T f(y)L,\\
 G_1&=\Phi(y m_0-m_1)-f(y)L .
 \end{aligned}
\]
Both entries are at most cubic in \(y\). With the previous
\(D_*=\Delta_T(XQ)-y\Delta_T(Q)\) and \(A\) this is exactly
\(G_1=-A,\ G_0+T G_1=D_*\Phi\). Thus \(A=0\) if and only if
\(D_*=0\) on an actual frame, using \(z\ne T\) and the proved
\(\Phi(y)\ne0\). This rules out the earlier exceptional
\(D_*\ne0,\ A=0\) branch without a root cover.

### Which old third row is paid

For the actual \(i\) in the live order, the earlier physical
adjacent swap excludes \(S_{iz}=0\). The paid receipt (16) with
the actual terminal \(R_T\) gives
\[
 (A_i,B_i)=\frac{B_{R_T}(y)S_{iz}}{1-u_i/K(i)}
             \big((z-y)V_z,\delta\big),
 \qquad \delta=((S-I)\mathbf V)_z\ne0 .
\]
Hence \(B_i\ne0\) and \(r=A_i/B_i\) even if \(V_z=0\).
The two paid early equations are
\(X=L_X A_i+H_XB_i=0,\ R'=L_R A_i+T_RB_i=0\);
both are affine in \(\nu=z-y-2\). At least one fitted slope is
nonzero by the already checked 60-cut joint-linear guard.
The old fourth clock is not interchanged with the actual third.

For a smaller polynomial dispatch keep \(X\) and replace \(R'\)
by \(p_2 R'-B_2 X\), where \(p_2=[X^2]p_X\ne0\) and
\(B_2=[X^2]B_{R_T}\). The remaining first component is
\(p_2B'_R(a+1)\) and \(p_2B_R-B_2p_X\) is affine. Thus the
lowered affine row has first-clock coefficient degrees at most
\((3,3)\) (intercept, slope) instead of \((4,4)\).
Together with the endpoint row of degrees \((4,3)\), its
two-by-two minors with the endpoint and X rows have
first-clock degree at most seven. These are necessary tests
on the ordinary graph, not a cover of its roots.

### The paid singular branch is empty

If \(D_*=0\), the actual normalization also gives \(E_*=0\).
The shared non-common-zero proof gives \(d_1=\Delta_T(Q)\ne0\);
hence \(y=\Delta_T(XQ)/d_1\). The shared cleared
\(\operatorname{primitive\_pivot\_polys}\) are exactly the
homogeneous \(E_*\) evaluations, without any use of a mask.
They have full real covers \(7+6+5\) in the three terminal roles.
Lift the exact first clock and, for both possible actual old
third clocks, test the determinant of the two affine comparisons
\(L_X A_i+H_X B_i,\ L_R A_i+T_R B_i\).
A real second clock would put both rows in the kernel of
\((1,\nu)\), regardless of their degrees. All 36 determinants
separate by more than \(2^{10}\). The replay checks the guarded
old scales and exact degree identities. It uses neither the
masked first-row equation nor a second-clock lift.

Consequently every remaining actual frame is in \(D_*A\ne0\).

### The centre-derivative fibres are empty too

Now put \(\Theta=B'_{R_T}(a+1)\). At its exact zero the first
components of \(p_2 r_R-B_2 r_X\) cancel because
\(p_1=-2(a+1)p_2\) and \(B_1=-2(a+1)B_2\).
The linked input \(\delta\ne0\) therefore forces the second
component to vanish. Write \(U_R/\gamma=u_0+u_1X\) and
\(U_{J(XK)}/\gamma=v_0+v_1X\). The polynomial
\(p_2B_R-B_2p_X\) is constant on this exact fibre; call it
\(c=p_2B_0-B_2p_0\). Thus
\[
 z=\frac{-p_2u_0+B_2v_0+2c+(B_2+c)y}{p_2u_1-B_2v_1+c}.
\]
The denominator is the already guarded centre slope (absolute
margin \(>1/32\), also checked here). Insert this affine \(z\)
in \(G_0+zG_1=0\) and lift its quartic in \(y\).
The known complete \(\Theta\) covers \(2+4+4\) give
\(6+14+12\) first-clock boxes. All 32 fail the actual
\(E_X=L_XN_0+H_XD_0\) comparison by more than \(2^{-16}\).
Here \(D_0\) is evaluated as its exact polynomial quotient,
so no lifted near-collision is removed.
The test needs no actual-third choice and no second tap value
other than the linked \(\delta\ne0\) already assumed.

Thus the remaining ordinary branches have \(D_*A\Theta\ne0\),
and \(\Phi(y)\ne0\) by the actual decoder argument.

### The first-three right prefix cannot lose rank

Consider the first three actually live rows of
\((\mathbf V,X\mathbf V,EQ)\). The same three-input space is
spanned by \(\mathbf V,\mathcal E((X-y)K),\mathcal E(f)\),
since \(\mathcal E(f)=\gamma EQ-C\mathbf V\).
The first two rows have rank two: \(V_y\ne0\), the last two
inputs vanish first, and the \(f\) input has second read
\(\delta\ne0\). Their null model is
\[
       F=(X-y)K-rf,\qquad r=(z-y)V_z/\delta.
\]
If the first-three prefix were singular, \(\mathcal E(F)\)
would also vanish at the actual old third label \(i\). This
unmasked old read is \((K_i-u_i)(i-y+rC_i)\), so \(C_i\ne0\)
and \(r=-(i-y)/C_i\).

The scaled model \(H=\mu(C_i(X-y)K+(i-y)f)\) is a paid
strict primitive of a length-three input. Its actual mean
vanishes at all four sites \(y,z,i,j\) by strict causality,
so is supported only at \(w,T\). The bank pays
\(\Delta_T(H)=q^\mathsf T(X-T)(S-I)\mathbf h=0\):
the strict primitive of \(\mathbf h\) can only reach \(T\).
Moreover its old residual is on the actual pure line.
At the two unmasked old labels with zero mean this gives
\(R_T(j)H(i)-R_T(i)H(j)=0\), including if the pure
coefficient is zero. No old model value is inverted.

Write \(\ell(p)=R_T(j)p(i)-R_T(i)p(j)\); put
\(g_n=\mu(XK_n), f_n=\mu K_n, h_n=\mu f_n\).
Up to the common nonzero scale \(2D c_s\), the two tests are
the affine equations on
\[
 A_n-yB_n,\qquad
 A_n=C_n(i)g_n+c_s i h_n,\qquad
 B_n=C_n(i)f_n+c_s h_n .
\]
Their \(2\times2\) determinant in the intercepts and slopes
is a polynomial in the old parameter. It has the exact
factor \(C_n(i)\): in the alternating expansion the
\(h_n,h_n\) term cancels, and each other term has that
factor. The physical \(C_i\ne0\) just proved licenses its
removal. The next exact factor is
\((a-1)^4(a-2)^2(a-3)\), times \(D\) for
\((T,i)=(1,b),(a,b)\), or \(S_2\) for \((a,1),(b,1)\).
These are existing forbidden old scales.

| \(T,i\) | \(1,a\) | \(1,b\) | \(a,1\) | \(a,b\) | \(b,1\) | \(b,a\) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Reduced old degree | 12 | 9 | 9 | 9 | 9 | 12 |
| Complete old boxes | 8 | 5 | 5 | 5 | 7 | 8 |

At every one of the 38 boxes, independently check both affine
slopes: at least one separates. Only a separated slope is used
to compute \(y\). The test then uses the actual third receipt,
which with this \(r\) would give
\(C_i A_i+(i-y) B_i=0\). All 38 values separate by more than
\(2^{-9}\), without a second-clock lift or discarding a near-old
collision. Thus the first-three right prefix is invertible on
every actual frame in this chart.

This clarifies what a regular scalar survivor would still need
to realize a tableau. With the explicit decoder and first-three
rank guards checked on that candidate, the earlier conditional
five-row construction extends to \(w\) penultimate: its
normalized endpoint polynomial has
\(H-\sigma\Omega/k=(k-\sigma\Omega(T))(X-y)(X-z)/
[k(T-y)(T-z)]\), so the coefficient of the penultimate mean is
nonzero. Its paid endpoint moments give \(R_w+\eta V_T\), and
the last two distinct clocks \(w,T\) again solve the two left
rows. No such scalar survivor is exhibited here; necessity of
the rank guard for actual frames does not allow omitting its
check on a candidate provided for reconstruction.

### The shortened third row has nonzero slope

Keep exactly the six roles and hypotheses above. Write \(U_R,U_X\)
for the two primitive model polynomials **after division by \(\gamma\)**,
and \(p=p_X\), \(B=B_{R_T}\). In \(\nu=z-y-2\) the shortened row
is \(J_0(y)+\nu\,B_i\mathscr S(y)=0\), with
\[
 \begin{aligned}
 \mathscr S(y)&=p_2(U_{R,1}+B(y))-B_2(U_{X,1}+p(y)),\\
 J_0(y)&=p_2\Theta A_i+
       [p_2U_R(y+2)-B_2(y+U_X(y+2))]B_i .
 \end{aligned}
\]
Here \(B_i\ne0\) by the actual third receipt, including when \(V_z=0\).
The shared affine identity (19) in
[the paid third comparison](SDIRK16-MASKED-ONE-TWO-NEW-STARTS.md#linear-elimination-in-the-second-clock)
gives
\[
  (4eH/D)\mathscr S(y)=N(y+a-4)+H\ell_R,\quad
  N=(3a-5)V_R,\quad V_R=H\Theta/D,\quad
  \ell_R=\sum_{j=0}^4 j![X^j]R_T ,
\]
where \(e=E_b\), \(H=(a-3)(a-2)^2(a-1)^3\). The preceding
\(\Theta\) guard makes \(N\ne0\). Hence a zero slope would force
\(y=Y/N\) with \(Y=(4-a)N-H\ell_R\). It would also make the
intercept \(J_0(y)\) zero: the actual second clock still has to
satisfy the shortened row.

The replay uses the same old interpolation and primitive quotient
as (19). In detail put \(K_n=2DK\),
\(f_n=(J-I)K_n\), \(g_n=(J-I)(XK_n)\), \(h_n=(J-I)f_n\),
\(\widetilde B=(2He/D)B\), and \(\widetilde p=4ep\).
The two exact receipt numerators are
\[
 \begin{split}
 A_i^\#&=\widetilde B(y)(g_n(i)-yf_n(i))-H R_T(i)\widetilde p(y),\\
 B_i^\#&=\widetilde B(y)h_n(i)-H R_T(i)(4e-\widetilde p(y)).
 \end{split}
\]
They are \(4He\) times the actual entries. At \(i=b\), both
formal numerators divide by the guarded \(e\), as checked before
specializing \(R_T\); use the divided pair there. Multiply the row
coefficients by \(4eH/D\). The first coefficient becomes \(N\), and
the second intercept numerator \(T_0^\#(y)\) follows from the
displayed model expression for \(J_0\). The cubic
\(N A_i^\#+T_0^\# B_i^\#\) is therefore a nonzero scale of the
intercept. Insert \(Y/N\), clear \(N^3\), and divide the exact old
factor \((a-1)^6(a-2)^4(a-3)^2\). No root of an additional old
polynomial is removed.

| \(T,i\) | \(1,a\) | \(1,b\) | \(a,1\) | \(a,b\) | \(b,1\) | \(b,a\) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Reduced old degree | 25 | 22 | 31 | 32 | 31 | 35 |
| Complete real old boxes | 13 | 12 | 15 | 14 | 13 | 17 |

All model and slope divisors separate on every box. Lift just \(y\),
not \(z\). If \(x_0+x_1\nu=0\) is the actual X-row comparison on
the third receipt, the actual endpoint equation is
\(e_0+A\nu=0\), where \(e_0=(y+2-T)A-D_*\Phi\).
Thus \(x_0 A-x_1 e_0\) must vanish even if \(x_1=0\). All 84 such
determinants separate by more than \(2^{-29}\). No clock-overlap
filter or second-clock pivot is used.

In the remaining ordinary chart \(B_i\mathscr S(y)\ne0\), so this
one degree-\((3,3)\) row now determines the second clock by
\[
                     z=y+2-\frac{J_0(y)}{B_i\mathscr S(y)}.
\]
This is one shared rational graph for all six guarded roles, not
an exclusion of the ordinary graph.

### The terminal model does not vanish at the actual old third

Keep the same six regular orders. If \(R_T(i)=0\), the actual
receipt (16) reduces to
\[
 (A_i,B_i)=\beta\,(g_i-yf_i,h_i),\qquad
 \beta=B_{R_T}(y)\ne0,\qquad
 g_i=\mu(XK)(i),\quad f_i=\mu K(i),\quad h_i=\mu^2K(i),
\]
where \(\mu=J-I\). This removes one common factor from the two
paid rows, without changing the physical third label or setting
the second response to zero. A physical frame would have
\(h_i\ne0\) by its \(B_i\ne0\) receipt.

Write \(x_0+x_1\nu\) for the actual \(X\) row and
\(j_0+j_1\nu\) for the lowered row after using the pair
\((g_i-yf_i,h_i)\). The \(x_j\) have degree at most two in \(y\);
the \(j_j\) have degree at most one, since their first intercept
coefficient is constant and \(\mathscr S\) is affine. Consequently
\[
 x_1j_0-x_0j_1=0
\]
is a cubic first-clock equation on the exact \(R_T(i)=0\) fibre.
The second comparison is the same genuine endpoint equation:
\(Aj_0-e_0j_1=0\), with \(e_0=(y+2-T)A-D_*\Phi\).
Neither comparison inverts the first-clock slope or reconstructs
the second clock.

The sealed terminal model is quadratic in \(T\), with degree-four
coefficient polynomials in its read variable. Substitute the
literal \(T,i\) in both positions and cover the old-parameter
roots of \(R_T(i)\) first. All old divisors and \(h_i\) separate.
The cubic leading coefficient separates on every old box.

| \(T,i\) | \(1,a\) | \(1,b\) | \(a,1\) | \(a,b\) | \(b,1\) | \(b,a\) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Old degree and complete real boxes | 4 | 4 | 2 | 6 | 2 | 6 |
| Complete cubic first-clock boxes | 8 | 10 | 2 | 14 | 6 | 14 |

All 54 boxes fail the direct endpoint comparison by more than
\(2^{-34}\), with no small clock-overlap filter. Thus \(R_T(i)\ne0\)
is available as an old-parameter guard for the actual ordinary
projection in these same six roles. This does not cover their
remaining regular fibres.

Run `sdirk16-affine-linked-nonold-penultimate-finite.py --small-fibres`.
This reuses one sealed head and the existing exact cover, centre
coefficients and symbolic normalizations. The default and
`--old-terminal-fibres` replays are unchanged.

## Terminal \(1\), actual third \(b\), non-old penultimate

**Result.** Keep the preceding real ordinary order-ten, regular
affine linked zero-mask fixed-head width-sixteen chart and all of
its actual feed, isolation, share, adjoint, and mean hypotheses.
In the literal live order \(y,z,b,a,w,1\), with \(w\) the
non-old penultimate, no frame exists. This is only one of the six
non-old-penultimate roles, not a new unrestricted stage bound.

### First-clock equations that use the actual third

Use the preceding endpoint equation \(e_0+A\nu=0\), where
\(\nu=z-y-2\) and \(e_0=(y+2-T)A-D_*\Phi\).
For the actual \(i=b\), use its paid pair \((A_i,B_i)\) and the
actual terminal model \(R=R_1\). In particular the old third tap
is nonzero and \(B_i\ne0\); no comparison at the fourth clock
is substituted for this receipt. The earlier small-fibre result
gives \(D_*A\ne0\). The two projected necessities are:

* \(W\) is the minor of the actual early X row and the lowered
  row from \(p_2r_R-B_2r_X\); their \(\nu\)-coefficient degrees
  in \(y\) give pad seven.
* \(E\) compares the actual third receipt to the endpoint pair
  \((W_{\rm ep},D'_{\rm ep})\) of the finite-frame proof above,
  at \(z=T+D_*\Phi/A\). That pair is proportional to
  \(((z-y)V_z,\delta)\), so \(A_iD'_{\rm ep}-B_iW_{\rm ep}=0\).
  These endpoint entries have bidegrees \((2,1),(1,1)\); after
  homogenizing their substitution this equation also has pad
  seven. This comparison uses a physical primitive, not another
  scalar interpolation constraint.

Keep two further necessary equations \(P_J,P_X\), the minors of
the lowered and X rows with \(e_0+A\nu\). All four equations
are used only as necessary conditions. They do not invert an
actual first-clock slope or a second-clock quadratic.

### Polynomial normalizations and their sizes

Use the published \(e=E_b\), \(H=(a-3)(a-2)^2(a-1)^3\),
\(h=3a-5\), \(K_n=2DK\), \(C_n=c_s C\),
\(c_s=3DS_2\), and \(f_n=\mu K_n\), with
\(c_s f_n+C_nK_n=2H Q\). Write \(k_n=K_n(1)=D\),
\(q=C_{n,1}\), and \(Q_T=(X-a)(X-b)\).
Here \(U_R\) again denotes the raw primitive quotient. The model
and its primitive use the same normalized polynomials as the short-slope proof:
\[
 \widetilde B_R=(2He/D)B_R,\quad
 \widetilde U_R=(2He/D)(U_R/\gamma),\quad
 p_n=4ep_X,\quad u_n=4e\,U_{J(XK)}/\gamma .
\]
The actual receipts have the polynomial numerators
\[
 (a_b,b_b)=4H(A_i,B_i).
\]
These are the previous \(4He\)-scaled receipts divided by the
exact \(e\) factor at \(i=b\). They have y-pads \(3,2\) and
old-degree caps \(10,10\). In the \(4e\) and \(2He/D\) scales
let \(X_0,X_1\) denote the X-row intercept and slope on
\((a_b,b_b)\); let \(J_0,J_1\) denote the corresponding
coefficients of \((h r_R^{(n)}-\widetilde B_{R,2}r_X^{(n)})/(2e)\).
The previous exact normalization makes both \(J_j\) polynomial.
The replay uses \(W=(J_0X_1-J_1X_0)/h\); it is polynomial since
the undivided minor is \(h/(2e)\) times the terminal/X minor, and
\(h,e\) are coprime. Use two independent formal receipt coordinates in this argument:
the quotient remains quadratic in them with polynomial multipliers.
This division never uses a physical frame at the complementary intersection.

Let \(\widehat A=2c_s A\), \(\phi=2c_s\Phi\),
\(Z=\widehat A+D_*\phi\), and \(\widehat e_0=2c_s e_0\).
The implementation uses the exact first-clock formulas
\[
 \phi=\frac{C_n(y)\Omega(y)+3S_2 f_n(y)\Omega(1)}{y-1},\qquad
 \widehat A=3S_2f_n(y)\Delta_1(Q_T\Omega)-\phi(y m_0-m_1),
 \quad m_j=\Delta_1(X^j Q_T).
\]
The scale of \(W_{\rm ep}\) is \(2D c_s\), and that of
\(D'_{\rm ep}\) is \(2D c_s^2\). Write the two thus scaled
coefficients after substitution, multiplied by \(\widehat A\),
as \(\widehat W,\widehat D\). In their formulas
\(E_n=c_s D E_*\), explicitly
\[
 E_n=D C_n(y)m_0+\Delta_1(Q)
               \frac{-c_s f_n(y)-D C_n(y)}{y-1}.
\]
The final implemented forms are
\[
 E=a_b\widehat D/(D S_2)-3b_b\widehat W,\qquad
 P_J=J_0\widehat A-J_1\widehat e_0,\quad
 P_X=X_0\widehat A-X_1\widehat e_0 .
\]

For the exact division in \(E\), before substituting \(z\)
call the \(2D c_s^2\)-scaled expression \(D_n'(y,z)\).
At \(D=0\), \(E_n=0\),
\(K_{n,2}=-2h\), \(C_n=-H(X-b)/h\), and substitution in its
formula gives zero: the bracket reduces to
\(Q_T[y,z]-(y-a)-(z-b)=0\).
At \(S_2=0\), \(C_n=q(X-1)\), \(K_n=K_{n,2}Q_T\), and
\(D=K_{n,2}Q_T(1)\). Hence
\[
 D_n'(y,z)=-Dq^2[D_*+(z-1)(y m_0-m_1)] \pmod {S_2}.
\]
This is zero after homogeneous substitution because
\(\widehat A=-\phi(y m_0-m_1)\) and \(Z-\widehat A=D_*\phi\).
Thus \(\widehat D\) divides by both coprime factors \(D,S_2\).

The model numerators \(\widetilde B_R,\widetilde U_R\) have
old degree at most six (checked formally over the five
coefficients of \(R\)). Therefore the \(e\)-divided
terminal/X minor has old cap \(16+13-3=26\). For the endpoint
substitution, the moments \(m_j\) and \(D_*\) have old cap
two, \(\Omega\) cap four, \(\Delta_1(Q_T\Omega)\) cap six,
\(\phi\) cap nine, and \(\widehat A,Z,\widehat e_0\) cap
eleven. With \(E_n\) of old cap ten, the displayed scaled
endpoint formulas give \(\widehat W,\widehat D\) caps 21,26.
After the exact division this gives \(E\) cap 31.
The four y-pads are \(7,7,7,8\), and old caps \(26,31,27,24\),
respectively. The padded outer cap of \(\operatorname{Res}_y(W,E)\)
is \(7(26+31)=399\).

### Three exact factors, using one local counting rule

Use the universal graph-resultant factor rule on the pair of
binary receipt forms \(a_b,b_b\) of pads \(3,2\). The normalized
\(W\) is quadratic in this pair and \(E\) linear, with compatible
homogeneous multiplier degrees. Hence the squared receipt norm
\(\operatorname{Res}_y(a_b,b_b)^2\) divides the outer resultant
before any specialization of moments.

**Mixed-depth local resultant bound.** At a uniformizer \(t\),
choose integral centres \(c_j\) with distinct finite residues.
Let \(F,G\) have positive pads \(f,g\). At centre \(j\), suppose
the forms belong to products of \((t^s,y-c_j)\) with depth
lists \(S_j,T_j\), respectively (repetitions count). If
\(\sum_j|S_j|\le f,\ \sum_j|T_j|\le g\), then
\[
 v_t\operatorname{Res}(F,G)\ \ge\ \sum_j\sum_{s\in S_j,\;r\in T_j}\min(s,r).
\]
Split the binary forms into primitive linear factors over a valued
algebraic closure and write their content valuations as \(C,D\).
Substitution at \(c_j\) with scale of valuation \(\ell\) gives
\(C+\sum_i\min(\ell,\rho_i)\ge\sum_{s\in S_j}\min(\ell,s)\),
where \(\rho_i=v_t(r_i-c_j)>0\) are root distances in that residue
class; roots elsewhere, including infinity, contribute zero.
Use the analogous bound for \(G\) with distances \(\sigma_k\).
Within the class each cross-root determinant has valuation at
least \(\min(\rho_i,\sigma_k)\). Sum the \(F\) bound at each
\(\sigma_k\), then the \(G\) bound at each prescribed depth \(s\).
The class contributes its stated sum less
\((\#\{\sigma_k\})C+|S_j|D\). Distinct classes do not reuse roots,
and the resultant content \(gC+fD\) pays both losses.
Infinite distances use the limiting bound.

**Graph gain in the quotient.** Let \(F,G\) be the two outer
forms, with \(F\) quadratic and \(G\) linear in receipt forms
\(U,V\) of pads \(p\ge q>0\) and nonzero receipt norm.
Let \(g\) be the pad of \(G\).
At each of distinct residue centres \(c_j\), suppose \(F\) has a
mixed-depth profile \(S_j\). For a primitive binary root \(\alpha\)
of \(F\), set \(d_\alpha=\min(v(U(\alpha)),v(V(\alpha)))\)
and \(\rho_{j,h}=\min(h,v(\alpha-c_j))\) in that centre's chart
(zero outside its residue class). If at every such root
\(v(G(\alpha))\ge d_\alpha+\sum_j\sum_{h\in T_j}\rho_{j,h}\), then
\[
 v\operatorname{Res}(F,G)-2v\operatorname{Res}(U,V)
 \ge \sum_j\sum_{s\in S_j,h\in T_j}\min(s,h)
       +(g-p-\textstyle\sum_j|T_j|)\,c_F ,
\]
where \(c_F\) is the content valuation of \(F\). If the last
coefficient is positive, the inequality without its content term
is strict whenever \(F,G\) have a common residue root away from
the centres at which one receipt is a unit.

Indeed work in the valued splitting field. Choose a binary form
\(L\) of pad \(p-q\) that is a unit at all primitive \(F\)-roots,
and a residue-generic unit \(\lambda\). Then \(A=U+\lambda LV\)
has \(v(A(\alpha))=d_\alpha\) and
\(\operatorname{Res}(A,V)=\operatorname{Res}(U,V)\).
Modulo \(A\), the nonzero pad-\(f\) form \(F\) is \(V^2\) times
an integral multiplier of pad \(f-2q\). The binary resultant product gives
\(p c_F+\sum_\alpha d_\alpha\ge2v\operatorname{Res}(U,V)\).
Each Gauss test gives
\(c_F+\sum_\alpha\rho_{j,h}\ge\sum_{s\in S_j}\min(s,h)\).
Sum these in the product formula \(g c_F+\sum_\alpha v(G(\alpha))\).
The primitive factors and unit local charts include infinity.
Strictness follows from \(c_F>0\), or otherwise from a primitive
factor reducing to the stated common root: there \(G\) has positive
valuation but the receipt minimum and all centre contributions
are zero. Zero determinants need no pivot.

At any factor of \(H\), take \(I=(t^v,C_n(y))\) with
\(v=\operatorname{ord}_tH\) and put \(r_0=-c_s/q\), where now
\(q=C_{n,1}\). The normalizers \(c_s,q,e,h\) are units here.
The two receipt entries satisfy
\[
 b_i\in I,\quad a_i-r_0 b_i\in I^2 .
\]
Indeed the exact identity in the read variable is
\[
 q(\mu(XK_n)-y f_n)+c_s\mu f_n=2H\mu Q-C_n(y)f_n.
\]
Together with \((q-c_s)p_n+4e c_s\in I\) and
\(\widetilde B_R=C_n\widetilde U_R/c_s\bmod H\), this gives the
shifted orders, in either receipt scale. The same two X-row
congruences as in the early pencil and the exact divided
difference of \(C_n\widetilde U_R\), with \(\widetilde U_R\) affine,
put both early rows on \((r_0,1)\) in \(I\).
Thus \(W\in I^4\). In the shifted receipts
\(U=a_i-r_0b_i,\ V=b_i\), the \(UV,V^2\) multipliers in \(W\)
are in \(I,I^2\); its \(U^2\) multiplier is
\(h(\widetilde B_{R,1}+2(a+1)\widetilde B_{R,2})/(2e)\).
The short modular witness checks this is a unit over the **generic**
moment field at the three \(H\) poles for \(R_1,R_a\).

There is no pole from the first-clock quotient at this centre.
Write \(\lambda_T=D\) for \(T=1\), or \(DS_2\) for \(T=a\). Then
\[
 \lambda_T\phi=C_n(y)[K_n(T)\Omega[y,T]-\Omega(T)K_n[y,T]]
                         +2H Q_T(y)\Omega(T).
\]
Use \(B_*=D_* C_n K_{n,2}+E_n=
 C_n(y)\Delta_T(K_n Q_T)-2H\Delta_T(Q)Q_T(y)\).
The endpoint formulas give \(\phi,\widehat A,Z,B_*\in I\) and
\(\widehat D,\widehat W\in I^2\), and their exact combination is
\[
 \widehat D+q\widehat W =
 C_n(y)\{2HD_*[(Q_{T,1}+y)\widehat A+Z]-\widehat A B_*\},
 \qquad Q_{T,1}=[X]Q_T .
\]
Thus in \(E\) the \(U,V\) multipliers are respectively in \(I^2,I^3\)
(the second is \(-3(\widehat D+q\widehat W)/q\)). At a \(W\)-root
near this centre the unit \(U^2\) multiplier forces
\(v(U)\ge v(V)+\rho_{j,v}\), since otherwise \(U^2\) alone
has least valuation. Thus \(v(E)\ge d_\alpha+3\rho_{j,v}\).
Four depths \(v\) in \(W\) against three in this gain pay
\(H^{12}\) directly in the graph quotient. No secondary centre is used. This is a generic calculation;
\(H=0\) remains physically forbidden.

At \(G_i=0\), use \(i=b\) with \(G_i=G_b\), or \(i=1\) with
\(G_i=G_1=4a^2-7a+1\). The literal centre is \(y=i\), where
\(C_n(i)=0\) and both receipts vanish identically modulo \(G_i\).
With \(I=(G_i,y-i)\), the exact formulas give
\(f_n,C_n(y),Q_T(y),\phi,\widehat A,Z,B_*\in I\).
Now \(W\in I^2\) and **both** endpoint multipliers
\(\widehat D/(DS_2),-3\widehat W\) of \(E\) belong to \(I^2\).
This gives \(G_i^4\) beyond the graph square. Here
\(7>3+2\) and the actual first clock is not \(i\), with \(B_i(y)\ne0\).
Hence the quotient still vanishes at every actual old parameter
on \(G_i=0\), even when the receipt norm has additional vanishing.
Away from \(G_i=0\) use empty depth lists and \(7>3\) to retain
every actual root off the receipt base. The remaining old
divisors \(H\), and the extra \(a-3\) power below, are forbidden.

The leading-norm check uses a polynomial after \(H^3\).
For this, put \(\alpha=\mu(XK_n)(i)-yf_n(i)\), \(h_i=\mu f_n(i)\)
and \(L_i=(4e-p_n)\alpha-p_n h_i\). The identity
\(h_i a_i-\alpha b_i=HR_T(i)L_i/s_i\) uses \(s_i=e\) for \(i=b\)
and \(1\) otherwise. At \(a=1,2,3\), the values of \(h_i\) are
\((5/6,3,-28)\) for \(b\), and \((5/6,-1/3,4)\) for \(1\).
The binary norm is unchanged up to the unit \(h_i^2\) by this
row replacement, so the scalar \(H\) pays two orders. The identity
with \(\alpha-r_0h_i\) and the \(p_n\) congruence put \(L_i,b_i\)
in \(I\); their one-centre resultant pays the remaining \(H\).
This check does not use a second centre.

The universal graph quotient is polynomial before localization.
Division by the fixed constant-leading old powers just proved
therefore specializes to the sealed head, preserving its generic
degree cap. The replay also checks the actual receipt norm degree
\(50\) (leading coefficient after \(H^3\)). Thus the projection
\[
 \mathscr F=\operatorname{Res}_y(W,E)/
    [\operatorname{Res}_y(a_i,b_i)^2 H^{12}G_b^4]
\]
has degree at most \(399-100-72-12=215\), attained in the exact
replay. This argument neither removes an eligible old parameter
nor deletes a physical first clock on a divided fibre.

### Directed old cover

Run the shared non-old-penultimate companion
`sdirk16-affine-linked-nonold-penultimate-finite.py --terminal-one-third-b`.
It uses one sealed head and the exact outward Bernstein cover;
the unchanged degree-215 polynomial has 81 old boxes in 258
subdivisions. The four paid first-clock polynomials have empty
joint covers on all 81 boxes. No separate old-parameter restore
or second-clock lift is needed.

### The literal side terminal \(a\)

The same two-polynomial projection also excludes the regular
linked zero-mask live order \(y,z,b,1,w,a\). The third is
still literally \(b\); set \(T=a\), \(R=R_a\) and
\(Q_T=(X-1)(X-b)\). There is no interchange of old labels.
Keep the same receipt scale \(4H\), the same exact division by
\(e\), and the same short and X row definitions.

Use \(K_n(a)=-DS_2\), so the endpoint graph has common
scale \(2Dc_s/(DS_2)\) instead of \(2c_s\) in the first
terminal role. In this scale
\[
 \phi=\frac{-C_n(y)\Omega(y)+3f_n(y)\Omega(a)}{y-a},
 \qquad
 L=3 f_n(y)\Delta_a(Q_T\Omega),
 \quad
 \widehat A=L-\phi(y m_0-m_1),\quad
 Z=aL+\phi(m_2-y m_1).
\]
The last expression is exactly \(a\widehat A+D_*\phi\).
The numerator of \(\phi\) has old degree at most nine; the
exact divisor \(y-a\) decreases that degree by one. Thus
\(\phi\) has old cap eight, \(L\) cap nine, and both
\(\widehat A,Z\) cap ten.

For each terminal, the shared homogeneous endpoint expressions
use just
\[
 B_* = D_* C_n(y) K_{n,2}+E_n
     = C_n(y)\Delta_T(K_nQ_T)-2H\Delta_T(Q)Q_T(y),
 \qquad E_n=c_s K_n(T)E_* .
\]
Indeed the exact quotient
\((-c_sf_n-K_n(T)C_n)/(X-T)\) equals
\(C_n (K_n-K_n(T))/(X-T)-2HQ_T\); insert the definitions
of \(m_j,D_*\) to obtain \(B_*\).
In particular \(\widehat W=2H D_*Q_T\widehat A+
(Z-y\widehat A)B_*\), and \(\widehat D\) uses the
same \(B_*\) in its final term
\(-(C_{n,0}\widehat A+C_{n,1}Z)B_*\).
This is the same endpoint pair as before, not a new
constraint or an assumption about \(V_z\).

In the side role both old divisions of \(D_n'\) already hold
before graph substitution. At either old pole \(D=0\) or
\(S_2=0\), \(C_n=q(X-x_0)\), \(qK_{n,2}=2H\), where
\(x_0=b\) or \(1\), respectively. In both cases
\(Q_T=(X-x_0)(X-u)\), \(K_n(T)=c_s=0\), and hence \(E_n=0\).
The scaled endpoint bracket now reduces directly to
\(Q_T[y,z]-(y-u)-(z-x_0)=0\).
This proves the same \(D S_2\) quotient for \(E\).

Here \(R_a\) is quadratic in \(a\), adding two to each receipt
old cap and six to \(W\)'s old cap. The moments \(m_j\) have
old cap two, \(\Delta_T(Q)\) and \(D_*\) cap three, \(Q_T\)
cap one, so \(B_*\) has cap ten. The scaled endpoint caps are
\(\widehat W:20,\widehat D:25\), yielding \(E:32\).
The four old caps are \(32,32,30,25\); the y-pads remain
\(7,7,7,8\).

The shared local factors and physical-root retention apply with
the literal \(R_a\) and \(Q_T\). The actual receipt norm has degree
60. The same quotient has cap \(7(32+32)-120-72-12=244\),
attained in the replay.

Run the same companion with option `--terminal-a-third-b`.
The degree-244 core gives 84 old boxes in 304 subdivisions.
All 84 joint first-clock covers are empty, with no restore or
second-clock lift. There is no interchange of old labels.

### The other side-terminal order: actual third \(1\)

With \(T=a\), the remaining live order \(y,z,1,b,w,a\) is also
impossible. The same two old terminals and all regular affine
linked zero-mask fixed-head hypotheses remain; this finishes
only the non-old-penultimate portion with the literal terminal
\(a\). The endpoint models and the \(B_*\) reduction are exactly
as in the preceding side case. Only the actual third receipt
changes. Use \(i=1\) and the \(4He\) receipt scale, **without**
the \(e\) division used at \(i=b\).

Write \(\alpha=\mu(XK_n)(i)-y f_n(i)\), \(h_i=\mu f_n(i)\)
and \(L_i=(4e-p_n)\alpha-p_n h_i\). With the two normalized
receipts \((a_i,b_i)\) we have the exact cancellation
\[
                      h_i a_i-\alpha b_i=H R_a(i)L_i .
\]
Their old cap is eleven, since the constant-terminal-model
cap is nine and \(R_a\) is quadratic in \(a\). The fixed
terminal-\(a\) endpoint caps now give \(W,E,P_J,P_X\) old
caps \(30,31,29,24\), at the same y-pads \(7,7,7,8\).
Thus the receipt and outer determinant caps are 55 and 427.

**The coincident centre at \(a=3\).** Put \(t=a-3\),
\(c=1-2t/3\), \(I=(t,y-c)\), \(I'=(t^2,y-c)\).
Unlike the two actual-third-\(b\) orders, the \(H\) centre
here meets the forbidden first-clock collision \(y=i=1\).
The exact polynomial checks give
\[
       C_n(c),\ b_i(c),\ L_i(c)\in (t^2),\qquad h_i(3)=4 .
\]
Hence \(b_i,L_i\in I'\). With \(r_0=-c_s/C_{n,1}\), the
existing normalized receipt identity gives
\(\alpha-r_0h_i\in(t)\) since \(H,f_n(i)\in(t)\).
The displayed cancellation then makes
\(a_i-r_0b_i\in t I'\). The two affine early rows on
\((r_0,1)\) still have order one in \(I\), so their actual
receipt comparisons are in \(I I'\) and \(W\in I^2(I')^2\).

Here both \(Q_T\) and \(Q\) contain \(y-1\in I\). The
endpoint quotient rewritten by \(c_s f_n+C_nK_n=2H Q\)
therefore gives \(\phi,\widehat A,Z,B_*\in I'\).
Consequently \(\widehat W,\widehat D\in (I')^2\).
The shared combined endpoint identity puts
\(\widehat D+q\widehat W\) in \(I(I')^2\). Thus the \(U,V\)
multipliers of \(E\) lie respectively in \((I')^2,I(I')^2\).
The \(U^2\) multiplier of \(W\) is still a generic unit and the
\(UV,V^2\) multipliers still have orders one and two in \(I\).
The same root comparison pays depths \((1,2,2)\) against
\(W\)'s \((1,1,2,2)\), a gain of \(4+2\cdot6=16\).
This is four extra powers at \(a=3\) beyond \(H^{12}\) in the
graph quotient, with no separate tail count.

Use the shared \(G_1^4\) gain at the new literal centre.
The actual receipt norm has degree 55. The ratio by its square
and \(H^{12}(a-3)^4G_1^4\) has degree cap
\(427-110-72-4-8=233\), attained in the replay.
Run the same companion with option `--terminal-a-third-one`.
The degree-233 core has 87 boxes in 268 subdivisions, all with
empty joint first-clock covers. None of the three modes uses
restores or fits a second clock. The [earlier shared replay](https://github.com/dzhang314/RKResearch/blob/91bce27de486b69c779219d6ed309218332bbaed/ai-generated/upper-bounds/real-algebraic/sdirk16-affine-linked-nonold-penultimate-finite.py)
preserves the explicit receipt-factor and restore checks.
The other literal terminal-one order is treated below.

### The other terminal-one order: actual third \(a\)

The same projection excludes the remaining terminal-one live
order \(y,z,a,b,w,1\), with the same real regular affine
linked zero-mask fixed-head and actual chronological hypotheses.
Keep the literal \(T=1\) endpoint model and take \(i=a\) for
the actual third receipt, using scale \(4He\) without the
\(e\) division at \(i=b\). The two terminal-one orders and
the two terminal-\(a\) orders are now excluded in this chart;
no other mask or unrestricted stage count is implied.

The new eligible old factor is
\(G_a=a^5-14a^4+60a^3-90a^2+45a-6\), with
\(C_n(a)=-(a-2)G_a\). At \(G_a=0\) the literal centre is
\(y=a\). The two receipts vanish there and \(Q_T\) contains
\(y-a\). This is the same strict graph-gain case as at
\(G_b,G_1\), including simultaneous receipt-norm zeros.
No old parameter is discarded solely because \(G_a=0\).

At \(a=2\) put \(t=a-2\), \(c=-C_{n,0}/q\),
\(I=(t^2,y-c)\), and \(I'=(t^3,y-c)\), with \(q=C_{n,1}\)
a unit. The literal old clock \(i=a\) meets this centre to
order one by the displayed \(C_n(a)\) identity. Thus the
factor \(y-a\) in \(Q_T,Q\) puts both \(HQ_T\) and \(HQ\)
in \(I'\). Clearing powers of the unit \(q\), the exact
centre substitutions give \(b_i(c),L_i(c)\in(t^3)\).
The \(h_i\) values at \(1,2,3\) are \(5/6,4/3,4\).
With \(r_0=-c_s/q\), the same receipt cancellation and
\(\alpha-r_0h_i\in I\) now give
\[
       b_i\in I',\qquad a_i-r_0 b_i\in II',\qquad
       W\in I^2(I')^2 .
\]
For the first implication on the shifted receipt use
\(h_i(a_i-r_0b_i)=(\alpha-r_0h_i)b_i+HR(i)L_i\);
for the last use that both early rows on \((r_0,1)\)
belong to \(I\).

The endpoint quotient and \(B_*\) formulas put
\(\phi,\widehat A,Z,B_*\in I'\), and hence
\(\widehat W,\widehat D\in(I')^2\).
The combined endpoint formula gives
\(\widehat D+q\widehat W\in I(I')^2\). With the same generic
terminal-one unit for the \(U^2\) multiplier of \(W\), the
shifted root comparison therefore pays \((2,3,3)\) against
\(W\)'s \((2,2,3,3)\). Their mixed-depth gain is
\(2(2+2+2)+2(2+3+3)=28\): four more powers at \(a=2\)
than the ordinary \(H^{12}\) count. At the other two \(H\)
poles use the ordinary calculation.

The actual-third-\(a\) receipts have old cap thirteen.
The old caps of \(W,E,P_J,P_X\) become \(32,34,30,27\),
with the same y-pads \(7,7,7,8\). The padded outer cap is
\(462\); the actual receipt norm has degree 65, verified by
the degree-47 polynomial after division by \(H^3\). The
graph quotient divided by \(H^{12}(a-2)^4G_a^4\) therefore
has cap \(462-130-72-4-20=236\).

Run the same companion with option `--terminal-one-third-a`.
Its degree-236 projection gives 92 old boxes in 282
subdivisions. All 92 joint first-clock covers are empty,
with no restore, second-clock fit, or small-distance
filter on a clock collision.

## Both terminal-\(b\) orders with a non-old penultimate

**Result.** Keep the same real ordinary order-ten, regular affine
linked zero-mask fixed-head chart, with the same actual feed, protected
isolation, share, adjoint and mean hypotheses. With literal \(T=b=2a-1\)
and non-old penultimate \(w\), both orders \(y,z,1,a,w,b\) and
\(y,z,a,1,w,b\) are impossible. Use \(R_b,\Delta_b\) throughout, not
a permutation of the terminal-one or terminal-\(a\) model.

### The terminal-\(b\) polynomial row

The previous physical necessities \(W,E,P_J,P_X\) are unchanged:
take the third receipt at the actual \(i=1\) or \(i=a\), in scale
\(4He\), and use \(Q_T=(X-1)(X-a)\). In particular \(B_i\ne0\)
uses the true third tap. Here \(K_n(b)=-S_2e\), so the common
normalizer for \(\phi,\widehat A,Z\) is given by
\[
 \phi=\frac{-e C_n(y)\Omega(y)+3D f_n(y)\Omega(b)}{y-b},
 \qquad
 L=3D f_n(y)\Delta_b(Q_T\Omega),
 \qquad
 \widehat A=L-\phi(ym_0-m_1),\quad Z=b\widehat A+D_*\phi .
\]
It corresponds to multiplying the physical first-clock equation
by \(2Dc_s/S_2\). Its scale is nonzero on the regular chart.

The same \(B_*=C_n\Delta_b(K_n Q_T)-2H\Delta_b(Q)Q_T\)
gives \(\widehat W,\widehat D\), and the required division
\(\widehat D/(DS_2)\) is exact for this terminal too. To check \(D\),
write \(q=C_{n,1}\), \(k_2=[X^2]K_n\), \(k=K_n(b)\).
Modulo \(D\), \(C_n=q(X-b)\), \(K_n=k_2Q_T\), and \(qk_2=2H\).
The unhatted endpoint numerator before the graph substitution
reduces to
\[
 -kq^2\big[D_*+(z-b)(ym_0-m_1)\big].
\]
After homogenizing, this is zero by \(L=0\) and
\(Z-b\widehat A=D_*\phi\). Modulo \(S_2\), instead \(C_n=q(X-1)\),
\(K_n=k_2(X-a)(X-b)\) and \(qk_2=2H\), giving
\(B_*=2HD_*(y-1)\). The two terms of \(\widehat D\) cancel
directly. Both polynomial divisions are checked with independent
moment and cardinal coefficients. The y-degree/old-cap pairs
of \(\phi,\widehat A,Z,\widehat W,\widehat D,\widehat D/(DS_2)\)
are \((2,11),(3,13),(3,13),(5,23),(4,28),(4,23)\), respectively.

### The extra forbidden factor at \(e=E_b\)

There is one new local factor in the graph quotient, independent of
whether the actual third is \(1\) or \(a\). At any prime of \(e\)
work over the generic moment field. Modulo \(e\), write
\[
 K_n=(X-b)\ell,\qquad
 f_n=(X-b)P,\qquad c_sP=2H Q_T-C_n\ell .
\]
The quadratic \(P\) has unit leading coefficient \(k_2/3\) and
unit discriminant. The replay checks these facts by exact gcds,
including squarefreeness of \(e\) and the units \(D,S_2,H,h\).
The exact old interpolation numerator \(I\) for \(R\) reduces to
\(-D R(b)Q_T\); thus
\[
   \widetilde U_R\equiv-\frac{3D R(b)}{(a-1)^2}\ell,\qquad
   \widetilde B_R\equiv \frac{3D R(b)}{(a-1)^2}P \pmod e .
\]
Also \(k_2p_n\equiv3hP\) and \(k_2u_n\equiv-3h\ell\).
This verifies the same coefficientwise \(e\)-division in the
lowered row before inserting either physical receipt. In particular
the quadratic multipliers of \(W\) remain integral at \(e\).

In the residue splitting field \(P\) has two distinct finite
centres. At each, both receipts lie in
\(I_c=(e,y-c)\) by the preceding reductions, so \(W\in I_c^2\).
Modulo \(e\) the polynomials \(\phi,\widehat A,Z\) are all
multiples of \(P\), as are both endpoint multipliers in \(E\)
by their homogeneous formulas and the unit \(DS_2\).
At a primitive \(W\)-root near either centre this gives
\(v(E)\ge d_\alpha+\rho_{c,1}\) in the graph-gain notation.
The two depth-\(1\) entries of \(W\) against one from \(E\)
pay two powers per centre beyond the squared receipt norm.
Hence \(e^4\) divides the graph quotient. Here \(e=0\) is
physically forbidden by \(K(b)\ne0\); no proximity test or
restore is used.

### Degree and exact coverage

The preceding \(H,G_1,G_a\) gain arguments still apply.
The generic terminal-\(b\) weight has its own unit checks at
\(a=1,2,3\); the \(a=3\) mixed-depth calculation applies when
\(i=1\), and the \(a=2\) one when \(i=a\). The eligible \(G_i\)
zeros remain covered by the strict quotient gain. The outer polynomial is
\[
 \frac{\operatorname{Res}_y(W,E)}
  {\operatorname{Res}_y(a_i,b_i)^2 H^{12}G_i^4(a-a_*)^4 e^4},
 \qquad
 a_*=\begin{cases}3,&i=1,\\2,&i=a.\end{cases}
\]
All displayed powers are removed exactly. The same fixed pads
are \(7,7,7,8\) for \(W,E,P_J,P_X\).

| Actual third \(i\) | Old caps of \(W,E,P_J,P_X\) | Receipt norm degree (after \(H^3\)) | Outer degree | Subdivisions | Complete empty joint first-clock covers |
| --- | --- | --- | ---: | ---: | ---: |
| \(1\) | \(30,34,32,27\) | \(55\) (\(37\)) | 242 | 284 | 94 |
| \(a\) | \(38,38,36,31\) | \(75\) (\(57\)) | 274 | 332 | 102 |

The terminal model is quadratic in its terminal label, so substituting
\(R_b\) adds at most two to the old cap of each formal receipt with
independent model coefficients. Thus the receipt caps are 11 and 15.
The early X and terminal rows then have old caps \(14,19\) or
\(18,23\), respectively, and their minor uses the exact \(e\)
division. The \(P_J,P_X\) caps also use the old cap 13 of
\(\widehat A,Z\). The cap arithmetic is \(448-110-72-8-4-12=242\) and
\(532-150-72-20-4-12=274\). Both leading coefficients
separate, including the receipt-norm leading check after
\(H^3\). All old divisors and \(R_b(i)\) separate on every
remaining old box. There is no restore, second-clock fit,
or clock-collision filter.

Run the existing shared companion with
`--terminal-b-third-one` or `--terminal-b-third-a`.
Together with the four earlier literal orders this exhausts
the **six non-old-penultimate orders under the stated regular
affine linked zero-mask and old-terminal guards**. It is an
exact-arithmetic chart exclusion, not a general width-sixteen
result or a new unrestricted strict SDIRK bound.

## Finite affine linked zero-mask clocks with an old penultimate

**Finiteness, not a clock-frame exclusion.** Keep the real ordinary order-ten
width-sixteen fixed-head causal six-site chart, true feed, protected isolation,
weighted adjoint and nonzero-share/distinctness hypotheses, nonzero grouped
quadratic defect, and no length-three paid pure mean kernel. Use the affine
old labels \(1,a,b=2a-1\), no masks, old terminal \(T\), old penultimate
\(\tau\ne T\), and two non-old starts \(y,z\) with nonzero second strict tap.
Keep \(\gamma K(1)K(a)K(b)\ne0\) and set aside the complementary intersection
\(a=5/3\). Every such frame has \(B_{R_T}(y)\ne0\). A single shared polynomial
projection for the six ordered roles \(T,\tau,d\) (the remaining old label
is \(d\)) restricts \(a\) to finite sets, including the vanishing penultimate
coefficient case. The shared first- and second-clock fibre checks below
then prove finite ordered clock frames. No regular frame is excluded.

Use the actual affine \(K,C,\gamma\) and the five-row old-null model bank
in the tracked affine-old-pair and old-terminal notes. As in the common
rank guard, with \(Q=(X-1)(X-a)(X-b)\) and \(f=(J-I)K\),
\(f+CK=\gamma Q\). For formal \(F\in\mathcal P_4\), let \(F_F\) interpolate
\(F(i)/K(i)\) at the old labels; use
\(U_F=(K F_F-F)/Q,\ B_F=CU_F/\gamma-F_F\). For a genuine paid input
with actual grouped mean \(\mathbf v_F\), its corrected mean
\(\mathbf W_F=\mathbf v_F-EF+\mathbf u\,E F_F\) lies on the same true pure
line. At a zero first-row mean its first corrected entry is \(V_yB_F(y)\),
with \(V_y=\gamma Q(y)/C_y\ne0\). The generator \(\mathbf Z\) has first
read \(-V_y\), so a zero first corrected entry kills the whole line.

### The terminal corrected coefficient cannot vanish

For the actual normalized terminal input \(R=R_T\) the first read and
both nonterminal old means are zero. If \(B_R(y)=0\), the corrected
mean is identically zero. At each of the two old labels \(i\ne T\)
its value is \(-(1-u_i/K(i))R_T(i)\); this forces \(R_T(i)=0\)
because \(i\) is unmasked. Both evaluations are required; this is
not a claim that a single old value cannot vanish.

At \(T=1\) cover the polynomial \(R_{T=1}(a)\); at \(T=a,b\) cover
\(R_T(1)\). These have degrees \(4,2,2\) because the model \(R_T\)
is quadratic in its parameter \(T\) and quartic in its clock.
The cover has \(4+2+2\) real boxes and every other unmasked old
evaluation, respectively \(R_{T=1}(b),R_a(b),R_b(a)\), separates by
more than \(13\) in the same sealed bank. No physical \(a\)-lift,
old interpolation denominator, or penultimate choice is needed
for these univariate checks.

### A homogeneous endpoint comparison gives one quadratic in \(z\)

The actual normalized penultimate model is \(P=R_\tau+\eta V_T\)
with actual mean supported on \(\tau\). At the unmasked old
label \(d\), both endpoint means are zero. Comparing their actual
pure line first at \(y\), then at \(d\), gives the necessary condition
\[
  A(P)=0,\qquad A(F)=B_R(y)F(d)-B_F(y)R(d).
\]
Indeed \(\mathbf W_F(d)=-(1-u_d/K(d))F(d)\) for the two actual
inputs, and \(1-u_d/K(d)\ne0\). Define
\[
 \omega=A(V_T),\quad n=A(R_\tau),\quad
 \zeta=B_{V_T}(y)R_\tau(d)-B_{R_\tau}(y)V_T(d),
 \qquad G=\omega R_\tau-nV_T+\zeta R .
\]
The two alternating cancellations \(G(d)=B_G(y)=0\) are exact.
At a physical frame \(n+\eta\omega=0\). If \(\omega\ne0\) then
\(G=\omega P+\zeta R\) is a genuine nonzero endpoint combination,
with nonzero penultimate mean; its full corrected line is zero.
No converse about a projected root or an arbitrary formal \(G\)
is used. Write \(\widehat G=G/(X-d)\),
\(\widehat F=F_G/(X-d)\). The divisions are exact; the latter uses
nonzero \(K(d)\). They have degrees at most three and one.

The exact scalar cardinal identities apply at **all three**
non-old clocks, \(y,z,w\), where \(w\) is the third non-old
clock, not necessarily the third physical live row. To check
the dependence on \(w\), let \(q_j=\mathcal M(X^jQ)\) and
\[
 \Omega(t)=(q_2-tq_1)^2-(q_1-tq_0)(q_3-tq_2).
\]
After removing the three old factors, the degree-three moment
functional \(\mathcal M(Qp)\) is supported on the three non-old
clocks, with weights \(q_x Q(x)\). For any one of them \(t\),
the moments of \(X-t\) times this rule use only the other two
clocks \(v,s\). Expanding the two-by-two determinant gives
\(\Omega(t)=D_vD_s\), where \(D_x=q_xB_6'(x)\) for the true
six-clock hull \(B_6\). All these factors are nonzero. Since
\(u_x=\lambda/D_x\), this proves
\(u_x\Omega(y)=u_y\Omega(x)\) for \(x=y,z,w\) with no chronology
restriction on their locations. The actual first calibration is
\(u_y=-f(y)/C_y\). Since each of these three labels has zero mean
on the actual endpoint combination, the polynomial
\[
 P_3(X)=C_y\Omega(y)\widehat G(X)+f(y)\Omega(X)\widehat F(X)
\]
vanishes at all of them. It is a multiple of their monic
cubic hull, possibly zero; we do not divide by its leading
coefficient. Consistently,
\(\mathcal M(Q\widehat G)=0\) by the first three paid moments
supported on \(T,\tau\), while \(\mathcal M(Q\Omega L)=0\) for
every affine \(L\) by the same two-by-two moment identity.

Independently of physical admissibility, \(P_3(y)=0\) identically
in the formal \(y\). In fact multiply by \(y-d\) and use
\[
 C_y G(y)+f(y)F_G(y)=-\gamma Q(y)B_G(y)=0.
\]
Thus the **exact polynomial** \(P_2(X)=P_3(X)/(X-y)\) has
\(z\)-degree at most two when evaluated at \(X=z\).
Its \(y\)-degree is at most four: \(G,F_G\) have \(y\)-degree
at most two, \(C_y\Omega(y),f(y)\) at most three, and division
by \(X-y\) lowers the \(y\)-degree by one in the polynomial
ring in that variable. The actual \(z,w\) are both roots of
\(P_2\). This equation pays no additional output moment and
makes no assumption about which physical row is the third.

### A single finite-parameter projection for all six roles

In the regular \(\omega\ne0\) branch, use \(P_2(z)=0\) with
the two genuine early equations
\[
 \begin{aligned}
 F(y,z)&=L_R N_0+T_R D_0=0,\\
 C_{\mathrm{rel}}(y,z)&=L_X T_R-H_XL_R=0,\\
 N_0&=C_y\Omega(y)K(z)+f(y)\Omega(z),\\
 D_0&=\frac{C_y\Omega(y)f(z)-f(y)C_z\Omega(z)}{z-y}.
 \end{aligned}
\]
The exact \(D_0\) quotient has degree at most two in each dynamical
clock. Both real row constraints are those of the published
rank guard; the paired vector \((N_0,D_0)\) is proportional
to the actual \(((z-y)V_z,d)\). In particular \(F\) has bidegrees
at most \((5,3)\) in \((y,z)\). The compatibility
\(C_{\mathrm{rel}}\) has the smaller bidegrees \((2,2)\)
as a polynomial. In fact write \(p=p_0+p_1y+p_2y^2\) for
\(X+B_{J(XK)}\), \(B_R=b_0+b_1y+b_2y^2\), so
\(L_X=p_1+p_2(y+z),\ L_R=b_1+b_2(y+z)\).
The only seemingly high part is \((z-y-2)(L_X B_R-L_R p)\).
Its inner factor is
\[
   p_1b_0-b_1p_0+(p_2b_0-b_2p_0)(y+z)+(p_2b_1-b_2p_1)yz .
\]
The remaining terms are visibly within those bidegrees.
This supplies an exact degree bound, not an interval trim.

Take the two padded \(z\)-resultants
\(\operatorname{Res}_{2,3}(P_2,F)\) and
\(\operatorname{Res}_{2,2}(P_2,C_{\mathrm{rel}})\).
Their \(y\)-degrees are at most \(3\cdot4+2\cdot5=22\)
and \(2\cdot4+2\cdot2=12\). Their padded resultant in \(y\)
of degrees \((22,12)\) is one rational function in \(a\)
over the exact sealed moment field for each of the six roles.
All divisors are guarded old-family/model divisors.
A genuine first and second clock gives an evaluation kernel
at each step; no physical leading degree is inverted.
The exact sample \(a=0\) separates all six outer determinants
by more than \(2^{2900}\). Thus they are nonzero functions
and their eligible zeros in \(a\) are finite.

If \(\omega=0\), the actual \(n+\eta\omega=0\) forces \(n=0\);
do not use the homogeneous \(G\) as a nonzero input in this case.
The two quadratics \((\omega,n)\) in \(y\) have a necessary
padded \((2,2)\) resultant. All six such rational functions
separate at \(a=0\) by more than \(2^{63}\) in the exact
sealed head. This is a second finite old-parameter locus,
including any rank-degenerate specialization. This finite-parameter step alone does not
exclude \(\omega=n=0\) at a physical \(a,y\).

Run `sdirk16-affine-linked-old-penultimate-finite-old-parameter.py`
beside the tracked `sdirk16-nonsparse-linked-one-old-penultimate.py`.
The replay uses one refined sealed head; the same six-role loop
builds both resultant types. Exact identities check the alternating
model and the bidegree drop, and monic division checks remainders.
The real covers are for the small terminal \(B_R\) guard only;
the large determinants are nonidentity checks at a single
exact parameter, not a real candidate sweep.


### Shared fixed-parameter fibres finish clock finiteness

The old-parameter result alone left specialized first- and
second-clock fibres open. Both are finite using only the
terminal rows already used above, with no further penultimate
pivot. In particular no roots of the large old-parameter
projections are isolated. Put \(P=p_2\ne0,\ B=B_R\),
\(U=U_R/\gamma,\ u=U_{J(XK)}/\gamma,\ \Theta=B'(a+1)\).
Write the exact wedge
\[
 L_XB(y)-L_Rp(y)=A_0+A_1(y+z)+A_2 yz,\qquad
 A_1=PB_0-B_2p_0,\quad A_2=PB_1-B_2p_1=P\Theta.
\]
Then \(C_{\rm rel}=L_XU(z)-L_R(y+u(z))+(z-y-2)(A_0+A_1(y+z)+A_2 yz)\).
Its \(z^2,z,1\) coefficients, respectively, have leading
terms \(A_2 y+O(1),-A_2 y^2+O(y),-(B_2+A_1)y^2+O(y)\).
If \(\Theta\ne0\), for large real \(y\) its two roots are
distinct. By the quadratic formula or the sum and product,
one tends to \(z_\infty=-(B_2+A_1)/A_2\), the other is \(z=y+O(1)\).
Dividing the compatibility equation on the latter by \(y^2\)
gives \(z-y-2=-2M/A_2+o(1)\), where \(M=P U_1-B_2(1+u_1)\).
This is a statement about formal polynomial roots at infinity,
not about possible physical clocks.

Let \(S(X)=C(X)\Omega(X)\), \(d_2(z)=f_3 S(z)-S_3 f(z)\)
and \(d_{22}=[z^2]d_2\). The polynomial \(d_2\) is
\([y^2]D_0\); on the moving branch \(D_0/y^4\to d_{22}\).
On the bounded branch \(H_X/y^3\to-P\) and \(L_XN_0/y^5\to0\).
On the moving branch \(N_0/y^5\to\gamma\Omega_2\),
\(L_X/y\to2P\), and \(H_X/y^2\to-2PM/A_2\).
Thus the corresponding \(E_X\) leading reads are
\[
 -P d_2(z_\infty)\,y^5,\qquad
 2P(\gamma\Omega_2-d_{22}M/A_2)\,y^6 .
\]
If both coefficients are nonzero, sufficiently large formal
\(y\) has neither compatibility root on \(E_X=0\). The padded
\(z\)-resultant of \((E_X,C_{\rm rel})\), with degrees
\((3,2)\), is therefore not identically zero in \(y\).
This determinant is still nonzero at such a sample if \(E_X\)
drops degree, since \(C_{\rm rel}\) has actual degree two and
its two finite roots are not roots of \(E_X\).

The two possibly zero face factors are
\(A_2^2 d_2(-(B_2+A_1)/A_2)\) and
\(\gamma\Omega_2 A_2-d_{22} M\). Their cleared polynomials
have exact degrees \((24,17),(28,19),(28,19)\) for \(T=1,a,b\).
The replay checks the old interpolation numerator and exact
primitive quotient identities, and removes only exact factors
of the nonzero old scales. There are \((12,11),(16,13),(16,15)\)
real root boxes for these six factors. Together with the
\(2+4+4\) centre boxes for \(\Theta=0\), each of the 93 boxes
has an exact nonzero formal-\(y\) sample of the same padded
\(z\)-resultant, with absolute lower bound \(>2^{-8}\).
Thus neither a vanishing face, nor the different behaviour
at \(\Theta=0\), leaves an identically zero first-clock
polynomial. This argument checks both possible degree drops
without assigning a physical leading coefficient.

| Actual old-penultimate branch | Finite \(a\) witness | Fixed \(a,T\): finite \(y\) | Fixed \(a,y,T\): finite \(z\) |
| --- | --- | --- | --- |
| \(\omega\ne0\) | The six padded \((22,12)\) projections | Nonzero shared \(\operatorname{Res}_z(E_X,C_{\rm rel})\), including all face boxes | The shared cardinal \(z\)-guard above |
| \(\omega=n=0\) | The six padded \((2,2)\) old-parameter projections | Same nonzero first-clock polynomial; no use of \(G\) as an actual nonzero input | Same shared cardinal \(z\)-guard |

Each \(a,y,z\) fixes the last non-old clock
\(w=\mathcal M(XQ(X-y)(X-z))/\mathcal M(Q(X-y)(X-z))\):
the denominator is its actual nonzero scalar cardinal read.
This proves finite ordered clocks in the stated regular
zero-mask linked chart, for old as well as non-old
penultimate. It gives neither finiteness of taps nor
exclusion or existence of any projected frame.

Run `sdirk16-affine-linked-nonold-penultimate-finite.py` off the shared sealed provider; with
the flag `--old-terminal-fibres` it replays the three-terminal first-clock
guard and the shared second-clock guard. The separately
published finite-parameter command above supplies the
old-penultimate finite-\(a\) witnesses. The default
`sdirk16-affine-linked-nonold-penultimate-finite.py` replay retains the non-old-penultimate
nonidentity and first-clock checks.

### The terminal model does not vanish at the remaining old clock

Keep the same regular linked zero-mask old-penultimate scope,
and use the six ordered pairs \(T,\tau\) as above. The 24
complete real boxes for \(R_T(d)=0\) all have
\(\lvert V_T(d)\rvert>1/8\). At a putative zero \(R(d)=0\)
we therefore have \(\omega=B_R(y)V_T(d)\ne0\). Put
\(L=V_T(d)R_\tau-R_\tau(d)V_T\). Then the actual homogeneous
endpoint combination above simplifies to
\(G=B_R(y)L-B_L(y)R\); in particular the exact \(P_2\)
equation at \(z\) remains necessary. This does not assume
that \(P_2\) is a nonzero polynomial.

For each of the 24 fixed old-parameter fibres use the shared
cardinal and compatibility equations. The padded
\((3,2)\) resultant in \(z\) of \((E_X,C_{\rm rel})\) has
\(y\)-degree at most **14**. In fact \(\Theta\ne0\) on all
24 boxes, by a direct centre-coefficient check. As established
in the shared first-clock guard, for large formal \(y\) the
compatibility roots are one bounded and one \(z=y+O(1)\);
the leading \(z^2\) coefficient is \(O(y)\) and nonzero
there. On the bounded branch \(E_X=O(y^5)\); on the moving
branch \(D_0=O(y^4), N_0=O(y^5), H_X=O(y^2), L_X=O(y)\),
so \(E_X=O(y^6)\). Thus their product times the cube of the
leading coefficient is \(O(y^{3+5+6})\). This proves the
polynomial degree cap before any interval evaluation.

The actual coefficient at degree 14 separates on every
fixed-parameter box. The complete first-clock covers have
\(44,46,68,24,66,24\) boxes (272 total) over the ordered pairs
\((1,a),(1,b),(a,1),(a,b),(b,1),(b,a)\). At each, lift a
guarded early cardinal row in the second clock. There are 768
second lifts: 566 fail the other early row, and the remaining
202 fail the actual \(P_2(z)\) evaluation, all by more than
\(2^{-18}\). No third-row trial or penultimate pivot assumption
is involved. Thus \(R_T(d)\ne0\) throughout the stated chart.

### Two exceptional old-penultimate fibres are impossible

Keep the same regular, linked, zero-mask old-penultimate
scope. The finite-frame theorem did not need either
\(\omega\) or the polynomial \(P_2\) to be nonzero. The
following smaller fibres now exclude \(\omega=n=0\), and
exclude \(P_2\equiv0\) when \(\omega\ne0\). They do not
exclude a regular frame.

**Zero penultimate coefficient.** We can use \(R(d)\ne0\)
from the preceding 24-fibre guard. If \(\omega=n=0\), the
functional \(A\) vanishes on
\(\operatorname{span}(R_T,R_\tau,V_T)\). This span is exactly
the common kernel in \(\mathcal P_4\) of
\(\mathcal M((X-T)(X-\tau)\,\cdot)\) and \(\Delta_T\).
Indeed both vanish on the three models; the first
functional reads nonzero on \(R_d\), and the second
reads \(\tau-T\ne0\) on \(V_\tau\), where the first
vanishes. Thus \(B_F(y)=0\) on every model in that
kernel with \(F(d)=0\).

Use \(K_n=2DK,\ C_n=3S_2DC\), and the nonzero old
factor \(H=(a-3)(a-2)^2(a-1)^3\). Write
\(F=(X-d)K_n I+QU\) with \(I,U\) affine. This is a
basis of all \(F(d)=0\), by interpolating \(F/(X-d)\)
at \(T,\tau\) where \(K_n\ne0\), then dividing by
\((X-T)(X-\tau)\). The old interpolant is
\(F_F=(X-d)2DI\), hence
\[
 B_F=-\frac{D}{H}\bigl(C_n U+2H(X-d)I\bigr).
\]
Let \(\ell,v\) be the two moment rows above on the
four coefficients \(I_0,I_1,U_0,U_1\). The vanishing
of \(B_F(y)\) on their common kernel says
\[
 (2H(y-d),\,2Hy(y-d),\,C_n(y),\,yC_n(y))
        \in\operatorname{span}(\ell,v).
\]
No rank assumption on these two rows is needed.
Index their columns \(0,1,2,3\), and put
\(J_2=\ell_2v_3-\ell_3v_2\),
\(A_j=\ell_jv_3-v_j\ell_3\),
\(B_j=v_j\ell_2-\ell_jv_2\), \(j=0,1\).
Taking the two minors against columns 2,3 gives
\[
 R_j(y)=2H J_2(y-d)y^j-C_n(y)(A_j+B_jy)=0.
\]
No division by \(J_2\) is made. The difference
\(R_1-yR_0=-C_n(y)P(y)\), where
\(P(Y)=A_1+(B_1-A_0)Y-B_0Y^2\).
The first calibration gives \(C_n(y)\ne0\). Thus
\(P(y)=0\) and \(E(y)=0\) for the **affine**
\(E=R_0-[X]C_n\,P\). With \(P=P_2^{\rm r}Y^2+
P_1^{\rm r}Y+P_0^{\rm r}\) and \(E=e_1Y+e_0\),
the necessary padded \((2,1)\) resultant is
\(P_2^{\rm r}e_0^2-P_1^{\rm r}e_0e_1+P_0^{\rm r}e_1^2\),
also if \(e_1=0\).

The replay divides its exact powers of \(D,S_2\)
only, giving degrees \(18,21,21,22,24,22\) in the
ordered roles \((1,a),(1,b),(a,1),(a,b),(b,1),(b,a)\).
There are \(16,17,17,14,20,16\) full-real old boxes.
In all 100 boxes the actual affine coefficient
\(e_1\) is separated before constructing the unique
possible \(y=-e_0/e_1\). Cover a nonzero early
cardinal row in \(z\) and compare the other: all
268 second lifts separate by more than \(2^{-24}\).
This rules out the zero penultimate coefficient.

**Identically zero second-clock quadratic.** Now
\(\omega\ne0\) and \(G\) has a nonzero actual mean
at \(\tau\). Its corrected line is zero, so no mask
there gives \(F_G(\tau)=G(\tau)/K(\tau)\ne0\). If
\(P_2\equiv0\), its cubic numerator gives
\(C_y\Omega(y)G+f(y)\Omega F_G\equiv0\); hence
\(\Omega(\tau)\ne0\) and
\(G=(K(\tau)/\Omega(\tau))\,\Omega F_G\).
If \(F_G(T)=0\), its two old roots \(T,d\) give
\(G\propto Q_\tau\Omega\). The paid \(\Delta_T(G)=0\)
then gives an old-parameter condition
\(\Delta_T(Q_\tau\Omega)=0\). Otherwise evaluation
at \(T\) gives the old ratio condition
\(K(T)\Omega(\tau)-K(\tau)\Omega(T)=0\).

Use \(N^\sharp=\Omega(\tau)K-K(\tau)\Omega\) and
\(H^\sharp=\Omega(\tau)f+K(\tau)C\Omega\). Both have
the exact factor \(X-\tau\), and in the ratio
branch both also have \(X-T\), by \(f+CK=\gamma Q\).
Call the resulting old divisor \(Q_o\). The actual
first clock is a root of \(H^\sharp/Q_o\); use the
polynomial quotients
\[
 N^s=N^\sharp/Q_o,\qquad D^s=(H^\sharp/Q_o)/(X-y).
\]
At the actual second read, \((N_0,D_0)\) is the
pair \((N^s(z),D^s(z))\) multiplied by
\(C_y\Omega(y)Q_o(z)/\Omega(\tau)\ne0\). Thus the
two true early rows, after these exact cancellations,
give quadratic-or-lower second equations in the
first branch, affine-or-lower in the ratio branch.

The six \(\Delta_T(Q_\tau\Omega)\) polynomials
have degrees \(5,5,7,6,7,6\); the ratio branch
reuses the three existing small ratio covers.
There are 24 and 32 old boxes, 44 and 32 first lifts,
and 86 and 32 second lifts, respectively. All
second checks separate by more than \(2^{-24}\).
No root is discarded by its numerical proximity
to an old clock. Hence for a regular survivor
\(P_2\) is a genuine quadratic, since it has both
distinct non-old roots \(z,w\).

Run `sdirk16-affine-linked-old-penultimate-finite-old-parameter.py --singular` for the terminal-fibre and both singular checks.
The default replay and all previously checked
finite-parameter samples are unchanged.

### The second response cannot vanish at \(T=1,\tau=a\)

**Scope.** Keep the regular real order-ten fixed-head width-sixteen causal six-site chart, actual feed, protected isolation, adjoint, distinctness and nonzero shares, nonzero mean defect and no paid length-three pure mean kernel. The old labels are \(1,a,b=2a-1\); there are no masks, \(T=1,\tau=a\), both starts \(y,z\) are non-old and the second strict coefficient is nonzero. Keep \(\gamma K(1)K(a)K(b)\ne0\) and set aside \(a=5/3\). Then \(V_z\ne0\), regardless of whether the actual third live label is \(b\) or the other non-old clock. No regular nonzero-response frame or unrestricted stage count is decided.

#### Use a linear model for the zero-response fibre

Use \(Q,K,C,\gamma,f=(J-I)K\), the two actual early rows \(r_X=(L_X,H_X)\), \(r_R=(L_R,T_R)\) and the homogeneous endpoint model \(G\) from the preceding old-penultimate proof. The paid \(\omega\ne0\) guard makes \(G\) an actual nonzero combination with zero corrected line. It has \(G(b)=0\), \(B_G(y)=0\), zero actual means at \(y,z\), and
\[
     \mathcal M((X-1)(X-a)G)=\Delta_1(G)=0,\qquad
     \Delta_1(F)=\mathcal M((X-1)(J-I)F).
\]
These moment rows are paid for \(R_1,R_a,V_1\); the homogeneous combination uses no new moment.

Suppose \(V_z=0\), so \(u_z=K(z)\). The zero corrected line and second mean give \(G(z)-K(z)F_G(z)=0\). Write \(Q_b=(X-1)(X-a)\) and \(G=(X-b)KI+QJ_G\), with \(I,J_G\) affine, exact by old interpolation \(F_G=(X-b)I\). Since \(Q(z)\ne0\), this implies \(J_G(z)=0\), including the case \(J_G\equiv0\). With \(K_n=2DK\), absorb the nonzero scale into \(I\) and use the basis
\[
                      G=(X-b)K_n(I_0+I_1X)+s\,Q(X-z).
\]
The actual entered coefficients \((I_0,I_1,s)\) are not all zero. Let \(S_2=a^2-4a+2\), \(H=(a-3)(a-2)^2(a-1)^3\), \(C_n=3S_2DC\), with the usual \(D=a^3-7a^2+10a-2\). The three rows on those coefficients are the two paid functionals above and, from \(B_G(y)=0\),
\[
       (2H(y-b),\ 2Hy(y-b),\ C_n(y)(y-z)).
\]
Indeed \(F_G=(X-b)2D(I_0+I_1X)\) and \(U_G=-s(X-z)\), so \(B_G(y)\) is the latter row times \(-D/H\). Their determinant \(G_0+zG_1\) is affine in \(z\), with \(y\)-degree at most two in its coefficients. Neither \(s\) nor a coefficient pivot is divided out.

#### Two affine minors and a 71-degree old projection

The actual nonzero \(\delta=\gamma Q(z)\) gives \(H_X=T_R=0\). Use polynomial numerators \(h_0+zh_1,\ t_0+zt_1\) for those expressions. Their old scales are \(4E_b\) and \(2H F_s\), where \(E_b=4a^3-24a^2+39a-17\) and \(F_s=(a-1)^2S_2E_b\). All are nonzero by the fixed entrance:
\(K(a)=-S_2/2\), \(K(b)=-S_2E_b/(2D)\), and \(\gamma=H/(3S_2D^2)\).
The replay uses the same exact interpolation numerator
\[
 \begin{aligned}
 F_sF_R&=S_2E_bR(1)Q_1+2E_bR(a)Q_a-DR(b)Q_b,\\
 U_n&=(K_n F_sF_R-2DF_sR)/Q,\quad
 B_n=C_nU_n-2H F_s F_R,
 \end{aligned}
\]
where \(R=R_1\). Thus \(2HF_s\,T_R=3S_2D\,U_n(z)+(z-y-2)B_n(y)\).
The \(H_X\) numerator uses the published \(4E_b\) scale of
\(p_X\) and \(U_{J(XK)}/\gamma\) in the same affine family.

The true common second clock requires
\[
 F_1=h_1t_0-h_0t_1=0,\qquad F_2=h_1G_0-h_0G_1=0.
\]
These are padded affine minors, even if \(h_0=h_1=0\) at a specialization. In the exact polynomial ring in the formal moments and the five terminal coefficients, \(F_1,F_2\) have \(y\)-degrees 3 and 5. Their coefficientwise old deflations are precisely \((a-1)^2DS_2E_b\) and \(D\), respectively, among the guarded factors. The reduced coefficients in ascending \(y\) order have old degrees \((6,6,6,6)\) and \((14,14,14,12,12,11)\). Therefore their padded \((3,5)\) Sylvester resultant has degree at most \(5\cdot6+3\cdot14=72\). Its degree-72 coefficient separates in the exact sealed enclosure. At \(a=1\) both reduced rows have the exact root \(y=0\), shown symbolically before enclosure, so an exact division by the forbidden \(a-1\) leaves degree 71. No other parameter factor or suspected collision is discarded.

The complete signed Bernstein cover has **29 old boxes**, and every old-family divisor above and \(3a-5\) separates on every box. The leading coefficient of the actual reduced \(F_1\) is separated in each; its cover gives **69 first-clock lifts**. The other reduced affine minor cuts 40 with margin \(>2^{-6}\). On every remaining 29 the actual scaled \(T_R\) coefficient \(t_1(y)\) is separated (strict dyadic lower bound \(2^{-4}\)), so the necessary lift is \(z=-t_0(y)/t_1(y)\). No \(H_X\) slope or penultimate pivot is required in these graph lifts. At each the necessary scalar
\[
                    N_0(z)=C_y\Omega(y)K(z)+f(y)\Omega(z)=0
\]
fails by \(>2^{-13}\). This last polynomial is the \(V_z\) numerator of the actual cardinal identities, not a divided test at a near collision. All cases within the stated response-zero scope fail.

Run `sdirk16-affine-linked-old-penultimate-finite-old-parameter.py --zero-second-response` beside the same tracked provider. The default and `--singular` commands remain unchanged.

## A shared third-row projection for affine terminal \(1\)

**Result and scope.** Keep the regular real ordinary order-ten sealed affine
chart and its actual physical hypotheses above. The old labels are
\(1,a,b=2a-1\), with terminal \(1\), and the first two live labels \(y,z\)
are non-old. If the third label \(w\) is also non-old, its strict tap
\(S_{wz}\) is nonzero, with either \(a\) or \(b\) penultimate and regardless
of the second tap, both with no masks and with a sole terminal mask.
In the linked **zero-mask** chart with penultimate \(a\), both middle
orders \((b,w)\) and \((w,b)\) therefore admit an exact rational second-clock
projection from the same three affine comparisons. The graph itself is only necessary; the two role closures below cover
the regular linked zero-mask terminal-one chart with an old penultimate. No unrestricted stage bound follows.

Use \(Q=(X-1)(X-a)(X-b)\), \(f=(J-I)K=\mu K\),
\(f+CK=\gamma Q\), and \(R=R_1\). For a model \(F\) write
\(\mathcal E(F)=EF-\mathbf u\,EF_F\), with the same old interpolant
\(F_F\), quotient \(U_F\), and \(B_F=CU_F/\gamma-F_F\).
The opposite two old evaluations give \(\beta=B_R(y)\ne0\)
when there are no masks. With only \(T\) masked, \(u_T=K(T)\),
so \(\mathcal E(R)_T=0\) and the corrected terminal mean
\(e_T/q_T-\mathcal E(R)\) has nonzero entry \(1/q_T\) there.
It lies on the true pure line, whose generator has
\(Z_y=-V_y\ne0\). Its first read \(V_y B_R(y)\) then proves
\(\beta\ne0\) in this case as well. Thus in both cases
\(Z=(\mathcal E(R)-e_T/q_T)/\beta\).

### One paid read at either third clock

Take \(F_1=(X-y)K,\ F_2=f\). Their actual means are
\((X-y)\mathbf V\) and \((S-I)\mathbf V\), individually zero at the
first clock. In the second identity there is **no additional pure
coefficient**: \(F_{JK}=1-C\), and the first calibration gives
\(\mathcal E(JK)_y=V_y+f(y)+C_yu_y=V_y=(S\mathbf V)_y\).
The correction lies on \(Z\) and has zero first read. Their
second means are \(v=(z-y)V_z\) and \(\delta=((S-I)\mathbf V)_z\).
For \(H_j=(S-I)\mathcal E(F_j)\) the first two reads vanish by strict
causality; the primitive corrections are \(-p Z,-(1-p)Z\), where
\(p=p_X(y)\). These follow from \(B_{J((X-y)K)}(y)=p\) and
\(B_{Jf}(y)=1-p\). At either nonterminal old clock \(i\) put
\[
   (A_i,B_i)=(\beta\mu F_1(i)-pR(i),\
                     \beta\mu F_2(i)-(1-p)R(i)).
\]
Its two \(H_j\)-reads are \((1-u_i/K(i))(A_i,B_i)/\beta\), even
if \(i\) is fourth rather than third. At a third old clock they are
also \(S_{iz}(v,\delta)\); the
[published adjacent swap](SDIRK16-MASKED-ONE-TWO-NEW-STARTS.md#a-nonzero-paid-old-third-row-and-a-rational-second-clock-projection)
rules out \(S_{iz}=0\) because it would put that old clock second.

### A non-old third clock cannot have zero tap

If \(S_{wz}=0\), both actual \(H_j\) vanish on all three non-old clocks.
Their correct models \(\mu F_j\) occur at word length at most four.
Using the first three paid rows with \(P_i=Q/(X-i)\) gives
\(m_{ij}=\mathcal M(P_i\mu F_j)=q_iP_i(i)H_j(i)\) for each old
\(i\). Define \((A_1,B_1)\) by the same formula as above.
The terminal \(e_T/q_T\) term in \(Z\) gives the additional
\(P_1(1)(p,1-p)\) in \(\beta(m_{11},m_{12})\).
Wedging with \((A_i,B_i)\), and using the exact cancellation of
\(\beta\) in \(pB_1-(1-p)A_1\), gives three necessary cubics in \(y\):
\[
 W_i=m_{i1}B_i-m_{i2}A_i
 -{\bf1}_{i=1}P_1(1)\{p\,\mu F_2(1)-(1-p)\mu F_1(1)\}=0. \tag{8}
\]
The old moment isolators do not depend on the order of \(a,b\)
or on \(\delta\). In deriving the terminal wedge there is no
division by \(1-u_T/K(T)\), so a sole mask at \(T\) only makes
the literal old term there zero, leaving the terminal-unit
contribution and the same three equations (8).

Use the existing \(K_n=2DK,\ C_n=3S_2DC,\ F_s=(a-1)^2S_2E_b\)
and correction numerator \(B_n=2HF_s B_R\). The \((A_i,B_i)\)
numerators have scale \(4DHF_s\) and the \(m_{ij}\) numerators
scale \(2D\). With \(p_n=4E_bp_X\), the terminal term in the
scaled (8) is therefore \(DH(a-1)^2S_2P_1(1)\) times
\(p_n\mu^2K_n(1)-(4E_b-p_n)\mu((X-y)K_n)(1)\).
The replay removes the exact common coefficient factor
\((a-1)^2DS_2\), with one extra \(E_b\) at \(i=b\).
The resulting coefficient degrees in \(a\) are at most \(14,17,14\)
at \(i=1,a,b\).

For the two cubics \(u=W_1,v=W_b\) in this normalization put
\(c_{ij}=u_i v_j-u_jv_i\) (ascending coefficients). Their padded
Bézout matrix has symmetric upper triangle
\(c_{10},c_{20},c_{30},c_{30}+c_{21},c_{31},c_{32}\).
A common finite \(y\) gives kernel \((1,y,y^2)\), even at degree
drops, by the coefficient identity for
\((u(X)v(Y)-v(X)u(Y))/(X-Y)\).
The determinant has degree at most \(84\) in \(a\).
Translate \(y=Y+4-a\), which is unipotent on that basis.
Exact formal Taylor jets at \(a=1,2,3\) give lower valuations of
the six entries \((10,7,7,4,4,4),(6,4,4,2,2,2),(3,2,2,1,1,1)\).
The minimum sums along determinant transversals are \(18,10,5\).
Thus only the forbidden factors
\((a-1)^{18}(a-2)^{10}(a-3)^5\) are removed from the determinant.
The leading coefficient separates, leaving degree \(51\).
The complete cover has 27 old boxes. The terminal cubic lead
separates on all of them, giving 71 first-clock boxes. The \(b\) and
\(a\) cubics cut 44 and 27 respectively by \(>2^{-17}\).
No \(C\)-zero family is removed, and no second or third clock is lifted.

### The same graph for either middle order when the penultimate is \(a\)

For the remainder of this section return to **zero masks**.
Require a linked second tap and penultimate \(a\); use the earlier
\(\omega\ne0,\ P_2\not\equiv0,\ V_z\ne0\) results in their stated
scope. Put \(P=Q/(X-b)\). The paid \(qP\) row on each \(H_j\)
gives \(q_wP(w)H_j(w)=\mathcal M(P\mu F_j)-q_bP(b)H_j(b)\),
whether \(w\) is third or fourth. A comparator at \(w\) is therefore
\[
 (A_w,B_w)=\beta P_2(b)(\mathcal M(P\mu F_1),\mathcal M(P\mu F_2))
              -\Xi(A_b,B_b),\qquad
 \Xi/P_2(b)=q_bP(b)(1-u_b/K_b).
 \tag{9}
\]
If \(w\) is third this pair equals
\(\beta P_2(b)q_wP(w)S_{wz}(v,\delta)\), so is nonzero by (8).
No division by \(\Xi\) is made.

Here is a second-clock-free formula for \(\Xi\). Use the actual
homogeneous endpoint model \(G\), \(G=(X-b)\widehat G\),
\(F_G=(X-b)I\), \(s=C_y\Omega(y)\ne0,\ \sigma=-f(y)/s\).
The cubic \(h=s\widehat G+f(y)\Omega I=(X-y)P_2\) has leading
coefficient \(\ell\ne0\) and the three distinct roots \(y,z,w\).
For a cubic \(J_0=\sum h_jX^j\) define the linear form
\[
 \mathscr D(J_0)=(q_0q_2-q_1^2)(h_0q_1+h_1q_2+h_2q_3)
 -(2q_1q_2q_3-q_0q_3^2-q_2^3)h_3,
 \qquad q_j=\mathcal M(QX^j).
\]
The true three-site \(\mathcal M(Q\,\cdot)\) rule gives
\(\mathscr D(h)=\ell D_yD_zD_w\): expand its three-by-three
Hankel determinant (with minus sign) using the next moment
fixed by the cubic recurrence, not a new paid moment.
Also \(\mathscr D(\Omega I)=0\) by coefficients.
Since \(D_b=\mathcal M(Ph)/\ell\) and
\(\lambda\ell=\sigma\mathscr D(h)=-f(y)\mathscr D(\widehat G)\),
equation (9) uses the exact quotient
\[
              \Xi=\frac{\mathcal M(Ph)+(f(y)/K_b)\mathscr D(\widehat G)}{b-y}.
 \tag{10}
\]
For completeness let
\(L_J(t)=\mathcal M(Q(J(X)-J(t))/(X-t))\) and
\(J_1(t)=\Omega_2(q_0t+q_1)+\Omega_1q_0\).
Coefficient comparison gives
\(\Omega(t)L_J(t)=\mathscr D(J)+J_1(t)J(t)\) if
\(\mathcal M(QJ)=0\), and \(L_{\Omega I}=J_1I\).
At \(y=b\) the numerator of (10) is
\(L_h(b)-C_b\mathscr D(\widehat G)
 =J_1(b)(C_b\widehat G(b)+f_bI(b))=0\) by
\(C\widehat G+fI=-\gamma P B_G\) and \(B_G(y)=0\).
This division requires no \(C_b\) or \(\Omega(b)\) pivot;
both \(\Xi,P_2(b)\) have \(y\)-degree at most four, and \(P_2(b)\)
is nonzero at the distinct physical clocks.

Use \((A,B)=(A_b,B_b)\) or \((A_w,B_w)\) at the actual third clock,
so \(B\ne0\) and \(r=A/B=v/\delta\ne0\). For test clock \(t\) the
published affine rows \(r_X=(L_X,H_X)\), \(r_R=(L_R,T_R)\)
and \(r_G=(B_G[y,t],U_G(t)/\gamma)\) each pair to zero with
\((A,B)\) at \(t=z\). The last equality is the zero mean of
the actual endpoint combination:
\(v B_G[y,z]+\delta U_G(z)/\gamma=-\mathcal E(G)_z=0\).
If coefficients of these three scalar affine comparisons are
\((c_j,s_j)\), choose any separated slope or, over the reals,
use \(z=-\sum_j s_jc_j/\sum_j s_j^2\).
The other comparisons and the endpoint and cardinal identities
are retained; graph substitution removes no common factor.

### Early-only rank-three pencil

There is a stronger graph in this same linked no-mask scope that
does not use a fitted third slope. Write \(u=U_{J(XK)}/\gamma\),
\(T_R=U_R/\gamma\) in the following coefficient lists.
With \(t=y+z,\ \nu=z-y-2\), write the three early constraints as
\[
                      r(a_0+t a_1)+b_0+\nu b_1=0 .
\]
Subscripts denote polynomial coefficients. The first entries of \(a_0,a_1\) are \(p_1,p_2\), their second entries \(B_{R,1},B_{R,2}\), and their third entries \(B_{G,1},B_{G,2}\); \(b_0=(y+u(y+2),\,T_R(y+2),\,U_G(y+2)/\gamma)\), \(b_1=(u_1+p(y),\,[X]T_R+\beta,\,[X]U_G/\gamma)\). This is only the actual terminal/primitive row system, with the exact zero \(B_G(y)=0\).

#### Rank loss gives two small moment equations

Suppose the \(3\times4\) pencil has a nonzero left null vector \((\alpha,\xi,\zeta)\). Let \(T_0=\alpha p(y)+\xi\beta\). Its first-component identity says \(\alpha p(X)+\xi B_R(X)+\zeta B_G(X)=T_0\). For \(L=\alpha J(XK)+\xi R+\zeta G\) the second-component identity gives \(U_L/\gamma=-\alpha y-(X-y-2)T_0\). Therefore \(F_L=\alpha X+CU_L/\gamma-T_0\), so \(L=KF_L-QU_L\), together with \(f+CK=\gamma Q\), gives
\[
             \xi R+\zeta G=\mu\bigl((T_0-\alpha)F_1+T_0 f\bigr).
 \tag{A}
\]
Here \(\mu(XK)+\mu^2K=(X-2)f-K\). The two input coefficients cannot both
vanish: then \(\alpha=0\), \(\xi=0\) by \(\beta\ne0\), and the remaining
identically zero \(G\) row would force \(U_G=B_G=F_G=G=0\).
The actual \(H=(S-I)\mathcal E((T_0-\alpha)F_1+T_0 f)\) is supported on
\(a,1\). In fact its model is (A), and its pure correction coefficient
is \(-[(T_0-\alpha)p(y)+T_0(1-p(y))]=-\xi\beta\), which cancels the
\(\xi R\) correction exactly.

In particular the read at the actual third site vanishes. Its nonzero
strict gain from the second site multiplies the second input mean, as
the first input mean is zero. Thus the input is a nonzero multiple
of \(F=F_1-rf\), and by (A)
\(\mathcal M(P\mu F)=\Delta_1(\mu F)=0\).
These identities use the genuine two endpoint models, not an additional
moment on a comparison tableau. Express them as a Cramer system
\[
 \begin{pmatrix}m_K&m_f\\d_K&d_f\end{pmatrix}
 \binom{y}{r}=\binom{m_X}{d_X},\qquad
 m_g=\mathcal M(P\mu g),\quad d_g=\Delta_1(\mu g),
 \quad g=K_n,f_n,XK_n ,
\]
where \(K_n=2DK,\ f_n=\mu K_n\). The determinant \(N\) and the two
Cramer numerators \(Y_0,R_0\) have degree seven in \(a\).
The exact real cover of \(N=0\) has one box; at it one of the
two necessary Cramer numerators separates by more than \(2^8\).
No singular Cramer fibre is divided out.

#### Exact Cramer and cardinal cuts

For \(N\ne0\) set \(y=Y_0/N,\ r=R_0/N\).
The true \(X,R\) comparisons in \(\nu\) require their affine cross-minor
to vanish. Write the two pairs as \(r(\ell_X,p_2)+(h_X,k_X)\) and
\(r(\ell_R,B_{R,2})+(h_R,k_R)\).
The three coefficients of that minor in \(r\), from quadratic to
constant, have \(y\)-degrees \(0,2,3\) (the potential cubic in the
mixed coefficient is \(2p_2 B_{R,2}-2B_{R,2}p_2\)).
Use the existing row scales \(4E_b,2HF_s\).
Their common exact coefficient divisor is
\((a-1)^2DS_2E_b\), and the resulting old degrees are at most six.
Cramer's homogenization by \(N^3\) therefore gives degree at most 27.

Here the next deflation \(H^2\) is exact without a large formal product.
Work at an old pole \(a=1,2,3\) over the formal moment field.
The determinants \(N,R_0\), \(c_s=3S_2D\), and \(C_{n,1}\)
are units in the local ring, checked symbolically as nonzero there.
Since \(c_s f_n+C_nK_n=2H Q\), the two moment equations applied to
\(K_n(X-y)-r f_n\) give
\[
 (c_s+rC_{n,1})\binom{m_X}{d_X}
 +(rC_{n,0}-c_s y)\binom{m_K}{d_K}
      =2Hr\binom{\mathcal M(P\mu Q)}{\Delta_1(\mu Q)}.
\]
Their determinant is \(-R_0\); hence the two coefficients on the left,
and \(C_n(y)\), are multiples of \(H\).
For the scaled \(X\) comparison one checks directly that both
affine coefficients at \(y=-C_{n,0}/C_{n,1}\),
\(r=-c_s/C_{n,1}\) vanish to order \(H\), after clearing the
unit powers of \(C_{n,1}\). For the \(R\) comparison use
\(B_n=C_nU_n-2H F_n\), with the exact interpolation numerator
\(F_n=F_sF_R\) and \(U_n=(K_nF_n-2DF_sR)/Q\).
Both \(F_n,U_n\) have an exact \((a-1)^2\) factor.
Equivalently the old interpolant remains regular at \(a=1\) since
\(K_n\) is invertible in the local monic quotient \(Q\) there.
After dividing this row by \((a-1)^2\), its two affine coefficients
are multiples of \(H\): \(B_n(y)\) is, and in
\(c_sU_n(z)+r B_n[y,z]\) use
\(B_n[y,z]=C_{n,1}U_n(z)+C_n(y)U_{n,1}-2H F_n[y,z]\).
The remaining row divisor \(DS_2E_b\) is a unit at the poles.
This proves \(H^2\) in the normalized minor, with no division by a
proper physical pole or removal of any \(C\)-zero family.

The degree-27 coefficient separates. Removing the exact forbidden
\(H^2\) gives the complete degree-15 cover of seven boxes.
All old-family and Cramer divisors separate. In every box the actual
\(R\)-row slope separates, so \(\nu\) is obtained from that row,
not by a guessed clock pairing. The actual cardinal pair \((N_0,D_0)\)
from the old-penultimate proof requires \(rD_0=N_0\).
All seven fail even in the undivided form
\(r[C_y\Omega(y) f(z)-f(y)C_z\Omega(z)]-(z-y)N_0=0\),
by \(>2^{-12}\). No non-old repeated clock is removed by proximity.

With rank three, the signed maximal minors of the four columns
\([a_0,a_1,b_0,b_1]\) are a common nonzero multiple of
\((r,rt,1,\nu)\); the third minor is nonzero at an actual frame.
Thus \(\nu\) is the ratio of the fourth and third minors independently
of which clock is physically third. This is an early-only graph,
not evidence that any projected point has a tableau.

#### Polynomial normalization of the endpoint row

The actual nonzero homogeneous endpoint model \(G\) is supported in \(\mathcal E(G)\) only on \(a,1\) with no remaining pure correction. The functional \(\Delta_1(F)=\mathcal M((X-1)\mu F)\) and \(\mathcal M(PF)\) both vanish on \(R_1,R_a,V_1\) by their paid model data. These two rows are independent on the degree-four model space: in the invertible five-row moment bank they have independent coefficients at the \(XJ\) and \(X^2\) reads. Their kernel is exactly \(\operatorname{span}(R_1,R_a,V_1)\) since \(a\ne1\) makes those three models independent. Intersect with \(F(b)=0\); this leaves dimension two because \(R_1(b)\ne0\). Intersect with \(B_F(y)=0\), leaving the actual one-dimensional \(G\)-line: indeed \(R(b)V_1-V_1(b)R\) lies in the two-dimensional kernel and has \(B(y)=-\omega\ne0\).

For rational cofactor computation one may therefore write
\(G=(X-b)(K_0 I+P U)\), \(K_0=-X^2/2+2X-1\), \(I,U\) affine.
The coefficient frame is invertible since \(P\) and \(K_0\) are coprime:
\(K_0(1)=1/2,\ K_0(a)=-S_2/2\) are nonzero. Thus the cofactor of the
two independent moment rows and \(B_G(y)=0\) in this frame is nonzero on every
actual frame and scales the same \(G\), including at a \(C\)-zero old
fibre. No formal cofactor of lower rank is substituted for an actual model.

If all three fitted third-comparison slopes vanished, every \(\nu\)
would give a distinct null ray \((r,r(\nu+2y+2),1,\nu)\) with the
same \(r\ne0\), contradicting rank three. This replaces the old
19-box slope argument in the same no-mask scope, not the receipts
or the zero-tap proof.

Run `sdirk16-affine-linked-terminal-one-third-replay.py` beside the
tracked sealed linked provider. The default shares one head load
between both checks. `--zero-tap` is unchanged and `--graph` now
replays the stronger rank test; revision `b0c87ba40` retains the
original 19-box slope replay.

## Regular linked affine zero-mask terminal 1, penultimate a, is impossible

Maintain the real, fixed-head affine, linked zero-mask scope of the rank-three pencil above, with \(T=1,\tau=a,d=b\), both starts non-old, and either remaining third clock \(b\) or \(w\). In particular the earlier \(\beta,\omega,R_1(b),P_2,V_z\) and actual third-gain guards apply. Both middle orders are impossible. This is a scoped real ordinary order-ten result for the sealed fixed-head width-sixteen chart, not an unrestricted stage bound. Use the matching terminal-one pencil and old-terminal guards in `SDIRK16-OLD-TERMINAL-OFF-MASK.md` and the local-factor lemma in `SDIRK16-MASKED-ONE-TWO-NEW-STARTS.md` (main `a8c975f2f`).

### Common equations

Choose the polynomial cofactor representative
\(G=(X-b)(K_0 I+P U)\) from the two paid moment rows and \(B_G(y)=0\), with \(P=Q/(X-b)\). Let \(k_j\) be the signed early-pencil minors after the common old factor \((a-1)^2DS_2^2 E_b\). They have old degree at most 17, and \(y\)-degrees \(4,5,2,3\). Write \(d=k_2,n=k_3\) just in this projection. If \(C_0+C_1\nu+C_2\nu^2\) is the normalized \(X,R_1\) compatibility and \(P_0+P_1\nu+P_2\nu^2\) the normalized old-penultimate equation, put
\[
 W=k_0n+2(y+1)k_0d-k_1d,\qquad
 N=(P_2C_0-C_2P_0)d+(P_2C_1-C_2P_1)n .
\]
The actual null direction \(k\sim(r,r(y+z),1,\nu)\) makes both zero without division. In particular \(d(y)\ne0\) at an actual frame. The old degree caps of \(C_i,P_i\) are \(6,16\); their first-clock caps are \((2,2,1),(6,5,4)\). The two leading old \(X\) b-columns are \(4(y-5),-8\) in degree three, two degrees higher than their \(a_1\) column and one higher than their \(a_0\) column. Thus the degree-17 leading cofactor forms satisfy \(2n_\infty=(y-5)d_\infty\). At infinity of the old parameter the two first-clock equations have the common binary factor \(d_\infty\) of padded degree two (if the entire leading pair vanishes the bound only improves). Their \(y\)-pads are \(7,9\), and the old resultant cap is \(577\) rather than \(579\). The same graph-only cap for \(\operatorname{Res}_y(d,n)\) is \(83\).

The normalization degrees follow from the affine model coefficients: \(I,U\) have old bounds \(9,8\), and the three scaled rows old bounds \(3,13,13\) before the common degree-12 minor factor. The alternating \(B_G(X)\) is divisible by \(X-y\) with symmetric biaffine quotient. Subtract \(y a_0+y^2a_1\) from \(b_1\) in the third minor; the top entries become constant and the last becomes \(T_{G,1}+B_{G,0}\). The analogous allowed single-column subtractions give the other listed \(y\) bounds. The replay computes the shared affine/interpolation rows and exact scales, not rounded degree cuts.

For clarity, let \(K_n=2DK,\ c_s=3S_2D,\ C_n=c_sC,\ H_0=(a-3)(a-2)^2(a-1)^3\); then \(c_s(J-I)K_n+C_nK_n=2H_0Q\). The two polynomial cofactor row corrections of \(G\) are \(H_0 B_G/D=-c_cI-C_nU\) and \(H_0U_G/(D\gamma)=-3S_2((3a-5)I+DU)\), where \(c_c=-G_b(X+a-4)\) satisfies \(D c_c=(3a-5)C_n+H_0(X-b)\). For the terminal row use \(F_s=(a-1)^2S_2E_b\), its interpolation numerator \(F_n=F_sF_R\), \(U_n=2DF_s U_R\) and \(B_n=C_nU_n-2H_0F_n=2H_0F_sB_R\). The X row has the tracked scale \(4E_b\). The normalized compatibility divides the X/R cross-minor by \((a-1)^2DS_2E_b\). The endpoint numerator is
\[
 H_n(X)=2D\,C_n(y)\Omega_Q(y)\widehat G(X)
       +c_s f_n(y)\Omega_Q(X)I(X),\qquad f_n=(J-I)K_n ;
\]
divide by \(X-y\) and \(DS_2\), then set \(X=y+2+\nu\) for the coefficients in the projection.

These are exact old coefficient divisions. The terminal row contains \((a-1)^2\) because its interpolant is regular in the monic \(Q\) quotient at \(a=1\), with \(K\) invertible there. At \(D=0\), \(K_n=-2(3a-5)P\), \(F_n\) is divisible by \(X-b\), and \(C_n=-H_0(X-b)/(3a-5)\); hence \(B_n=0\) and \(c_sU_n=0\). At \(S_2=0\), \(K_n=2D\ell(X-a)(X-b)\), \(C_n\ell=H_0(X-1)/D\), and \(F_n\) is divisible by \(X-1\), so the terminal row vanishes there too. The whole \(G\) row also vanishes modulo \(S_2\): the coefficient-frame kernel \(I=X-1,\ U=-K_0/(X-a)\) kills both moment rows and the correction row, since it gives \(U_G=\ell(X-b)\) and \(B_G=0\) in the scaled row. The cofactor is in that kernel line if the row rank is three and otherwise zero. In particular \(\widehat G=0\) there, which gives the endpoint \(S_2\) factor (its \(D\) factor is explicit). At \(E_b=0\) only the b-interpolation value can have a pole; the pole parts of the X and R models are proportional to one fixed pair, and the extra X-mark terms carry the explicit \(E_b\). Thus both their compatibility and the maximal minors have the stated \(E_b\) factor. These old divisors are coprime.

### Exact old divisors

Put \(\Delta=-2(3a-5)\Theta\), with \(\Theta=(H_0/D)B'_{R_1}(a+1)\). The first two cofactor equations give
\[
 \Delta W=C_0d^2+C_1dn+C_2n^2.
\]
For all six old roles let \(v=v_t(H_0)\) at \(t=a-a_0\), set
\(c=-C_{n,0}/C_{n,1}\), \(I_s=(t^s,y-c)\), and write \(g=k_2\)
(the \(d\) above). Set \(e=1\) for unused old label \(a\) at
\(a_0=2\) or unused label \(1\) at \(a_0=3\); otherwise \(e=0\).
The centred column subtractions below give
\[
   g/H_0\in I_{v+e},\quad n\in I_v I_{v+e},\quad
   C_j\in I_v,\quad P_j\in I_{v+e}^2.
\]
The shifted columns have X/R entries in \(I_v\) and G entries in
\(I_v I_{v+e}\); for \(g/H_0\) also use global \(H_0\)-divisibility
of \(g\). The extra depth occurs when the unused old label \(d_0\)
equals \(c\bmod t\): \(c(a_0)=4-a_0\) by the explicit \(C_n\).
Then \(H_0(y-d_0), f_n(y)\in I_{v+1}\) by \(Q(d_0)=0\) and
\(c_s f_n+C_n K_n=2H_0Q\). The endpoint combines these centred
factors with the cofactor; the monic \(X-y\) quotient preserves
the ideal. No order of the two other minors is used.

With the unit \(\Delta\), \(W,N\) have profiles \(I_v^3I_{v+e}^2\)
and \(I_v^2I_{v+e}^3\). The formal check is
\(n(c+Y)\bmod t=Y^2(n_2+n_3Y)\), \(n_2n_3\ne0\). Lift its
noncentral root to a root \(c'\) of \(n\) in the valued splitting
field. Since \(g\in(t^v)\), the identities for \(W,N\) give
orders \(2,1\) in \((t^v,y-c')\). The
[mixed-depth bound](#three-exact-factors-using-one-local-counting-rule)
gives \(25v+6e+2v\) in pads \(7,9\). For \((g/H_0,n)\) it gives
\(2v+e\) at the main centre, and scaling back adds \(3v\) in pads
\(2,3\). The graph and outer orders are \(5v+e,\ 27v+6e\).

At \(G_b=0,y=b\) the correction cofactor and \(f_n(y)\) have first order, giving graph and outer orders one and six. At \(3a-5=0\) the shared \(R/G\) minor is quadratic; at \(\Theta=0\) the common \(G\)-offset is quadratic. Each gives a square factor in both projections. After these factors the graph norm is \(B_{40}=R_1(b)^2B_{32}\): at a root of \(R_1(b)\) the common quadratic is \(B_{R_1}\), since the endpoint cofactor there is proportional to \(R_1\) or zero. The formal modular checks give the generic degrees and coprimalities needed for these identities, and the universal graph square below pays the outer powers.

Use also the two common resultant facts below. Here \(J_\infty=[y^2]d+[y^3]n\) has degree \(17\), and its square divides the outer determinant. For the additional graph-kernel divisor take
\[
 F_0=R_1(b)R_a-R_a(b)R_1,\qquad F_1=R_1(b)V_1-V_1(b)R_1 .
\]
For each exterior model \(b^iX^j-b^jX^i\), \(i<j\le4\), the old interpolation formula above gives an exact correction in scale \(2H_0/D\) of old degree at most \(j+3\). The \(E_b\) division is exact since the input vanishes at \(b\); the replay checks all ten exterior models over \(\mathbb Q[a]\). Since \(R_a-R_1\) has old degree two and is divisible by \(a-1\), the two correction caps are \(9,7\). Their padded norm has cap \(32\), and the factor \(H_0(a-1)^2G_bR_1(b)^2\) is exact. First divide \(F_0\) by \(a-1\); the quotient still vanishes at \(b\), so the same \(H_0\) and \(G_b\) centres and terminal-ratio argument as for the side-terminal b-vanishing models below apply to the divided pair. Scaling back accounts for \((a-1)^2\) even at the \(H_0\) pole. The residual is \(K_{13}\) of degree \(13\).

Complement by the adjusted \(R_b,V_a\), with pivots \(R_1(b)P(b),R_1(b)(a-1)\). At a generic \(K_{13}\) prime, the nested graph argument below pays its additional square without lifting a common first clock. The exact normalized divisors specialize to the sealed head.

The reduced degree is \(307-2(17+13)=247\). Only \(\Theta=0\) needs a separate actual fibre cover: there use the common quadratic \(G\)-offset, without \(\Delta\)-division. The nested graph argument retains physical roots on the other eligible factors.

The small exact X-row checks for this recentering use \(p_n=p_0+p_1X+p_2X^2\), \(u_n=u_0+u_1X\) in its \(4E_b\)-scale. The two remainders
\[
 \begin{split}
 &(p_0+u_1)c_1^2-c_0(p_1c_1-c_0p_2)-c_s p_2c_1,\\
 &-c_0c_1(4E_b+u_1)+(u_0+2u_1)c_1^2
    -c_sc_1(p_1+2p_2)+2c_sc_0p_2
 \end{split}
\]
are divisible by \(H_0\) by the explicit affine formulas. For the terminal and \(G\) rows use \(B=C_n U\bmod H_0\) in their respective regularized scales and the exact divided difference \(B[z,y]=c_1U(z)+C_n(y)[X]U\bmod H_0\). The first X identity also shows that the \(b_1\) column is a common linear combination of \(a_0,a_1\bmod H_0\), proving \(d\in(H_0)\) globally in \(y\). The cofactor scale remaining after removing the \((a-1)^2\) terminal-row factor is a unit at these three poles. Modulo \(G_b\), recentering at \(y=b\) gives \(C_n(y),c_c(y),f_n(y)\) and \(I,U\) first ideal order; hence \(W,N\) have orders \(2,3\) directly, with no generic leading clock coefficient invoked.

The exact graph leading and noncentral \(n\)-root witnesses are checked on the generic rational bank modulo \(1000033\), not assumed of the sealed clocks.

### Direct third comparisons and real covers

Let \(H(X)\) be the scaled exact endpoint cubic \((X-y)P_2(X)\) in the same scale throughout, with \(\widehat G=G/(X-b)\), \(B_R(y)=\beta\), and \(m_j=\mathcal M(P\mu F_j)\) as above. The b-third comparator is \(D_b^{\rm read}=k_2 A_b-k_0 B_b\). Multiplying the published w comparator by \(b-y\) gives the same necessary condition without fitting the last clock:
\[
 D_w^{\rm read}
   =\beta H(b)(k_2m_1-k_0 m_2)
    -\left(\mathcal M(PH)+\frac{f(y)}{K_b}\mathscr D(\widehat G)\right)
        D_b^{\rm read}.
\]
When a polynomial scale is applied to \(H\), apply it also to the \(\mathscr D\) term.

The scaled \(A_b,B_b\) have old degree at most 20: the terminal correction has bound 13 and the evaluated primitives at \(b\) bound 7. The b comparison therefore has bound \(20+17=37\). Also \(H_n(b)\) has bound \(21+3=24\), and the \(K_n(b)\)-cleared bracket has bound 27 (the moment term has bound \(5+1+21\), the \(\mathscr D\) term at most \(3+5+3+15\)). The scaled \(m_j\) have bound 4. Thus the w comparison has bound \(\max(5+13+24+17+4,27+37)=64\). Their first-clock bounds are respectively 6 and 11.

A frame must give a common \(W,N\) root with at least one of these paid reads zero. There is no slope, second clock or missing-clock denominator. The two physical third orders remain alternatives; no stage swap or non-local equality is used in this cover.

### Exact replay and scope

The unchanged degree-247 projection gives 123 core old boxes in 418 subdivisions. The two \(\Theta\) boxes and all core boxes give empty joint first-clock covers. No second-clock lift is used. The [previous degree-307 replay](https://github.com/dzhang314/RKResearch/blob/547c0cb01e54de2fd2fe372ee798b6d059e9b061/ai-generated/upper-bounds/real-algebraic/sdirk16-affine-linked-terminal-one-old-a-exclusion.py) retains the original 13 bands and 26 strict second-clock cuts.

Run `sdirk16-affine-linked-terminal-one-old-a-exclusion.py` beside the
tracked sealed linked provider. The replay has no stored root boxes
or standalone head data, and checks the formal residue witnesses
before the real covers. This is a written exact-arithmetic result for
the stated role only, not a Lean certificate or an unrestricted
width-16 statement.

## Regular linked affine zero-mask terminal \(1\), penultimate \(b\)

Keep the preceding regular real, sealed, affine, linked zero-mask physical hypotheses. Now the old penultimate is \(b=2a-1\), the unused old clock is \(d_0=a\), and either \(a\) or the last non-old clock \(w\) can occur third. Both orders are impossible. This completes the **terminal-one, old-penultimate** part of that chart, not the side-terminal, sole-mask or unrestricted width-sixteen problem.

### The other endpoint normalization

Keep \(K_n,C_n,c_s,f_n,H\) and the X/R rows. Set \(P=Q/(X-a)\). The actual polynomial model \(G\) is cut out by \(G(a)=0\), the two paid moments \(\mathcal M(PG)=\Delta_1(G)=0\), and \(B_G(y)=0\). The moment kernel is \(\operatorname{span}(R_1,R_b,V_1)\); \(R_1(a)\ne0\) cuts it to two dimensions and the earlier \(\omega\ne0\) makes \(B_F(y)\) nonzero there. Use the coefficient frame
\[
  G=(X-a)(K_n I+P U),\qquad F_G=2D(X-a)I,\qquad U_G=-U
\]
with affine \(I,U\). It is invertible at the actual old scales by evaluation at \(1,b\). The scaled correction row on \(I_0,I_1,U_0,U_1\) is \((2H(y-a),2Hy(y-a),C_n(y),yC_n(y))\). In particular
\[
   HB_G/D=-2H(X-a)I-C_nU,\qquad HU_G/(D\gamma)=-c_sU .
\]
Do not change the old-clock interpolation in \(R_1\).

The rank argument above uses the actual nonzero linked \(\delta\); it does not need \(r=(z-y)V_z/\delta\ne0\). Both possible physical third gains are nonzero by the adjacent swap and the shared three-old cubic, so (A) still gives the two actual moments of \(F_1-rf\) for this \(P\). The same \(H^2\) division in the Cramer cut gives the degree-15 projection. The single singular Cramer box has a nonzero numerator \(>1/4\), and all seven regular lifts fail the true scalar cardinal row by \(>2^{-12}\). Thus \(g=k_2\ne0\) in the actual normalized minor ray \((r,r(y+z),1,\nu)\); write \(n=k_3\).

Normalize the four pencil minors by \((a-1)^2D^2S_2^2E_b\). In addition to the common terminal and X/R factors used above, the whole G row vanishes modulo \(D\) and \(S_2\). Indeed the two frame kernels are respectively \(I=X-b,\ U=2(3a-5)(X-a)\) and \(I=X-1,\ U=-2D\ell(X-a)\) with \(K_n=2D\ell(X-a)(X-b)\) modulo \(S_2\). By \(C_n=-H(X-b)/(3a-5)\) modulo \(D\) and \(C_n\ell=H(X-1)/D\) modulo \(S_2\), each kills the correction form as well as the moment rows. The cofactor is proportional to that vector, including the zero cofactor. The endpoint quadratic now uses the exact \(X-y\) and \(DS_2\) quotients of
\[
 {\cal H}(X)=C_n(y)\Omega(y)(K_n I+PU)+c_sf_n(y)\Omega(X)I .
\]
These are the same actual non-old roots \(z,w\); the \(DS_2\) cancellation follows from the frame kernels and the explicit \(c_s\). Its old cap is 19, the four minor caps are 20, and the compatibility cap is still 6. In fact the two moment rows have bounds \((5,5,3,3)\) and \((4,4,2,2)\); the correction row has bounds \((7,7,5,5)\), so \(I,U\) have caps 12,14. The third scaled row has cap 19, yielding minor cap \(3+13+19-15=20\). The previous y pads of the signed minors and of the endpoint and compatibility remain valid by the alternating correction. The same leading X b-columns give the binary old-infinity loss of two, hence graph and outer caps 98 and 673.

### Two common resultant facts

For homogeneous binary forms \(D_0,N_0\) of positive pads and \(F,G\) of positive pads, if \(F\in(D_0,N_0)^m,\ G\in(D_0,N_0)^n\), then their padded resultant has the universal factor \(\operatorname{Res}(D_0,N_0)^{mn}\). To see this, give every homogeneous coefficient an independent integral variable, invert the leading coefficient of \(D_0\), and split \(D_0=d_p\prod_j(X-\rho_j)\) in independent roots. Each distinct monic linear prime \(N_0(\rho_j)\) gives by the local factor lemma an \(mn\)-th power in the padded determinant at \(X=\rho_j\). Their product is the graph resultant up to a power of the inverted unit. The quotient is symmetric, so descends by elementary symmetric polynomials. The inverted leading coefficient cannot leave a denominator: the universal graph resultant is not divisible by it (take the binary pair \(S^p,X^q\)). Gauss divisibility therefore gives an integral polynomial identity and allows every specialization, including degrees dropping at infinity. If one pad is too small to contain a term in its ideal power, that whole form is zero and the other positive pad already makes the determinant zero. This identity does not by itself restore a graph-zero physical fibre.

For our \(W,N\), set \(\Delta=-2(3a-5)\Theta\) as above; exact identities are
\[
 \Delta W=C_0g^2+C_1gn+C_2n^2,\qquad
 gN=P_2\Delta W-C_2(P_0g^2+P_1gn+P_2n^2).
\]
The first gives the graph square after excluding factors sharing \(\Delta\). The second also gives a **reciprocal old factor** \(J_\infty^2\), where \(J_\infty=[y^2]g+[y^3]n\). To prove it, use \(t=1/y\) and reciprocal forms in their stated pads. The graph second clock is represented by \(Z=(1+2t)\bar g+\bar n\in(J_\infty,t)\). The endpoint numerator has \(y\)-degree at most five and divides exactly by \(X-y\), so its unshifted coefficients \(T_j\) have degree at most four. The reciprocal endpoint graph numerator is
\[
 V=\bar T_2Z^2+t\bar T_1Z\bar g+t^2\bar T_0\bar g^2\in(J_\infty,t)^2.
\]
The unshifted leading y terms of the \(z^2,z\) compatibility coefficients are \(A_2y,-A_2y^2\), so \(\bar C_1(0)=\bar C_2(0)\) after shifting to \(\nu\). Hence \(\bar W\in(J_\infty,t)\) when \(\Delta\) is a unit modulo \(J_\infty\). With \(c=\bar P_2(0)\Delta/\bar g(0)\), the second identity gives \(\bar g(\bar N-c\bar W)\in(J_\infty,t)^2\). The constant \(\bar g(0)\) is a unit modulo \(J_\infty\), so \(\bar g\) is a unit in this truncated quotient. Subtracting \(c\bar W\) preserves the padded determinant; the local factor lemma proves the square. This also gives the local gain at reciprocal infinity used below.

### Nested graph gain retains the actual first clock in all six roles

Use the two existing normalized correction quadratics \(A,B\) of
\(F_0=R_T(d)R_\tau-R_\tau(d)R_T\), \(F_1=R_T(d)V_T-V_T(d)R_T\);
when \(d=1\) use \(F_0/(a-1)\). Complement these \(d\)-vanishing
kernel models by the adjusted \(R_d,V_j\), \(j\ne T\), with moment
pivots \(R_T(d)P(d),R_T(d)(j-T)\). The old scales are units at an
actual parameter. By the alternating cofactor, \(G\) is an old
multiple of \(A F_1-B F_0\) in these normalizations. Thus \(g,n\)
are linear in \(A,B\) with multiplier degrees zero and one: for \(g\)
use \(b_1-y a_0-y^2a_1\), for \(n\) the affine \(b_0\) column.
This is literal membership in the auxiliary ideal in pads 2,3.

For the endpoint write \(H_n(X)=\sum H_j(y)X^j\). Every \(H_j\)
is linear in \(A,B\) with multipliers of degree at most three.
For a fixed input \(F\), the \(y^3X^3\) corner is
\(-\lambda\Omega_2[X^2]B_F^G\), where \(B_F^G=-G_c I-C_nU\)
in the cofactor scale, and \(\lambda=1\) for \(K_n\), \(2D\) for
\(K_0\). Indeed the two corner identities are
\(C_{n,1}K_{n,2}+c_s[f_n]_3=2H_0\) and
\(-D C_{n,1}+c_s[f_n]_3=-2DG_b\).
Thus the degree loss in \(H_3\) is the syzygy \(B_2A-A_2B\),
with \(A_2,B_2\) the padded leading coefficients. Its reciprocal
in pad one is \(\widetilde A\bar B-\widetilde B\bar A\), where
\(\widetilde A=(\bar A-A_2)/t\) and likewise for \(B\). This earns
the auxiliary ideal also at infinity, without a leading unit.
The shifted endpoint coefficients \(H_3,\ H_2+(3y+4)H_3,\
H_1+(2y+2)H_2+(3y^2+6y+4)H_3\) therefore belong in pads \(4,5,6\).

If \(\Theta_T\ne0\), \(W\) is in both receipt-ideal squares, and
\(N\) is in their product by its displayed formula. At a primitive
\(W\)-root let \(d_1,d_2\) be the minimum valuations of the two
receipt pairs. The generic-combination argument of the [graph gain](#three-exact-factors-using-one-local-counting-rule)
applied to each pair adds:
\(5c_W+\sum(d_1+d_2)\ge2v\operatorname{Res}(g,n)+2v\operatorname{Res}(A,B)\).
Indeed at roots of either generic combination the corresponding
local square representation gives twice the valuation of its
other receipt; the product formula pays the contents since \(7\ge4\).
Both projective charts are needed here. The product representation
gives \(v(N)\ge d_1+d_2\) at the roots of \(W\).

At \(G_d=0\) use \(I=(G_d,y-d)\). Both corrections vanish on
this centre and each endpoint multiplier gains \(I\) from
\(C_n,f_n\). Hence \(W\in I^2\) and \(N\) pays one extra root
depth there, buying \(2v(G_d)\). At reciprocal \(J_\infty=0\)
the preceding identity buys \(2v(J_\infty)\): there \(W\) has
order one and \(N-cy^2W\) has order two, with both receipt
minima zero on the reciprocal class since \(g_2=[y^2]g\) is a
unit. The replay tests \(g_2,\Theta_T\) at every real reciprocal
box. These gains add even at simultaneous old zeros, with
content left over since \(9>5+1+2\). If content is zero, the
actual common first-clock root gives the strict gain instead:
it is finite, not \(d\), and \(g(y)\ne0\) puts both receipt
minima at zero there. Locally on allowed old parameters the
auxiliary norm has eligible factor \(G_d K\); hence the two
norm squares and these gains account for the entire core
denominator, with strict excess at every actual common root.
Only \(\Theta_T=0\) is restored, via the unchanged offset test.

For specialization of the old degree calculations one can deform the
head moments from their sealed values in independent generic directions.
In the deformation valuation, each old-parameter denominator has Gauss
valuation zero since it is not identically zero at the sealed head
(the replay separates it at the interpolation samples). An exact
generic polynomial quotient is then integral by Gauss multiplicativity
and specializes with the same degree cap. No physical coprimality or
generic leading term is needed.

### Changed old-pole factors and the real cover

The shared H profiles add depth at \(a=2\) for unused \(a\).
At \(G_a=-C_n(a)/(a-2)\) the correction and \(f_n(y)\) have
first order at \(y=a\), giving one and six in the graph and outer norms.
The \(3a-5,\Theta\) factors are unchanged.

At \(E_b\) the common interpolation pole is at \(b\). The degree-two polynomial \(f_n(y)/(y-b)\) modulo \(E_b\) is monic after a unit factor. In its local ideal the G frame kernel \(I=X-1,\ U=-K_n/(X-b)\) kills the moments and correction, so the residual G row is proportional to the same interpolation pole and the endpoint coefficients also vanish. For the normalized minors first subtract the pole multiple of the X row from the R row and divide by \(E_b\); the X/G proportionality survives in this ideal. Thus the graph gains \(E_b^2\) and both outer rows are in the square of the ideal, giving \(E_b^8\). At \(R_1(a)=0\) the \(G\) cofactor becomes proportional to \(R_1\) modulo its quadratic \(B_{R_1}(y)\), giving \(R_1(a)^2\) in the graph.

Consequently the graph quotient by \(H^5(a-2)(3a-5)^2\Theta^2G_a E_b^2R_1(a)^2\) has degree 38. The outer divisor is
\[
 H^{27}(a-2)^6(3a-5)^2\Theta^2G_a^6 E_b^8 R_1(a)^4 B_{38}^2 J_\infty^2 ,
\]
The normalized corrections of the shared \(F_0,F_1\) have old caps 12,10 and norm cap 44. Their exact factor is \(H(a-1)^2(a-2)G_a E_b^2R_1(a)^2\): the first model has its \(a-1\) factor, the \(a=2\) centre meets \(a\) to order one, and both interpolants vanish there. The two old quadratic pole reductions give the squares. The residual \(K_{16}\) supplies its additional square by the nested graph argument, leaving degree 277. The generic modular witness checks the degree and old factor guards, not physical genericity.

The third comparisons are the same paid alternatives at old \(a\) and non-old \(w\). With \(P=Q/(X-a)\), after scaling \({\cal H}\) by \(1/(DS_2)\) the w bracket uses \(\mathcal M(P{\cal H}/(DS_2))-3 f_n\mathscr D(\widehat G)/(DS_2)\), since \(c_s/K_n(a)=-3\). Their old caps are 40,60 and y caps 6,11. The union of third reads is needed, including when \(V_z=0\).

The unchanged degree-277 cover uses 490 nodes and gives 141 core boxes. Their joint covers and those of the two \(\Theta\) boxes are empty.

Run \(\texttt{sdirk16-affine-linked-terminal-one-third-replay.py --graph-b}\) for the small rank guard, then \(\texttt{sdirk16-affine-linked-terminal-one-old-a-exclusion.py --penultimate-b}\) for the shared old-frame cover. Both commands use the same tracked sealed head and providers; no root boxes are stored.

## Regular linked affine zero-mask side terminal \(a\), penultimate \(1\)

Keep the preceding real, regular affine, linked, sealed width-sixteen zero-mask hypotheses, including the same guards and two non-old starts. Now the actual terminal is \(T=a\), the penultimate is \(\tau=1\), and the unused old label is \(d_0=b\). The two middle orders \((b,w)\), \((w,b)\) are both impossible. This is a separate side role, not an interchange of old labels and not the sole-mask result.

### The actual terminal and rank

In the paid cubic third-zero comparison use the actual \(R=R_a\). Its corrected line is \(Z=(\mathcal E(R)-e_a/q_a)/\beta\); thus the terminal-unit term in (8) is at \(i=a\), not \(i=1\). The same equation is necessary if the third live row is non-old \(w\) with zero gain from \(z\): the two primitive means then vanish at \(y,z,w\), allowing the three actual old isolators. The two cubics at old \(1,b\) have old caps 16 and again give the exact \(18,10,5\) centre factors in the padded Bézout determinant. Degree 96 reduces to 63; 29 complete old boxes give 81 first-clock lifts, all cut by another paid wedge with strict margin \(>2^{-17}\). If old \(b\) is third instead, the already proved legal adjacent swap excludes a zero \(b,z\) entry directly. These uses respect the physical third site; in particular they do not assert a nonzero \(w,z\) entry when \(w\) is fourth.

Keep \(P=Q/(X-b)\) and replace the second moment mark by
\(\Delta_a(F)=\mathcal M((X-a)\mu F)\). The actual homogeneous \(G\) has true mean supported on \(1,a\) and no pure correction. Its strict primitive change is supported at the terminal \(a\), so the mark is paid there. The moment kernel is \(\operatorname{span}(R_a,R_1,V_a)\): the complementary witnesses are \(R_b\) for the first moment and \(V_1\) for the second. The previous \(R_a(b),\omega,\beta\) guards give the same two rank cuts in this kernel. Both possible third gains are nonzero, so a rank loss in the early pencil again makes \(F_1-rf\) satisfy the two paid moments, with \(r=(z-y)V_z/\delta\). Here \(\delta\ne0\) is the linked input; \(V_z\ne0\) is not needed. The Cramer old degrees are eight. The exact centred \(H^2\) factor in the rank-loss cross-minor is unchanged: the two linear moment equations in the coefficients of \(K_n,XK_n\) have the same old-pole unit determinant, now using \(\Delta_a\), by the identity for \(c_s f_n+C_nK_n\). The degree-eight Cramer denominator has no real zero. The reduced rank projection has degree 20, with six complete old lifts cut by the actual cardinal row using \(R_a\) with margin \(>1/8\). Thus \(g=k_2\ne0\) at a real frame in this role.

### The shared graph, with the correct side normalization

Use \(G=(X-b)(K_0I+PU)\) as in the terminal-one unused-\(b\) frame. Its cofactor changes in the \(\Delta_a\) row and not in the exact correction row. Its model interpolation and affine early terminal row now use \(R_a\) at all three old labels. The exact common minor divisor is \((a-1)^2DS_2^2E_b\) as in the unused-\(b\) frame: the \(S_2\) frame kernel kills the correction independently of the moment mark, and at \(E_b=0\) the X/R normalized rows still share the same old-b interpolation pole. The endpoint numerator uses the same \(X-y\) and \(DS_2\) divisions. With the increased old bound in the second moment row \(I,U\) have caps 10,9; the G row has cap14, and \(R_a\) raises the scaled terminal row cap to15. The normalized minors thus have cap20, the endpoint cap17, the compatibility cap8, and all y pads are unchanged. The same top X b-columns give the binary infinity loss of two, yielding old graph and outer caps 98 and 673.

Put \(\Theta_a=(H/D)B_{R_a}'(a+1)\) (old degree six). The shared H
profiles have no extra depth for unused \(b\). The \(G_b,3a-5,\Theta_a\)
factors and the common graph quadratic at \(R_a(b)=0\) are as above. Thus the graph quotient after
\[
 H^5(3a-5)^2\Theta_a^2G_b R_a(b)^2
\]
has degree 39. Its square and \(R_a(b)^4\) enter by the shared universal graph factor. The shared reciprocal proof gives \(J_\infty^2\) with old degree 20, since the unshifted endpoint still has y-degree at most four in each z coefficient.

The shared \(b\)-vanishing \(F_0,F_1\) correction rows divide exactly by \(E_b\) and have old caps 9,10, so their norm cap is 38. Its exact old factor is \(H(a-1)^2G_bR_a(b)^2\) by the H and \(G_b\) centres, the first model's \(a-1\) factor and the terminal-ratio quadratic. There is no \(a-2\) coincident centre or separate \(E_b\) norm factor. The nested argument pays the extra square of residual \(K_{15}\). The complete old outer divisor is
\[
 H^{27}(3a-5)^2\Theta_a^2G_b^6 R_a(b)^4 B_{39}^2 J_\infty^2 K_{15}^2 ,
\]
leaving degree 307.

### Real cover

The direct paid comparisons use \(P=Q/(X-b)\) on the actual terminal and penultimate \(a,1\), with \(R=R_a\). The non-old read uses the same exact \(\Xi\) quotient at \(b\). Its raw old cap 70 loses the common \(-DS_2^2\) scale; the caps are 42,63 and y caps 6,11.

The unchanged degree-307 projection has 137 core boxes in 470 nodes. Their joint covers and those of four \(\Theta_a\) boxes are empty for both physical third placements.

Run \(\texttt{sdirk16-affine-linked-terminal-one-third-replay.py --side-a-penultimate-one}\) and \(\texttt{sdirk16-affine-linked-terminal-one-old-a-exclusion.py --side-a-penultimate-one}\). The shared options use the same sealed head and contain no stored root boxes. No other side or non-old penultimate role or unrestricted stage count follows.

## The remaining regular linked affine zero-mask roles with old penultimate

Keep the real ordinary order-ten sealed width-sixteen, regular affine,
linked zero-mask physical chart and the prior true feed, isolation,
nonzero-share/adjoint, distinctness and defect hypotheses. Both starts
\(y,z\) are non-old. Write \(T\) for the old terminal, \(\tau\) for its
old penultimate, and \(d\) for the remaining old label. The three
remaining choices below are impossible. In each row the middle order
is either \((d,w)\) or \((w,d)\).

| \(T\) | \(\tau\) | \(d\) | Replay option |
| --- | --- | --- | --- |
| \(a\) | \(b\) | \(1\) | \(\texttt{--side-a-penultimate-b}\) |
| \(b\) | \(1\) | \(a\) | \(\texttt{--side-b-penultimate-one}\) |
| \(b\) | \(a\) | \(1\) | \(\texttt{--side-b-penultimate-a}\) |

### Literal terminal and actual early rank

In every row use \(R=R_T\), \(P=Q/(X-d)\) and the actual
\(\Delta_T(F)=\mathcal M((X-T)\mu F)\). The genuine endpoint combination
\(G\) is supported on \(T,\tau\) with its pure correction removed, so its
strict primitive change is supported at \(T\). The two paid moment
rows have kernel \(\operatorname{span}(R_T,R_\tau,V_T)\); the complementary
pivots are \(P(d)\) on \(R_d\) and \(1-T\) on \(V_1\). The existing
\(\beta,R_T(d),\omega,P_2\) guards apply.

If \(d\) is actually third, use the established adjacent swap to rule out a
zero tap from \(z\). If \(w\) is third with zero \(z\)-tap, the two paid
strict primitive reads are supported only on old labels; the old isolators
in (8) apply with the terminal-unit term at \(i=T\). This argument does not
use which old label is penultimate. The existing terminal-\(a\) replay
gives 29 old boxes and 81 first-clock cuts \(>2^{-17}\). At \(T=b\) the
unit term is at \(b\), not \(1\) or \(a\). The normalized \(1,b\) cubics
still have old cap 16: the possible extra leading coefficient at \(b\)
comes only from the model-independent unit term. Its exact \(E_b\)
division holds since at that pole \(K_n(b)=f_n(b)=0\) and
\(\mu((X-y)K_n)+\mu^2K_n=(X-y-2)f_n-K_n\).
The same \(18,10,5\) centre factors leave degree 63 from the padded
degree 96. The 37 old boxes give 111 first-clock cuts \(>2^{-18}\).
No claim about the tap into a fourth \(w\) is needed.

Rank loss now implies the two Cramer equations on
\(\mu((X-y)K-r\mu K)\) with this \(P,\Delta_T\), since the actual
third gain is nonzero. The linked response \(\delta\ne0\) permits
\(r=(z-y)V_z/\delta\), including \(V_z=0\). The two old-pole units and
the unchanged identity \(c_sf_n+C_nK_n=2HQ\) give the exact \(H^2\)
factor in the affine cross-minor as above. For \(d=a\), the degree-eight
Cramer denominator has no real zero; the reduced degree-20 cover
has six actual \(R_b\) cardinal cuts \(>2^{-8}\). For \(d=1\), the
degree-nine denominator has one pole box in each role. Its numerator
separates by \(>1/8\) at \(T=a\) and \(>2^9\) at \(T=b\). The reduced
degree-23 cover gives respectively 11 and nine actual cardinal cuts
\(>2^{-6}\), always with the literal terminal interpolation.
Thus the early pencil has rank three and \(g=k_2\ne0\) at a frame.

### A shared polynomial frame, with the exact unused-1 normalization

Use \(G=(X-d)(K_n I+PU)\); then \(F_G=2D(X-d)I\) and \(U_G=-U\).
The correction row is \((2H(y-d),2Hy(y-d),C_n(y),yC_n(y))\).
At \(D=0\) the frame kernel \(I=X-b,\ U=2(3a-5)(X-d)\)
kills the two moment rows and correction; the endpoint numerator
has the same \(D\) factor. For \(d=a\) the \(S_2=0\) frame kernel
\(I=X-1,\ U=-K_n/(X-b)\) gives the usual \(S_2\) factor.
Use the exact minor divisor \((a-1)^2D^2S_2^2E_b\), and endpoint
divisor \(DS_2(X-y)\), in that row.

When \(d=1\), \(P=(X-a)(X-b)\) and
\(K_n=k_2^*P+S_2L_s\), \(k_2^*=[X^2]K_n\),
\(L_s=-D-(3a-5)(a-3)(X-a)\), by the old values at \(a,b\).
Also \(2H(X-1)-k_2^* C_n\) is divisible by \(S_2\), by reducing
\(c_sf_n+C_nK_n=2HQ\) and cancelling monic \(P\).
The coordinate change \((I,U)\mapsto (S_2I,U+k_2^*I)\) keeps
both moment rows and the normalized correction polynomial.
For signed cofactors it gives \(I=S_2I'\),
\(U=S_2^2U'-k_2^*S_2 I'\), where \(I',U'\) are the new cofactor
coordinates. Thus the original G row and endpoint numerator
have \(S_2^2\) as a factor: also use \(c_s=3DS_2\) in the primitive
and second endpoint terms. Relative to the usual frame remove
one more \(S_2\) from each of the normalized minors and endpoint.
This proof is independent of which of \(a,b\) is terminal.

The old coefficient caps are as follows. The common y pads
and the leading \(X\) b-column relation \(2n_\infty=(y-5)g_\infty\)
are unchanged. The common leading binary factor of pad two gives
the two-unit loss at old infinity in the last two columns.

| Remaining old \(d\) | \(I,U\) caps | G row | Terminal row | normalized minors/endpoint/compatibility | graph/outer caps |
| --- | --- | --- | --- | --- | --- |
| \(a\) | \(13,15\) | 20 | 15 | \(23,20,8\) | \(113,769\) |
| \(1\) | \(13,14\) | 19 | 15 | \(20,18,8\) | \(98,680\) |

### Shared centres, kernel factors, and exact restoration

Set \(G_d=G_a=-C_n(a)/(a-2)\) for \(d=a\), and
\(G_d=G_1=4a^2-7a+1\) for \(d=1\), with
\(C_n(1)=(a-3)S_2G_1\). At \(G_d=0\) centre at \(y=d\).
The correction row and \(f_n(y)\) have first ideal order;
the graph and outer orders are one and six. The nested gain
retains physical roots on this eligible factor.

At \(E_b=0\) both shapes have \(P\) divisible by \(X-b\).
Write \(P=(X-\ell)(X-b)\) and take
\(I=X-\ell,\ U=-K_n/(X-b)\) in the residue. In the local
quadratic ideal generated by \(E_b\) and \(\rho=f_n/(X-b)\bmod E_b\)
this kills the moment and correction rows, and \(\widehat G\) vanishes.
The leading coefficient of \(\rho\) and \(J(XK_n)(b)\) are units
modulo \(E_b\). Subtract the proportional old-b pole part of the
terminal model row against the X row, and divide by \(E_b\) before
using the X/G pole proportionality in the normalized minors.
Both graph minors and the endpoint coefficients then belong to that
ideal. Thus \(W,N\) have order two by the exact \(\Delta W\)
identity and their definitions. The monic quadratic factor lemma
gives the graph power \(E_b^2\) and outer power \(E_b^8\).
This old pole is forbidden, not restored.

Use the shared H profiles: extra depth at \(a=2\) for unused \(a\), or at \(a=3\) for unused \(1\).

Put \(\Theta_T=(H/D)B_{R_T}'(a+1)\).
The already proved \(3a-5,\Theta_T\) quadratics and the terminal
ratio \(R_T(d)\) use the same local graph argument. The graph
residual \(B\) comes after dividing
\[
 H^5(a-a_*) (3a-5)^2\Theta_T^2G_d E_b^2R_T(d)^2,\qquad
 a_*=2\ (d=a),\quad a_*=3\ (d=1).
\]
Use the graph square and the reciprocal \(J_\infty^2\) as in the
preceding roles. The endpoint unshifted coefficients still have
y-degree at most four. The reciprocal restore removes only the
two exactly vanishing leading y coefficients.

For the further kernel component use
\(F_0=R_T(d)R_\tau-R_\tau(d)R_T\) and
\(F_1=R_T(d)V_T-V_T(d)R_T\).
When \(d=1\) first divide \(F_0\) by \(a-1\); the divided
\(R\)-pair exterior has old coefficients \(1,a+b,ab\) up to
orientation. The normalized correction quadratics have exact
degree caps and norm factors below. The \(d=a\) first correction
retains the explicit \(a-1\) factor; for \(d=1\) the improved
\(a=3\) correction orders use \(F_i(1)=0\) in the old interpolants.

| \(d\) | \(B,J_\infty\) degrees | correction caps | exact factor of their padded norm | residual \(K\) |
| --- | --- | --- | --- | --- |
| \(a\) | \(45,23\) | \(12,13\) | \(H(a-1)^2(a-2)G_a E_b^2R_T(a)^2\) | 18 |
| \(1\) | \(41,20\) | \(8,9\) | \(H(a-3)G_1 E_b^2R_T(1)^2\) | 15 |

The same two-chart argument supplies the \(K^2\) factor.
The generic degree and old factor witnesses still use the literal
\(T,\tau,d\) and specialize to the exact sealed head.

The exact outer divisor is therefore
\[
 H^{27}(a-a_*)^6(3a-5)^2\Theta_T^2G_d^6 E_b^8
 R_T(d)^4 B^2 J_\infty^2 K^2 .
\]
As above only \(\Theta_T=0\) is restored.

### Paid third alternatives and exact real covers

Use the actual unused old label \(d\) in (9)–(10) and \(R_T\)
throughout. With \(F_G=2D(X-d)I\), the scaled cubic uses
\(c_s f_n/K_n(d)\) in the correction term: \(-3f_n\) at \(d=a\),
or \(3S_2 f_n\) at \(d=1\). Give both the cubic and \(\widehat G\)
the same further quotient, \(DS_2\) or \(DS_2^2\) respectively.
The old caps of the two direct paid reads are \(45,66\) for \(d=a\)
and \(38,58\) for \(d=1\); y caps are \(6,11\).
An actual pair must satisfy the union of the two third comparisons,
not their intersection.

| \(T,\tau\) | reduced degree | Bernstein nodes | core old boxes | \(\Theta_T\) boxes | total |
| --- | --- | --- | --- | --- | --- |
| \(a,b\) | 302 | 372 | 114 | 4 | 118 |
| \(b,1\) | 337 | 544 | 175 | 4 | 179 |
| \(b,a\) | 302 | 398 | 132 | 4 | 136 |

Every joint directed first-clock cover on these old boxes is
empty. There are no second-clock lifts, unresolved pivots or
tails. Run both \(\texttt{sdirk16-affine-linked-terminal-one-third-replay.py}\)
and \(\texttt{sdirk16-affine-linked-terminal-one-old-a-exclusion.py}\)
with the matching option in the first table. All modes share
the existing sealed head, projection and directed-cover routines;
the six core and offset computations are unchanged. The
[previous shared replay](https://github.com/dzhang314/RKResearch/blob/17e701b78b374c8157b4413d346851d2f76df221/ai-generated/upper-bounds/real-algebraic/sdirk16-affine-linked-terminal-one-old-a-exclusion.py)
preserves the 216 additional explicit restore boxes.

Together with the preceding cases, this excludes the stated
**regular affine linked zero-mask chart when the terminal and
penultimate are both old**. A non-old penultimate, other mask
inventories, singular old families and unrestricted width are
outside this conclusion. This is a written exact-arithmetic
result, not a Lean certificate.
