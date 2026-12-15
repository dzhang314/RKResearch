# A complementary old terminal cannot follow a new first and an old second clock

**Result.** In the stated real fixed-head causal physical width-16 SDIRK10 chart with \(M\mathbf g\ne0\), no nonzero length-three pure vector in the mean kernel, and complementary old clocks \(b=4-a,\ t=0\), suppose the first live clock is new, the second live clock is old, and the terminal clock is old. This case is impossible, for either kind of penultimate clock. This does not exclude an old first live clock, a new second live clock, or the affine old family.

The shared old-null argument permits at most one mask. The [off-endpoint mask case](SDIRK16-OLD-TERMINAL-OFF-MASK.md) is already excluded. Under the early chronology, the second old label cannot be masked: its two pure input reads vanish and the only earlier contribution has zero tap into the masked mean. This gives a zero second coordinate on the nonzero old-null pure mean line, contrary to the mask condition. For a nonzero correction factor \(C(z)\) at the second clock, the first two sections exclude the terminal mask and the zero-mask or penultimate-mask cases. The last section treats \(C(z)=0\), using the same two consumers evaluated at the actual exceptional first clock. The unrestricted real bound stays **15–17**.

## Masked old terminal after a non-old first and an old second

**Scope.** Keep the fixed-head, real causal physical six-site
SDIRK10 chart with three old clocks preceding the six live
representatives, nonzero mean \(M\mathbf g\), and no nonzero
length-three pure mean-kernel generator. In this companion
\(b=4-a,t=0\), the first live clock \(y\) is outside the old
labels, and the second clock \(z\) is an unmasked old label
with \(C(z)\ne0\). If the terminal \(T\) is the single
masked old label, this chart is impossible for both old and
non-old penultimate clock \(\tau\). No other chronology,
affine old family, or width-16 theorem is claimed here.

### A shared proportionality for the last two column models

Use the same actual paid spaces, clock normalization, scalar
moment functional \(\mathcal M\), and grouped unit triangular
primitive \(S\) as in the complementary companion. Write
\(u=M\mathbf g\), \(D_i u_i=\lambda\ne0\), and
\(Q=(X-1)(X-a)(X-b)\). Let \(K\) be the old interpolation
polynomial for \(\mathbf g\), and define
\[
 \mathbf V=E K-u,\qquad
 \gamma Q=JK+(C-1)K,\qquad
 \mathbf Z=(XS-SX-S^2)\mathbf V.
\]
The same old-null input and transport calculations as in the
generic complementary companion show that \(\mathbf Z\)
is an old-null pure mean through length four. It is nonzero
because the first row has
\(V_y=\gamma Q(y)/C(y)\ne0\) and \(Z_y=-V_y\).
The old-null pure space through length four is one-dimensional.

Here is a common way to construct a vector in that space.
For any actual old-null input through length four with model
\(R\) and mean \(\mathbf v\), define \(F_R\in\mathcal P_2\)
by \(F_R(i)=R(i)/g_i\) at the three old labels. All old
\(g_i\) are nonzero in this complementary family: they
are \(1/2,s,s\), where \(s=g_2\ne0\).
Subtract the literal evaluation of \(R\) from the physical
input, then add \(F_R(X)\mathbf g\). The result is pure,
of length at most four, and old-null. Its mean is
\[
 \mathbf W_R=\mathbf v-ER+u\,EF_R.
\]
Thus \(\mathbf W_R\) is proportional to \(\mathbf Z\),
including when \(\mathbf W_R=0\). This uses no assumption
about either endpoint. If the input's coefficient of the
pure mean-kernel generator is zero, the corrected pure vector
is \(p(X)\mathbf g\) of degree at most two, so its three
old zeros force it to be zero.

Apply the construction to the normalized terminal input,
with mean \(\mathbf e_T/q_T\) and model \(R_T\). At the
first and second live rows its mean vanishes. At the
unmasked old row \(z\), \(W_{R_T,z}=-V_zF_{R_T}(z)\).
The second grouped row reads only the first one; its
commutator entry is \(-A_z V_z\), where
\(A_z=1+(z-y-2)C(z)\).
Since \(V_z\ne0\), the cross multiplication with the first
row's commutator entry gives
\[
 A_z W_{R_T,y}/V_y+F_{R_T}(z)=0. \tag{1}
\]
There is no division by a terminal read or a commutator
entry at \(z\). In particular there is no dependence on
the model's kernel coefficient being nonzero.
The same necessary equation applies to any endpoint input
supported after the first two live rows.

### A small unilateral root cover

The paid \(XV\) gate of the generic complementary companion
does not use where an endpoint lies: its row elimination
uses only \(Z_y=-V_y\) and \(Z_z=-A_zV_z\).
It excludes \(z=1\), and gives \(y=(2z+1)/3\) when
\(C(z)\ne0\). The two other old values are symmetric, so
rename \(z=a\), \(b=4-a\); then \(T\) is \(1\) or \(b\).
Write \(r=a(4-a)\) and \(s=(r-2)/2\). For a model \(R\)
put
\[
 F_R^\#=\operatorname{rem}_Q R+R(1)(X-a)(X-b),\qquad
 U_R^\#=\frac{K F_R^\#-sR}{Q}.
\]
These are respectively quadratic and affine, since
\(1+(X-a)(X-b)\) is \(s/K\) on all three old labels.
Consequently \(F_R^\#=sF_R\).
Set \(H_x=3s C(x)\) and \(B(R)=H_y U_R^\#(y)-F_R^\#(y)\).
As \(V_y=Q(y)/H_y\), one has \(\mathbf W_{R,y}/V_y=B(R)/s\)
when \(\mathbf v_y=0\).
The polynomial form of (1) is now just
\[
 (3s+(a-y-2)H_a)\,B(R_T)+3s F_{R_T}^\#(a)=0. \tag{2}
\]

The replay expands its left side for each \(R=X^j\),
\(0\le j\le4\), over \(\mathbb Q[a]\). It checks exact
divisibility by \(a^2-4a+2=-2s\) and degree six of every
quotient. The collected cut after inserting \(R_T\) thus
has degree at most six for \(T=1\), or eight for \(T=b\),
because each coefficient of \(R_T\) is quadratic in \(T\).
The exact directed full-real cover has six and eight boxes,
respectively. The replay separates old and first live
clocks, \(s\), \(C(a)\), and \(C(y)\) on all frames.
The clock cover alone does not require an old endpoint
to be masked: it only requires \(T\) old and the second
old label unmasked under the given complementary ingress.

### A mask eliminates the penultimate model

For \(T\) masked the normalized penultimate input, of mean
\(\mathbf e_\tau/q_\tau\) and model \(R_\tau+\eta V_T\),
has zero mean at that mask. Its pure mean-kernel coefficient
is therefore zero. The corrected vector just constructed
vanishes, so its model \(R=R_\tau+\eta V_T\) must
satisfy \(B(R)=0\) at the first row.
It also satisfies \(R(a)=0\): the second row is unmasked
and has zero penultimate mean. If \(\tau\) is outside the
old labels, \(R(d)=0\) as well, where \(d\) is the old
label other than \(a,T\).

For old \(\tau\), it must equal \(d\). Eliminate \(\eta\)
between \(B(R)=0\) and \(R(a)=0\) by cross multiplication
and evaluate at \(\tau=d\). For non-old \(\tau\), cross
multiply \(R(a)=0\) with both \(B(R)=0\) and \(R(d)=0\);
the two resulting degree-at-most-two polynomials in
\(\tau\) must have a common root. The padded quadratic
Sylvester determinant is therefore zero even on a
specialization dropping a leading coefficient. No
division by a penultimate model value is involved.
The exact replay separates all fourteen old-penultimate
cuts by more than \(2^9\), and all fourteen determinants
by more than \(2^{38}\). There is no need to solve for
the remaining live clocks, the masses, or any strict taps.

Run the sibling `sdirk16-nonsparse-masked-terminal-second-old.py`
against the existing complementary provider and its sealed
head. This is an exact replay of a written chart exclusion,
not a Lean certificate or a new global stage-count bound.

## Old terminal without a mask off the endpoints, in the complementary early-old chart

**Scope.** Keep the ordinary order-ten real fixed-head
causal physical chart with \(M\mathbf g\ne0\), no pure
length-three mean kernel, and \(b=4-a,t=0\). The first live
clock \(y\) is outside the old labels; the second clock
\(z\) is old with \(C(z)\ne0\). Here \(T\) is old.
This companion excludes the zero-mask case for either
type of \(\tau\). The same proof permits a mask at
an old \(\tau\). The terminal-mask and off-endpoint mask
proofs are separate; together these exhaust the terminal-old
mask inventory in this chronology. This is not a global
width-16 exclusion.

### What the first two rows buy

A mask cannot occur in the second live row. Its \(V_z\)
and \((S\mathbf V)_z\) would both vanish; as the row
has only one earlier strict tap, \(Z_z=0\) by its
commutator formula. But a nonzero old-null pure mean
has nonzero value at a mask, by the old-null equation
at that site and the fact that all old \(g_i\ne0\).
Thus the shared masked-terminal companion's \(XV\)
gate and unary root cover apply before any endpoint
mask assumption: \(z\ne1\); relabel \(z=a\);
\(y=(2a+1)/3\); and the old terminal \(T=1\) or \(b\)
has six or eight exact root boxes, respectively.
Let \(d\) be the remaining old label other than \(z,T\).

Reuse the shared corrected vector construction for a
model \(R\) with \(F_R(i)=R(i)/g_i\) on the old labels.
For inputs supported after the first two live rows,
write \(\mathcal K(R)\) for the linear second-row
polynomial (2) of the companion, and \(B(R)\) for its
scaled first-row value
\(s W_{R,y}/V_y\). Both are linear in the model.
The replay separates \(\omega=\mathcal K(V_T)\) and
\(b_T=B(R_T)\) on every frame. The penultimate model
multiplied by \(\omega\) is therefore
\[
 R^h_\tau=\omega R_\tau-\mathcal K(R_\tau)V_T.
\]
Form the model
\[
 G=b_T R^h_\tau-B(R^h_\tau)R_T.
\]
Its associated mean is
\(b_T\omega\,\mathbf e_\tau/q_\tau
 -B(R^h_\tau)\mathbf e_T/q_T\).
Its corrected pure vector vanishes: the first coordinate
vanishes by construction, and the old-null pure mean
line has nonzero first coordinate. Hence the associated
mean is also \(EG-u\,EF_G\), including at both endpoints.

### Recover at most two third live labels

If \(\tau\) is non-old, the unmasked old site \(d\)
has zero associated mean. It follows that \(G(d)=0\).
This is quadratic in \(\tau\) and vanishes identically
at the forbidden value \(\tau=T\): at that value
\(\mathcal K(R_T)=0\), so \(R^h_\tau=\omega R_T\) and
\(G=0\). The replay separates the quadratic coefficient
and uses the single root of the exact quotient by
\(\tau-T\). The sixth clock \(w\) is fixed by scalar
precision on the other five. The actual divisor is
nonzero by evaluating their hull at the sole omitted
clock. The third live row can only be \(d\) or \(w\).

If \(\tau\) is old, it equals \(d\). Let
\(P=X^2+p_1X+p_0\) be the hull of the two remaining
non-old clocks, so \(B_6=Q(X-y)P\).
The known associated mean at \(T\) gives
\[
 (D_T-\lambda/g_T)G(T)+B(R^h_\tau)B_6'(T)=0.
\]
With \(\lambda=-D_y(JK-K)(y)/C(y)\), this is linear
in \(p_0,p_1\); so is \(\mathcal M(B_6)=0\).
The replay separates their two-by-two determinant.
One discriminant is strictly negative; all other
cases give two distinct real candidates for the third
row, and all distinctness and cardinal guards separate.
No condition at \(\tau\) requiring it to be unmasked
has been used.

### Third-row transport with both earlier inputs zero

Put \(f=(X-z)K+(z-y)Q/H_y\), with \(H_y=3sC(y)\).
The actual paid old-null input with this model has
mean \(\mathbf w=E f-(X-z)u\). It is the combination
\((X-z)\mathbf V+(z-y)E Q/H_y\), and vanishes at the
first two live rows. It costs at most length three;
one primitive to model \(Jf\) is still paid.
Correct the primitive by its old interpolation as in
the companion. The corrected mean
\[
 S\mathbf w-E(Jf)+u\,EF_{Jf}
\]
lies on the old-null pure line. Its first coordinate
is \(V_y B(Jf)/s\), so it equals
\(B(Jf)\mathbf W_{R_T}/b_T\).
At any actual third clock \(j\), the primitive takes
the same value as \(\mathbf w\), since the first two
entries of \(\mathbf w\) vanish and the grouped diagonal
is one. This yields the cut
\[
 b_T\{(Jf-f)(j)+u_j(j-z-F_{Jf}(j))\}
   + B(Jf)\{u_jF_{R_T}(j)-R_T(j)\}=0.
\]
This uses one actual paid primitive and does not
reconstruct the strict taps.

The exact replay uses fourteen non-old and thirteen
old penultimate fibers (the other old discriminant is
negative). The 28 and 26 third-row cuts are separated
by more than \(2^3\) and \(2^6\), respectively. It
depends only on the sibling masked-terminal companion,
which in turn shares the existing sealed head.
This is a written proof with exact directed arithmetic,
not a Lean theorem or a new unconditional stage bound.

## Complementary old terminal when the old second row has C=0

Retain the fixed-head real SDIRK10 chart and complementary
old family of the two preceding old-terminal companions.
Assume that \(M\mathbf g\ne0\), no nonzero pure vector
through length three lies in the mean kernel, the first live
\(y\) is outside the old labels, the second \(z\) is old,
and the terminal \(T\) is old. This companion excludes
the remaining \(C(z)=0\) case without changing the other
mask, stage, or order qualifications.

A mask at the second row is already impossible by the paid
commutator argument. Since \(C(1)\ne0\), rename \(z=a\) and
\(b=4-a\), and let \(T\) be either \(1\) or \(b\).
At an old value \(x\), \(JK(x)+[C(x)-1]K(x)=0\).
Thus \(C(a)=0\) implies
\[
 a^3-9a^2+18a-6=0 .
\]
Its three real root boxes and the two terminal choices
give six frames.

Use the shared terminal-corrected pure mean construction
without replacing \(y\) by the generic formula. In
equation (2) of the masked-terminal companion, \(H_a=0\),
so the necessary gate in \(y\) is
\(B(R_T)+F^\#_{R_T}(a)=0\). It is quadratic: \(H_y\)
and \(U^\#_{R_T}\) are affine and \(F^\#_{R_T}\) is
quadratic. Its exact forbidden root is \(y=a\), because
at that point \(H_a=0\) and the two evaluations of
\(F^\#_{R_T}\) cancel. The replay checks the quadratic
coefficient and obtains the only possible noncolliding
\(y\) from the linear quotient. It separates \(C(y)\)
(which is nonzero by the first-row calculation in an
actual chart) and all four currently known clock
differences.

Everything thereafter is the same paid argument as on
the generic frames. For a mask at \(T\), use the two
penultimate model cuts from the first companion. For
zero masks or a mask at old \(\tau\), use the lift and
third-row cuts from the second companion. A mask at
neither endpoint is excluded in the earlier off-mask
proof, which allowed either type of second row. Thus
all mask placements in this chronology are covered.
There are no negative discriminants on the six new
frames. The six old and six non-old terminal-mask
cuts separate by \(2^{12}\) and \(2^{49}\), respectively;
the 12 and 12 paid third-row cuts separate by \(2^6\)
and \(2^5\).

The replay generalizes only the two existing helpers:
their bracket takes an optional specified first \(y\),
and their existing loops call one-frame functions now
also used by the exceptional runner. Nothing introduces
a new head or depends on a fit of any strict tap.
Run the two generic companions first and then
`sdirk16-nonsparse-old-terminal-zero-second.py`.
These are scoped exact chart exclusions, not Lean
certificates. In particular an old first row or a
non-old second row with old terminal is not handled.
