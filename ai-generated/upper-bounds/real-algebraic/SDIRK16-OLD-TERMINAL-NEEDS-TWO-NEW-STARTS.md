# An old terminal requires two new initial live clocks

**Result.** In the real, ordinary order-10, width-16 fixed-head causal physical chart with nonzero mean defect and no length-three pure mean kernel, if the terminal live clock is one of the three old labels, both of the first two live clocks must be outside that set. This covers both old families and all allowed mask and penultimate types in the covered chronologies. It is a necessary condition on this chart, not an unrestricted exclusion of width 16.

The [weighted mean argument](SDIRK16-NONZERO-MEAN-NO-EARLY-KERNEL.md) gives the two old families and makes the nonzero second component automatic. With a new first live clock and an old second, apply the [complementary proof](SDIRK16-COMPLEMENTARY-OLD-TERMINAL-EARLY-OLD.md) or the affine proof below. With an old first clock, the second clock is either old or new; the final two sections treat these separately. The [off-endpoint mask exclusion](SDIRK16-OLD-TERMINAL-OFF-MASK.md) is used where applicable. The case with both initial live clocks new and an old terminal remains open. The unrestricted real strict SDIRK10 bound is still **15–17 stages**.

## Affine old terminal with a non-old first and an old second

**Scope.** In the real ordinary order-ten fixed-head causal
physical six-site chart, assume \(M\mathbf g\ne0\) and no
nonzero pure generator of its mean kernel is paid through
length three. Retain all existing distinctness, feed,
protected-isolation, fresh-share, and adjoint hypotheses.
For the old-clock family \(b=2a-1\), an old terminal \(T\)
is impossible if the first live clock \(y\) is non-old
and the second live clock \(z\) is old. There is no restriction
on the type of the penultimate clock or the mask inventory.
This does not cover the old-first or non-old-second
chronologies, other ingress, or a global width-16 exclusion.

### Common paid reduction when all old defects are nonzero

Use the notation and corrected pure vector construction of
the complementary old-terminal companions. In particular,
for model \(R\), \(F_R\) interpolates \(R(i)/g_i\) on the
old labels. If the input has mean \(\mathbf v\), its corrected
mean \(\mathbf W_R=\mathbf v-ER+u\,EF_R\) lies on the
one-dimensional old-null pure mean line. This is a length-four
construction, even for the primitive of a length-three input.
The mean \(\mathbf Z=(XS-SX-S^2)\mathbf V\), with
\(\mathbf V=EK-u\), spans that line. A second old mask is
impossible in this nonzero-old-defect setting: it would make
\(V_z=(S\mathbf V)_z=Z_z=0\) by one-tap chronology; at
a mask a nonzero old-null pure mean has nonzero value
there by the old-null equation and the three nonzero old
defects. The separately verified off-endpoint proof applies
when the sole mask is neither terminal nor penultimate.

Let \(Q=(X-1)(X-a)(X-b)\), \(\mu=J-I\), and
\(\gamma Q=JK+(C-1)K\). If \(\gamma\ne0\), the first
row has \(V_y=\gamma Q(y)/C(y)\ne0\) and
\(u_y=-\mu K(y)/C(y)\). For an input supported after the
first two rows, put
\[
 U_R=(KF_R-R)/Q,\qquad
 B(R)=C(y)U_R(y)/\gamma-F_R(y),\qquad
 G_z(R)=\bigl[1+(z-y-2)C(z)\bigr]B(R)+F_R(z).
\]
The quotient \(U_R\) is affine. The identities
\(W_{R,y}/V_y=B(R)\),
\(W_{R,z}=-V_z F_R(z)\), and
\(Z_z=-[1+(z-y-2)C(z)]V_z\)
give \(G_z(R)=0\). In particular this is a constraint
on \(R_T\) and \(R_\tau+\eta V_T\).
The second-row \(XV\) gate is also unchanged by moving
the terminal or penultimate label. It is the independent
paid cubic in \(y\) from the affine old-pair proof.

Once \(a,y,z,T\) are known, all endpoint and third-row
steps are exactly those in the two complementary companions,
with \(B(R)\) now directly equal to \(W_{R,y}/V_y\):
* If \(T\) is masked, the normalized penultimate input
  has zero pure kernel coefficient. Its model vanishes at
  \(z\), and its \(B\) value vanishes. For old \(\tau\)
  eliminate its model coefficient at the only possible
  old penultimate. For non-old \(\tau\) its model also
  vanishes at the other unmasked old label, so cross multiply
  with the value at \(z\) and use the padded quadratic
  Sylvester determinant of the two necessary equations in
  \(\tau\). There are no divisions by a penultimate model
  value.
* For zero masks, solve the coefficient of \(V_T\) from
  \(G_z\) and combine its model with \(R_T\) to kill the
  corrected pure line at the first row. That model \(G\)
  realizes a scalar combination of the two endpoint means
  by \(EG-u\,EF_G\). With non-old \(\tau\), its zero
  at the other unmasked old label gives a quadratic in
  \(\tau\), with exact forbidden factor \(\tau-T\).
  Scalar precision completes the missing clock. With old
  \(\tau\), the terminal normalization plus scalar precision
  fixes the two remaining monic hull coefficients. This
  latter reconstruction also allows a mask at old \(\tau\).
* The input of model \(f=(X-z)K+(z-y)\gamma Q/C(y)\)
  has both first two mean coordinates zero and is paid
  through length three. Apply the corrected line construction
  to its one primitive, of model \(Jf\). At the actual
  third live clock \(j\), its primitive must agree with
  its own mean. The resulting cut is
  \[
   B(R_T)\{D_j(Jf-f)(j)+\lambda(j-z-F_{Jf}(j))\}
      +B(Jf)\{\lambda F_{R_T}(j)-D_jR_T(j)\}=0.
  \]
  Evaluate this exact cleared form rather than dividing
  by \(D_j\).
  Neither the missing clocks nor the taps are found by a
  parameter search; the only remaining cases are the two
  candidate third rows.

### The generic affine clock projection

Assume all old \(g_i\ne0\), \(\gamma\ne0\), and \(C(z)\ne0\).
Write
\[
 D=a^3-7a^2+10a-2,\quad S_2=-a^2+4a-2,\quad
 E_b=4a^3-24a^2+39a-17,\quad \Gamma=(a-3)(a-2)^2(a-1)^3.
\]
In the shared affine formulas, \(K=N_K/(2D)\),
\(C=N_C/G_0\), and \(\gamma=\Gamma/(DG_0)\), where
\(G_0=-3S_2D\). The minus sign is essential: at \(a=0\)
the actual \(C=1-X/2\). The replay checks these signed
identities and \(JK+(C-1)K=\gamma Q\) in the exact rational
function ring before building the model arrays.
The three old \(g_i\) are \(1/2,S_2/2,S_2 E_b/(2D)\).
With \(S_*= (a-1)^2 S_2E_b\) and \(Q_i=Q/(X-i)\), polynomial
scaling gives
\[
 \bar F_R=S_*F_R
   =S_2E_bR(1)Q_1-2E_bR(a)Q_a+DR(b)Q_b,\qquad
 \bar U_R=(N_K\bar F_R-2D S_*R)/Q .
\]
Thus the polynomial representative of \(2\Gamma S_*B(R)\)
is \(N_C(y)\bar U_R(y)-2\Gamma\bar F_R(y)\).
To form the cubic representative of \(G_z(R)=0\), multiply
this representative by \(G_0+(z-y-2)N_C(z)\), then add
\(2\Gamma G_0\,\bar F_R(z)\). The replay divides its common
explicit factors:
\(2(a-1)^2 S_2^2D\), \(2(a-1)^2S_2D\),
or \(2(a-1)^2S_2D^2\), for \(z=1,a,b\).
All factors are nonzero on this branch.

Take the padded cubic Sylvester determinant of this
polynomial with the existing \(XV\) cubic. Its exact
structural degree ceilings in \(a\), before substituting
the coefficients of \(R_T\), are \(45,66,48\). The
nonzero guards removed from that determinant are as follows.
Here \(C_i^0\) is the old-zero factor \(4a^2-7a+1\),
\(a^5-14a^4+60a^3-90a^2+45a-6\), or
\(2a^3-14a^2+23a-9\), respectively.
\[
\begin{array}{c|l}
 z&\text{divisor}\\ \hline
 1 &(a-3)^5(a-2)^2(a-1)^3(C_1^0)^4 E_b^3\\
 a &(a-3)(a-2)^6(a-1)^3(C_a^0)^4 E_b^3\\
 b &(a-3)(a-2)^2(a-1)^3(C_b^0)^4 E_b^3
\end{array}
\]
The determinant is homogeneous cubic in the five model
coefficients. Exact rational samples at each basis vector,
at both sum and difference of each pair, and at each sum
of three distinct basis vectors recover all coefficients:
first the pure powers, then the two mixed powers on each
pair, then the coefficient on each triple. The replay checks
the divisibilities and degree ceilings on all 35 samples
for each second-row choice. Thus the degree cutoff after
inserting \(R_T\) is justified algebraically, not inferred
from coefficient intervals containing zero. Since \(R_T\)
is quadratic in \(T\), its old-terminal substitution adds
at most six to the degree (zero when \(T=1\)). Padding keeps
the common-root necessity even if a leading coefficient
drops; every divisor and all surviving first-live and
head-model guards are checked separately.

The resulting real \(a\) boxes and successful \(y\) lifts
are \(14,14,17,21,11,17\) for
\((z,T)=(1,a),(1,b),(a,1),(a,b),(b,1),(b,a)\).
The replay directly checks that the pointwise physical
\(G_z(R_T)\) contains zero on every retained projected box.
The total raw cubic lifts are 262. The 94 remaining frames
give 94 old and 94 non-old masked endpoint cuts; the
zero-mask reconstruction gives 188 non-old and 182 old
penultimate cleared third-row cuts (three negative
discriminants). The absolute cut margins in these four
groups exceed \(32,2^{17},2^{-40},2^{-40}\), respectively.
The old-parameter cover at depth 180 and cubic lifting at
depth 145 also separate the large-first corner with
\(y\) near \(-3497\); no residual was skipped due to a
small cardinal divisor.

### Three exceptional gates, not generic assumptions

**The old second row has \(C(z)=0\).** Its three old-zero
factors above give ten old frames, each with two terminal
choices. Here \(G_z(R_T)\) is quadratic in \(y\) with an
exact forbidden root \(y=z\): at that point the \(C(y)\)
term vanishes and the two evaluations of \(F_{R_T}\)
cancel. Its quotient by \(y-z\) gives a unique candidate.
The same endpoint and third-row cuts exclude all twenty
frames, with 20+20 endpoint cuts and 40+40 third-row cuts.

**\(\gamma=0\), with all old defects nonzero.** The two
admissible old frames are \(a=2,b=3\), \(K=X/2\),
\(C=1-X/2\); or \(a=3,b=5\), \(K=1/2\), \(C=1-X\).
In either case the unique root of \(C\) is old, so
\(C(y)\ne0\) and the first row forces \(V_y=0\).
Now \(Z_y=0\). Since the second row reads only this
earlier zero and \(V_z\ne0\), it must be the old
zero of \(C\). In particular \(Z_z=-V_z\ne0\).
For every endpoint model the first coordinate of its
corrected mean is zero, giving \(U_R(y)=0\)
because \(u_y=K(y)\) and \(Q(y)\ne0\).
Use this affine gate both to find \(y\) from \(R_T\)
and to solve the penultimate model coefficient. Use
\(B(R)=F_R(z)\), the corrected-line ratio at \(z\),
instead of the first-row ratio. For a terminal mask,
the two necessary equations are \(R(z)=0\) and
\(U_R(y)=0\). In the unmasked third-row argument use
\(f=(X-z)K\) and \(\lambda=D_yK(y)\); both earlier
mean entries vanish and the primitive's second
entry gives the coefficient \(F_{Jf}(z)\).
The four frames give four old and four non-old masked
endpoint cuts and eight plus eight third-row cuts.

**\(g_b=0\) with no paid length-three mean kernel.**
Here \(E_b=0\), and the fourth-length kernel generator
has \(k_b\ne0\) by old rank three. This does not force
\(k_1\) or \(k_a\) to vanish. An actual old-null pure
vector has zero coefficient of \(\mathbf k\) because
its value at \(b\) is zero, so its mean line is instead
\(Q_2(X)u\), with \(Q_2=(X-1)(X-a)\). The primitive
of the literal \(Q\) is a paid old-null input with model
\(JQ\).

A mask at a distinguished second label \(z=1\) or \(a\)
would force its only earlier strict tap to be zero,
since \(V_y\ne0\) and both \(V_z,(S\mathbf V)_z\) vanish.
Then \(S(EQ)_z=0\), so the old-null equation at the mask
would make the kernel coefficient of that primitive zero.
The equation at \(b\), where \(g_b=0\), would give
\(JQ(b)=0\). The replay separates this value on all
three roots of \(E_b\). The label \(b\) itself is not
a mask.

For a distinguished unmasked second label, \(Z_z=0\)
on the line \(Q_2u\) forces
\(y=z-2+1/C(z)\). For \(z=b\), comparison of the first
and second entries on the line gives
\[
 [1+(b-y-2)C(b)]\,\frac{\mu K(y)}{y-b}
      -\gamma Q_2(b)=0 .
\]
This is a cubic since \(\mu K(b)=0\) exactly, and
\(y=b\) is already forbidden. The replay covers all
of its real roots.

To test these candidates, first subtract
\((JQ(b)/R_T(b))\) times the normalized terminal input
from the primitive of the literal \(Q\). Its resulting
model \(F\) has zero value at \(b\), so the kernel
coefficient in its pure correction is zero. Interpolate
\(U(i)=F(i)/g_i\) affinely at \(i=1,a\); then
the corrected mean lies on \(Q_2u\).
At early rows the subtraction of the terminal mean
does not change the primitive. Put \(t=\gamma/C(y)\).
For a distinguished \(z\), the corrected line vanishes
there, giving \(F(z)+g_z C(z)/t=0\). For \(z=b\), the
first entry gives its line coefficient and the second
requires
\[
 C(b)/t+U(b)-
 Q_2(b)\frac{Q(y)-F(y)+u_y U(y)}{Q_2(y)u_y}=0 .
\]
The replay separates all terminal \(R_T(b)\) divisors
and excludes the 12 distinguished-second and 18
third-old-second cuts by margins \(1/4\) and \(1/16\).
There is no claim that the terminal's earlier model
values themselves must vanish.

Run the sibling `sdirk16-nonsparse-affine-old-terminal.py`
with assertions enabled; optional flags select
`--generic` or `--exceptional`.
The source reuses the exact two prior affine \(XV\)
providers and the same sealed head, tightening the latter
by the existing certified contraction. The shared
complementary proofs cover the other old family. These
are written chart exclusions with exact directed replays,
not Lean proofs.

## Old terminal after two old live rows

Keep the same fixed-head real order-ten physical chart,
nonzero defect mean, and no paid length-three mean kernel.
This is a short complement to the two old-terminal
companions for a first non-old and a second old label.
An old \(T\) cannot come after two old first and second
live labels \(y,z\), for either possible old family and
regardless of masks or the penultimate label.

Suppose first that all old \(g_i\ne0\). As before,
\(\mathbf V\) is the mean of the old-null input \(K-\mathbf g\).
It is nonzero because its model \(K\) is nonzero and the mean
map is injective on old-null vectors. The triangular
commutator \(XS-SX-S^2\) has diagonal \(-1\), so
\(\mathbf Z=(XS-SX-S^2)\mathbf V\) spans the old-null
pure mean line. At a masked old label the nonzero line
has a nonzero entry. But a mask as first or second row
would have \(V_x=(S\mathbf V)_x=0\) and therefore
\(Z_x=0\) by zero- or one-tap chronology. Thus \(y,z\)
are unmasked and \(V_y,V_z\ne0\).

Since \(y\) is the first live old label,
\((S\mathbf V)_y-V_y=-C(y)V_y=0\); hence \(C(y)=0\).
For the normalized terminal model use the corrected mean
\(\mathbf W_{R_T}=\mathbf e_T/q_T-ER_T+u\,EF_{R_T}\).
At \(y,z\) it has values \(-V_yF_{R_T}(y)\) and
\(-V_zF_{R_T}(z)\), respectively. The corresponding
commutator values are \(-V_y\) and
\(-[1+(z-y-2)C(z)]V_z\). Comparing the two gives the sole
necessary cut
\[
 F_{R_T}(z)-[1+(z-y-2)C(z)]F_{R_T}(y)=0 .
\]
The three distinct old labels are used up by \(y,z,T\).
The complementary family gives three first-label frames
and two choices of \(z\) on each. The affine family gives
ten first-label frames with \(\gamma\ne0\) and two with
\(\gamma=0\), again with two choices of \(z\) on each.
The exact \(6+20+4\) cuts separate by \(16,256,32\).

Finally, in the affine case \(g_b=0\), none of the
three old labels can be first live. If it were unmasked,
the first-row condition still forces \(C(y)=0\); the
replay separates all old \(C(i)\) on the three roots of
\(4a^3-24a^2+39a-17\). If it were masked, the literal
old-hull input \(EQ\) has zero first entry, so its
one paid primitive also has zero first entry. The
old-null equation at the mask forces the coefficient
of the pure mean-kernel generator to vanish, and the
old-null equation at \(b\), where \(g_b=0\), forces
\(JQ(b)=0\). This value separates on all three frames
by more than \(1/32\). This last first-row exclusion
does not impose an endpoint placement.

Run the sibling `sdirk16-nonsparse-old-terminal-two-old-start.py`
with assertions enabled. Together with the two original
old-terminal companions this deals with every old \(T\)
whose second live label is old; an old \(T\) with second
live label non-old is a separate question. No new global
stage bound or Lean certificate is asserted.

## Old terminal with an old first and a non-old second

Keep the same fixed-head real order-ten causal physical
six-site chart, nonzero defect mean and no length-three
pure mean-kernel generator. Suppose that the first live
clock \(y\) is old, the second live clock \(z\) is non-old,
and the terminal \(T\) is old. This companion excludes
both old families and either penultimate type; the proof
uses the previous off-endpoint-mask exclusion for that
mask inventory alone. It does not cover two non-old
initial labels, other ingress, or a global stage bound.

The prior two-old-start proof already excludes an old
first label when \(g_b=0\). Otherwise all old \(g_i\ne0\).
The first old row cannot be masked by the pure commutator
line argument, so \(V_y\ne0\) and \(C(y)=0\).
There are the same six complementary terminal choices,
twenty affine with \(\gamma\ne0\), and four affine with
\(\gamma=0\) as in that proof.

### Reduce the unknown second clock to a quadratic

Use the shared old-null correction: \(F_R\) interpolates
\(R(i)/g_i\) on the old labels and
\(\mathbf W_R=\mathbf v-ER+u\,EF_R\) is proportional
to \(\mathbf Z=(XS-SX-S^2)\mathbf V\).
For a degree-at-most-four \(R\), write
\(U_R=(KF_R-R)/Q\), an affine polynomial. Put
\(Q_y=Q/(X-y)\) and \(A(X)=1+(X-y-2)C(X)\).
One strict tap gives
\[
 Z_z=-A(z)V_z+(z-y-2)\gamma Q(z).
\]
At the old first row the terminal input yields
\(\mathbf W_{R_T}=F_{R_T}(y)\mathbf Z\).
Thus the terminal second-row condition gives
\[
 \frac{F_{R_T}(z)-F_{R_T}(y)A(z)}{z-y}
             \frac{V_z}{Q_y(z)}
 =U_{R_T}(z)-F_{R_T}(y)\gamma(z-y-2). \tag{1}
\]
The displayed quotient in the first factor is a polynomial:
\(A(y)=1\).

For \(\gamma\ne0\), apply the same correction to the paid
primitive of \(X\mathbf V\), of model \(R=J(XK)\).
The first row has value \(yV_y\) and its line coefficient
is \(\beta=F_R(y)-y\). The second row has value
\([z-yC(z)]V_z+y\gamma Q(z)\). Thus the second equation is
\[
 \frac{F_R(z)-z+yC(z)-\beta A(z)}{z-y}
             \frac{V_z}{Q_y(z)}
 =U_R(z)+y\gamma-\beta\gamma(z-y-2). \tag{2}
\]
For \(\gamma=0\) use instead the paid primitive of the
literal \(EQ\), of model \(R=JQ\).
Its first-row value is zero and its second-row value is
\(Q(z)\), because \(Q(y)=0\). Replace (2) by
\[
 \frac{F_R(z)-F_R(y)A(z)}{z-y}
             \frac{V_z}{Q_y(z)}
 =1+U_R(z).
\]
These choices use one primitive on length-three inputs.
They introduce no tap fit. All four coefficients in each
pair are affine in \(z\), so cross multiplication yields
a quadratic. The exact covering replay checks degree two,
separates every surviving \(z\) from the old labels,
and chooses a separated coefficient to recover \(u_z\)
from the projected ratio. There are 12, 40 and 8 such
frames in the three preceding families.

### Reuse the endpoint and third-row cuts

For endpoint inputs the corrected line coefficient is
now \(B(R)=F_R(y)\). The second-row linear model gate is
\(G(R)=u_zF_R(z)-R(z)-B(R)Z_z=0\). For a terminal
mask, the penultimate corrected pure vector must vanish.
Its model therefore vanishes at \(y\) and has \(G=0\).
If \(\tau\) is non-old, the model also vanishes at the
remaining unmasked old label \(d\). Eliminate the model
coefficient as in the complementary companion, using the
old \(\tau=d\) test and the padded two-quadratic Sylvester
test for non-old \(\tau\).

For zero masks, use \(G(V_T)\) to find the penultimate
coefficient and combine its model with \(R_T\) to clear
the line at \(y\). This is exactly the preceding
companions' \(G\)-model construction with \(B=F(y)\).
For non-old \(\tau\), the other unmasked old value of
that combined model gives a quadratic with the exact
forbidden factor \(\tau-T\), and scalar precision fixes the
last remaining clock. For old \(\tau=d\) the terminal
normalization and scalar precision give the two missing
monic hull coefficients; this also works if \(\tau\)
itself is masked. Here \(\lambda=D_z u_z\) for the
normalization.

The paid old-null input with model
\(f=(X-y)K-(z-y)V_z Q/Q(z)\) has mean
\(Ef-(X-y)u\) and both early coordinates zero. The
corrected line coefficient of its one primitive is
\(F_{Jf}(y)\) from the old first row. At the third
clock \(j\) the primitive must still agree with the
input, so the shared third-row cut is
\[
 B(R_T)\{(Jf-f)(j)+u_j(j-y-F_{Jf}(j))\}
   + B(Jf)\{u_jF_{R_T}(j)-R_T(j)\}=0.
\]
All 60 old and 60 non-old penultimate mask cuts separate
by more than \(32\) and \(2^{24}\). All 120 non-old and
120 old unmasked third-row cuts separate by more than
\(4\) and \(1/8\). The real lifted clocks are distinct
in every retained test. No conclusion is stated about
two non-old first rows with old terminal.

Run the sibling `sdirk16-nonsparse-old-terminal-old-first.py`
with assertions enabled. It shares the existing affine
and complementary model provider. These are exact
chart exclusions, not Lean certificates.
