# An old terminal requires two new initial live clocks

**Result.** In the real, ordinary order-10, width-16 fixed-head causal physical chart with nonzero mean defect and no length-three pure mean kernel, if the terminal live clock is one of the three old labels, both of the first two live clocks must be outside that set. This covers both old families and all allowed mask and penultimate types in the covered chronologies. It is a necessary condition on this chart, not an unrestricted exclusion of width 16.

The [weighted mean argument](SDIRK16-NONZERO-MEAN-NO-EARLY-KERNEL.md) gives the two old families and makes the nonzero second component automatic. With a new first live clock and an old second, apply the [complementary proof](SDIRK16-COMPLEMENTARY-OLD-TERMINAL-EARLY-OLD.md) or the affine proof below. With an old first clock, the second clock is either old or new; the sections below treat these separately. The [off-endpoint mask exclusion](SDIRK16-OLD-TERMINAL-OFF-MASK.md) is used where applicable. The other old-terminal chronologies start with two non-old live clocks. The unrestricted real strict SDIRK10 bound is still **15–17 stages**.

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

## Two old initial live rows

Keep the same real ordinary order-ten framed width-sixteen
fixed-head chart with nonzero grouped defect mean and no pure
mean-kernel generator through length three. Suppose the first
two live clocks \(y,z\) are old. With nonzero old defects and
the standing old denominator guards, this is impossible
**without a hypothesis on the terminal or penultimate** in
either old family, including affine \(\gamma=0\). The argument
does not use a mask condition at a later site.

### Use a primitive instead of the terminal model

The shared old-null construction gives \(\mathbf V=EK-u\),
\(S\mathbf V=(1-C)\mathbf V+\gamma E Q\), and the nonzero
one-dimensional pure mean line generated by
\(\mathbf Z=(XS-SX-S^2)\mathbf V\). These are paid before any
endpoint choice. Its entry at a masked old clock is nonzero:
this is the old-null pure equation on the three old labels
with nonzero \(K\), as in the complementary proof.
A mask at \(y\) would instead give \(V_y=Z_y=0\).
A mask at \(z\) gives \(V_z=(S\mathbf V)_z=0\), so the only
strict tap from \(y\) is zero because \(V_y\ne0\); this again
gives \(Z_z=0\). Thus both are unmasked and their \(V\) entries
are nonzero. The first equation gives \(C(y)=0\).
Writing \(s_{zy}V_y=-C(z)V_z\) for the only second-row tap,
\[
 Z_y=-V_y,\qquad
 Z_z=-[1+(z-y-2)C(z)]V_z .
\]

Apply one paid primitive to \(X\mathbf V+E Q\). The literal
old hull \(E Q\) reads zero on both first old sites, as does
its primitive by causality. Thus the extra input leaves both
first primitive reads equal to those of \(S(X\mathbf V)\),
but it changes the model to \(R=J(XK+Q)\). This is an old-null
length-three input and a paid length-four primitive. Let
\(F_R\) be the old interpolant of \(R/K\).
At \(x=y,z\) the corrected mean is the actual primitive mean
minus \(F_R(x)V_x\). At \(y\) its coefficient on \(\mathbf Z\)
is therefore \(\beta=F_R(y)-y\). At \(z\) its primitive mean
is \(zV_z+y s_{zy}V_y=[z-yC(z)]V_z\).
Comparing there gives the necessary scalar equation
\[
 F_R(z)-z+y C(z)-[F_R(y)-y]\,[1+(z-y-2)C(z)]=0.
\]
Every operation is on the actual two rows or the paid
correction; there is no terminal test, mask assumption at an
endpoint, or fitted strict coefficient.

### A dozen exact polynomial comparisons

Write \(K=K_n/k_s\), \(C=C_n/c_s\), and \(R_n=J(XK_n+k_sQ)\).
At either old row \(F_R(x)=R_n(x)/K_n(x)\). Clear the
nonzero \(c_s K_n(y)K_n(z)\) in the preceding equation.
The monic gcd of the resulting numerator with \(C_n(y)\)
is the same for either choice of the other old clock \(z\):

| Old family | \(y=1\) | \(y=a\) | \(y=b\) |
| --- | --- | --- | --- |
| \(b=4-a\) | \(a^2-4a+2\) | \(1\) | \(1\) |
| \(b=2a-1\) | \(S_2\) | \(1\) | \(D\) |

Here \(S_2=a^2-4a+2\), \(D=a^3-7a^2+10a-2\).
For the complementary case the nonconstant gcd is
\(-2K(a)\), excluded by the old-defect guard.
In the affine case the only possible gcd factors are
the forbidden denominators \(D,S_2\). No additional factor
occurs at the zero primitive scale \(a=2,3\), so the same
polynomial comparison now covers both of those cases. Its
replay uses no sealed moments or numerical root cover.

### The missing-old-defect ingress

The [previous replay](https://github.com/dzhang314/RKResearch/blob/0e8d44e07b5b590c33c23c437aaf61674c3e2116/ai-generated/upper-bounds/real-algebraic/sdirk16-nonsparse-old-terminal-two-old-start.py)
preserves the earlier terminal-specific interval checks.

In the affine case \(K(b)=0\), the previous first-row
obstruction did not require the terminal to be old. An
unmasked old first row forces \(C(y)=0\), whereas every
old \(C(i)\) separates on the three roots of
\(4a^3-24a^2+39a-17\). At a masked first row the literal
old-hull input \(E Q\) has zero first entry, so its paid
primitive does too. The old-null equation there forces
its pure-kernel coefficient to vanish. The equation at
\(b\), where \(K(b)=0\), would now give \(JQ(b)=0\);
all three exact cuts separate by more than \(1/32\).

Run the existing `sdirk16-nonsparse-old-terminal-two-old-start.py`
(with `--symbolic-only` or the previous `--regular-only` for
the exact polynomial comparisons). This is a two-old-start
exclusion, not an unrestricted real stage bound.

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
The old first-clock factors give six complementary terminal
choices, twenty affine with \(\gamma\ne0\), and four affine
with \(\gamma=0\).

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

## Non-old terminal after an old first and a non-old second

**Result.** Keep the same real ordinary order-ten fixed-head
physical chart, nonzero grouped defect mean, no pure mean
kernel through length three, and the earlier feed, protected
isolation, adjoint and share hypotheses. All three old defects
\(K(i)\) are nonzero. Let \(y\) be the old first live clock,
\(z\) the non-old second, \(\tau\) the old penultimate and \(T\)
the genuinely non-old terminal. The other two clocks are the
old \(d\) and non-old \(w\), in either middle order. This
chronology is impossible in both old families if there are
zero masks or the sole mask is at \(\tau\). The affine
zero-primitive-scale cases are included. No chart with a
mask at \(d\), a different initial chronology, or unrestricted
width is claimed.

### Fix the old clock and a second-row response

Since \(V_y\ne0\) at the unmasked old first clock, \(C(y)=0\).
The regular affine old factors are \(G_1,G_a,G_b\) from the
other old-first proof, giving \(2,5,3\) old boxes. At
\(\gamma=0\) the affine possibilities are \(a=2,y=a\) and
\(a=3,y=1\). In the complementary family \(C(1)=4/3\);
the two other labels can be interchanged in these equations
because \(K,C,Q\) and the old interpolation use the same
unordered old set. Take \(y=a\); it is a root of
\(a^3-9a^2+18a-6\), giving three boxes.

Put \(Q_y=Q/(X-y)\), \(\nu=z-y-2\), and
\(t=V_z/Q_y(z)\). For an input of model \(R\) and first two
mean entries zero, the earlier corrected-line equation is
\(L_R(z)t=H_R(z)\), where, writing \(F_R\) for the old
interpolant and \(U_R=(KF_R-R)/Q\),
\[
 L_R(z)=F_R[z,y]-F_R(y)C'\nu,\qquad
 H_R(z)=U_R(z)-F_R(y)\gamma\nu .
\]
Here \(C'\) is the slope of \(C\), and \(C(x)=C'(x-y)\).
In particular this gives the actual terminal row for \(R_T\),
quadratic in \(T\) and affine in \(z\).

For the actual grade-four primitive \(S(X\mathbf V)\), use
\(R=J(XK)\), \(\beta=F_R(y)-y\); its pair is
\[
 L_*(z)=F_R[z,y]-1+yC'-\beta C'\nu,\qquad
 H_*(z)=U_R(z)+y\gamma-\beta\gamma\nu .
\]
The terms in \(y\) are the actual one-tap contribution at
\(z\). At affine zero scale instead use the actual primitive
\(S(E Q)\), with \(R=JQ\). It reads \(0,Q(z)\) in the first
two rows, so use \(L_*=L_R\), \(H_*=1+U_R\).
In both affine cases the affine pair has no common zero:
its coefficient determinant separates on all old boxes.
Thus on an actual frame write \(t=H/L\) on
\((L,H)=(L_*,H_*)\) with \(L\ne0\).

For complementary \(y=a\), the same \(S(X\mathbf V)\) pair has
coefficient determinant \(L_{*,1}H_{*,0}-H_{*,1}L_{*,0}\) equal to
\[
 -\frac{(a^3-9a^2+18a-6)(3a^4-28a^3+69a^2-60a+18)}
              {72(a^2-4a+2)^3}.
\]
The replay verifies this exact rational identity. Its slope
\(L_{*,1}\) separates on all three boxes. Off the one common
zero \(z_*=-L_{*,0}/L_{*,1}\), use the constant pair
\((L,H)=(L_{*,1},H_{*,1})\). The common-zero fibre is kept,
not divided by this affine factor.

### Two endpoint equations with only biquadratic degree

The two actual normalized endpoint inputs span a plane.
Choose a nonzero combination whose corrected line is zero,
and call its model \(G\). Its mean is supported on \(\tau,T\).
At both \(y,d\), unmasked and off the endpoints, this gives
\(G(y)=G(d)=0\). Thus \(G=Q_\tau A\) with
\(Q_\tau=Q/(X-\tau)\), \(\deg A\le2\), and
\(F_G=A(\tau)Q_\tau/K(\tau)\). If \(A(\tau)=0\), then \(F_G=0\)
and both non-old zero-mean clocks \(z,w\) would be zeros of
\(A\) as well, contradicting the nonzero mean. Normalize
\(A(\tau)=1\). This argument does not require \(\tau\) unmasked.
The two zero means give \(K(\tau)A(x)=u_x\) for \(x=z,w\).
Also \(\Delta_T(G)=0\) for the paid mark
\(\Delta_T(F)=\mathcal M((X-T)(J-I)F)\): the primitive minus
the input of an endpoint-supported mean has support only at
the terminal. This is the same endpoint-bank row as above.

Define \(m_j=\mathcal M(X^jQ)\) and the cardinal quadratic
\[
 \Omega(x)=(m_2-xm_1)^2-(m_1-xm_0)(m_3-xm_2).
\]
The usual three-non-old-site moment formula gives
\(u_w\Omega(z)=u_z\Omega(w)\), with \(\Omega(z)\ne0\).
Write the third non-old clock homogeneously as \(w=N_w/D_w\)
using the paid scalar precision:
\[
 D_w=m_2-(z+T)m_1+zTm_0,\qquad
 N_w=m_3-(z+T)m_2+zTm_1 .
\]
The denominator is nonzero on an actual frame because the
integrand for \(D_w\) isolates the \(w\) site. No division by
it is needed in the replay.

Let \(F=D_w X-N_w\), \(F_\tau=F|_{z=\tau}\),
\(B=m_2-Tm_1+X(Tm_0-m_1)\), \(k=K(\tau)\), and
\(\widehat u=LK(z)-HQ_y(z)\). Interpolating the two values of \(A\)
and clearing denominators gives \(\Delta_T(E)=0\), with
\[
 E=Q_\tau\big\{\widehat u(\tau-z)F(\tau)\Omega(X)
       +[k L\Omega(z)-\widehat u\Omega(\tau)](X-z)F\big\}.
\]
This expression includes the nonphysical factors \(\Omega(z)\)
and \(\tau-z\). The exact cancellation, with
\(n=L K[z,\tau]-(z-d)H\), is
\[
 E=\Omega(z)(\tau-z)\big\{n QF_\tau+
                 k L Q_\tau[F_\tau+(z-X)B]\big\}.
\]
For example \(F=F_\tau+(z-\tau)B\), and
\(kL-\widehat u=(\tau-z)n\); the remaining equality is a
direct expansion of the quadratic cardinal formula. The
companion checks it with independent symbols. Both divided
factors are nonzero at actual clocks.

Take the paid \(\Delta_T\) of the expression in braces.
Together with \(L_R H-H_R L=0\) for \(R=R_T\), this is a
pair of biquadratic equations in \((z,T)\) in either affine
case; each has z-degree at most one off the complementary
base. The padded quadratic resultant in \(T\) therefore has
degree at most eight or four in \(z\), respectively. At the
complementary \(z_*\), instead keep \(t\) unknown. Write the
endpoint equation with \((L,H)=(1,t)\) as \(E_0(T)+t E_1(T)=0\).
Elimination against the terminal row is the quartic
\(E_0 L_{R_T}+E_1 H_{R_T}=0\). Recover a homogeneous
response pair from either row with separated left coefficient.
No actual fibre is lost if the other coefficient vanishes.

### Read the actual third row

For each lifted pair, put \(f=L(X-y)K-HQ\). Its actual
length-three old-null input has mean
\(L(X-y)\mathbf V-H E Q\), zero at both \(y,z\) by definition
of the response. At the actual third row its primitive
agrees with the input, by strict causality. Correct the
grade-four primitive of model \(Jf\), and compare its pure
line with the terminal model's line. Let
\(r=F_{R_T}(y)\), \(s=F_{Jf}(y)\).
At the unmasked old third alternative \(d\) the paid cut is
\[
 r[L(d-y)-F_{Jf}(d)]+sF_{R_T}(d)=0 .
\]
At the non-old third alternative \(w\), define
\(W_0=r(f-Jf)+sR_T\) and
\(W_1=r(F_{Jf}-L(X-y))-sF_{R_T}\).
The cut is \(L\Omega(z)W_0(w)+\widehat u\Omega(w)W_1(w)=0\);
evaluate with \((N_w,D_w)\) in pad four. This uses neither
a fitted strict tap nor division by the terminal coefficient
\(r\). Both alternative cuts are required to separate on
each remaining lift.

| Old family | Ordinary \(z\) boxes and matched \(T\) lifts | Additional base \(T\) lifts | Old and non-old third margins exceed |
| --- | ---: | ---: | --- |
| Affine regular | \(98,98\) | 0 | \(2^{-5},2^{-30}\) |
| Affine zero scale | \(20,20\) | 0 | \(2,2^{-32}\) |
| Complementary | \(12,12\) | 14 | \(2,2^{-24}\) |

The complete six base covers have sizes \(4,2,2,2,2,2\).
All leading coefficients and actual projection pivots used
by the lifts separate. No clock is dropped for near
collision, and \(w\) is evaluated homogeneously.
Run the existing `sdirk16-nonsparse-old-terminal-old-first.py`
with `--fresh-terminal`. Its original old-terminal replay
remains the default and is unchanged. This is a written
exact-arithmetic chart exclusion, not a Lean theorem or a
new unrestricted real stage bound.

## Consequence: the first live clock is always non-old

Keep the real ordinary order-ten width-sixteen fixed-head causal
chart, with the actual feed, protected isolation, weighted adjoint,
distinctness and nonzero-share hypotheses, nonzero grouped defect
mean and no pure mean kernel through length three. Under **these
guards**, an old first live clock is impossible, with no further
restriction on masks or either endpoint.

The two old families follow from the initial paid identities:
\(g_2\ne0\); the complementary case has \(K(b)=K(a)=g_2\);
and the affine denominator \(D\) is nonzero on a distinct
actual old frame. Always \(K(1)=1/2\) and \(K(a)\ne0\).
The affine case \(K(b)=0\) already rules out an old first clock
by the first-site proof above, independently of endpoints.
Otherwise all three old defects are nonzero. The old-null rank
allows at most one mask, independently of the endpoint labels.

| Terminal \(T\), penultimate \(\tau\) | Old-first possibilities ruled out |
| --- | --- |
| \(T\) old, either \(\tau\) | The old-terminal ingress above, for either second-clock type and every allowed mask. |
| \(T,\tau\) non-old | The [neither-endpoint-old exclusion](SDIRK16-NONZERO-MEAN-NO-EARLY-KERNEL.md) for both old families. |
| \(T\) non-old, \(\tau\) old, second clock old | The terminal-independent two-old-start proof, including affine \(\gamma=0\), for every mask. |
| \(T\) non-old, \(\tau\) old, second clock non-old | The biquadratic proof above for zero masks or a sole mask at \(\tau\); the [off-penultimate-mask proof](SDIRK16-OLD-TERMINAL-OFF-MASK.md#non-old-terminal-old-penultimate-mask-off-the-endpoints) for a mask at any other old site. |

The affine \(\gamma=0\) cases use their genuine paid rows,
and the \(K(b)=0\) ingress does not divide by the missing old
defect. Thus there is no leftover old-first mask or endpoint
case inside this chart. This argument does **not** exclude
fresh-first chronologies. For a non-old terminal, a
[separate result rules out positive masks](SDIRK16-OLD-TERMINAL-OFF-MASK.md#non-old-terminal-sole-mask-at-the-old-penultimate).
The zero-mask mixed-start results below use different endpoint
and primitive equations.

## Non-old terminal after a non-old first and an old second: complementary family

**Result.** Keep the real, ordinary order-ten width-sixteen fixed-head
causal physical chart, including the actual feed, protected isolation,
weighted adjoint, distinctness and nonzero-share guards. Assume
\(M\mathbf g\ne0\), no pure mean kernel through length three, and
complementary old clocks \(1,a,b=4-a\) with \(t=0\).
With zero masks, a non-old terminal \(T\) and old penultimate \(\tau\)
are impossible if the first live label \(y\) is non-old and the second
\(z\) is old. The affine and two-non-old-start cases are separate.

### The true second row fixes \(y\)

Let \(s=a(4-a)/2-1\ne0\), \(K=-X^2/2+2X-1\),
\(C_n=(5-X)s-2(X-1)=3s C\), and \(\gamma=1/(3s)\).
The first row has \(C(y)V_y=\gamma Q(y)\ne0\). Since \(z\)
is old, the paid \(S\mathbf V\) row has
\(S_{zy}V_y=-C(z)V_z\), with \(V_z\ne0\) by no mask.
If \(C(z)=0\), both mutual entries between the two adjacent
unprotected fresh representatives vanish (one by causality).
The [physical adjacent-swap argument](SDIRK16-MASKED-ONE-TWO-NEW-STARTS.md#a-nonzero-paid-old-third-row-and-a-rational-second-clock-projection)
applies to this first pair: the isolated protected suffix can first
be moved before the unprotected suffix, leaving the head, exact
feed, weights and label-attached data unchanged. The two first
unprotected rows are then adjacent in the virtual forward tableau,
and weighted adjoint carries the zero to the forward entry. Swapping
them preserves ordinary order, the chart and the two endpoints.
The resulting old first and non-old second contradict the
[fresh-terminal old-first proof above](#non-old-terminal-after-an-old-first-and-a-non-old-second).
Thus \(C(z)\ne0\).

For a model \(R\) use the same \(F_R,U_R,B_R\) as before.
Put \(A_z=1+(z-y-2)C(z)\). The commutator has
\(Z_y=-V_y\) and \(Z_z=-A_z V_z\). The actual primitive of
\(X\mathbf V\), of model \(R_X=J(XK)\), has means \(yV_y\)
and \((z-y C(z))V_z\) in these rows. Therefore
\[
 z-y C(z)-F_{R_X}(z)=A_z p_X(y),\qquad
 p_X=X+B_{R_X}=1/4 .
\]
The last identity is the same complementary model computation as
in the [two-non-old-start zero-tap proof](SDIRK16-OLD-TERMINAL-OFF-MASK.md#a-paired-endpoint-equation-in-the-complementary-family).
Also \(4J(XK)=XK+(3X-1)JK\) by direct expansion, so
\(4F_{R_X}(z)=4z-1-(3z-1)C(z)\) at an old clock.
Substitution gives \(C(z)(3y-2z-1)=0\). Hence \(z=1\)
is impossible, and for a side second label \(y=(2z+1)/3\).
Rename that side \(a\) in the symmetric model formulas.
This does not permute physical old rows: \(K,C,Q\) and the
old interpolants are unchanged, and \(\tau=1,b\) exhaust
the possible old penultimate labels.

### Two quadratic terminal equations

The normalized terminal has zero mean at \(y,z\), so its
corrected line gives \(A_zB_{R_T}(y)+F_{R_T}(z)=0\).
Since \(F_{R_T}(a)=R_T(a)/s\), use the cleared first row
\[
 [3s+(a-y-2)C_n(a)]B_{R_T}(y)+3R_T(a)=0. \tag{S}
\]
Its degree in \(T\) is at most two and its degree in \(a\)
at most six, using the complementary \(B_R\) independent of
\(a(4-a)\).

For the other row use the
[saturated endpoint expression above](#two-endpoint-equations-with-only-biquadratic-degree),
now with \(z,d\) the two unmasked old labels other than \(\tau\)
and \(y,w\) the non-old labels other than \(T\). The zero-corrected-line
endpoint combination is \(Q_\tau A\) with \(A(\tau)=1\);
its zero means at \(y,w\) give \(K(\tau)A(x)=u_x\) there.
The same scalar completion and interpolation, using
\(L=C_n(y)\), \(L u_y=LK(y)-Q(y)=-3s(J-I)K(y)\), yields
\[
 \Delta_T\{n QF^\tau+K(\tau)L Q_\tau[F^\tau+(y-X)B]\}=0,\qquad
 n=L K[y,\tau]-Q_\tau(y). \tag{E}
\]
Here \(m_i=\mathcal M(X^iQ)\),
\(B=m_2-Tm_1+X(Tm_0-m_1)\),
\(L_0=X(m_2-Tm_1)-(m_3-Tm_2)\), and \(F^\tau=L_0+\tau B\).
The divided factors in the shared derivation are
\(\Omega(y)\) and \(\tau-y\), nonzero by the three-non-old-site
moment formulas and distinct clocks. No tap is inverted.
For \(\tau=1\), the old degrees of \(n,Q,F^\tau\) are at
most \(4,2,2\); those of \(K(1)L,Q_1,F^1+(y-X)B\) are
at most \(3,2,3\). Thus (E) has \(a\)-degree at most eight
and \(T\)-degree at most two.

For \(\tau=b\), \(K(b)=s\) and
\(n=s(5-y)(a-y)/2\) exactly, since
\(K[y,b]=(a-y)/2\) and \(Q_b(y)=(y-1)(y-a)\).
Divide (E) by the known nonzero \(s\).
Writing \(h=(5-y)/2\), its polynomial inside \(\Delta_T\)
becomes \(Q_b(C_A L_0+C_B B)\), with
\[
 C_A=(X-b)h(a-y)+L,\qquad
 C_B=h[b y(4-X)-2(b+y-X)]-2(y-1)(b+y-X).
\]
For the latter identity expand
\(b(X-b)(a-y)+(ab-2)(b+y-X)=b y(4-X)-2(b+y-X)\).
Both coefficients have \(a\)-degree at most three.
With \(Q_b\) of degree one in \(a\) and \(L_0,B\) of
degree at most two, the normalized endpoint row has
\(a\)-degree at most six and \(T\)-degree at most two.
The padded quadratic Bézout determinants of (S) and (E)
therefore have degrees at most \(28,24\) in \(a\),
respectively. Their leading coefficients and the larger
terminal lift coefficient separate in the exact covers.

### Check both possible third rows

The actual length-three input
\(L(X-z)\mathbf V-(y-z)EQ\) has model
\(f=L(X-z)K-(y-z)Q\). Its first two means are zero by
\(LV_y=Q(y)\) and \(Q(z)=0\). Its actual primitive,
of model \(Jf\) and length four, has the same mean as
the input at the third row. Let \(r=B_{R_T}(y)\),
\(p=B_{Jf}(y)\) and \(\widetilde F_R=sF_R\).
The two corrected line coefficients at the first row
are \(-r,-p\), because the true terminal and that primitive
have zero first means. Comparing the two lines at the
actual old third \(d\) gives
\[
 r\,[sL(d-z)-\widetilde F_{Jf}(d)]
       +p\,\widetilde F_{R_T}(d)=0 .
\]
Here division by \(V_d\) is allowed since \(d\) is unmasked.
For the alternative non-old third \(w\), define
\[
 W_0=r(f-Jf)+pR_T,\qquad
 W_1=r[\widetilde F_{Jf}-sL(X-z)]-p\widetilde F_{R_T}.
\]
The weighted comparison, clearing the cardinal factor
with \(u_w\Omega(y)=u_y\Omega(w)\), is
\[
 sL\Omega(y)W_0(w)-3s(J-I)K(y)\,\Omega(w)W_1(w)=0 .
\]
Evaluate it in pad four at
\((N_w,D_w)=(\mathcal M(XQ(X-y)(X-T)),\,
\mathcal M(Q(X-y)(X-T)))\), since \(w=N_w/D_w\) and
\(D_w\ne0\) at an actual clock. The test does not divide
by either corrected line coefficient or by \(D_w\).
Both possible physical third roles are covered.

| Old penultimate | Projection degree | Old boxes / terminal lifts | Old / non-old third margin \(>\) |
| --- | ---: | ---: | --- |
| \(1\) | 28 | \(14/14\) | \(2^{-3},2^{-14}\) |
| \(b\) | 24 | \(12/12\) | \(2^{-2},2^{-17}\) |

The replay checks 52 strict third comparisons and uses no
approximate collision filters. Run `sdirk16-nonsparse-old-terminal-old-first.py`
with `--fresh-terminal-complementary-old-second`.
Both older modes are unchanged. This exact written chart
exclusion makes no claim for a different physical chart or for
the unrestricted strict SDIRK10 stage count.

## Affine exceptional mixed starts with a non-old terminal

**Shared scope.** Real, ordinary order ten, width-sixteen fixed-head
causal physical six-site chart; the established feed, protected
isolation, weighted adjoint, distinctness and nonzero shares;
\(M\mathbf g\ne0\), no pure mean kernel through length three;
affine old labels \(1,a,b=2a-1\). The first live label \(y\)
and terminal \(T\) are non-old, the second \(z\) and
penultimate \(\tau\) are old. The results below are two
exceptional affine cases, not the regular affine chart.

### Zero primitive scale

Allow zero masks or a sole mask at \(\tau\). The affine zero-scale
old frames are \(a=2,b=3\), \(K=X/2,C=1-X/2\), and
\(a=3,b=5\), \(K=1/2,C=1-X\); the old defects are nonzero.
The calibration at non-old \(y\) gives \(V_y=Z_y=0\)
because \(\gamma=0\) and \(C(y)\ne0\).
At the unmasked old \(z\), \(V_z\ne0\) and the only earlier
input \(V_y\) is zero, so \(C(z)=0\), fixing \(z=2\) or
\(z=1\), respectively.

For the primitive of the literal \(EQ\), the first row is \(Q(y)\).
Its corrected line vanishes there and \(u_y=K(y)\).
It follows that \(U_{JQ}(y)=-1\), where
\(U_R=(KF_R-R)/Q\) and \(F_R\) uses all three old defects.
The exact quotients \(-X/4\) and \((3-X)/4\) give \(y=4,7\).
For the actual normalized terminal, the same corrected-line
comparison gives \(U_{R_T}(y)=0\); its two quadratics each
have two complete real terminal boxes.

The earlier fresh-terminal saturated endpoint formula uses a
nonzero zero-corrected-line combination of the true endpoint
means, with model \(Q_\tau A\) and \(A(\tau)=1\).
Here \(u_y=K(y)\), so use \(L=1\) and \(n=K[y,\tau]\)
in that formula:
\[
 n\Delta_T(QF^\tau)
   +K(\tau)\Delta_T(Q_\tau[F^\tau+(y-X)B])=0.
\]
Only the old labels other than \(\tau\) need be unmasked.
All eight terminal/penultimate choices fail the paid endpoint
test by \(>2^{-7}\). No second-tap premise is used.

### Missing third old defect: \(K(b)=0\)

Assume **zero masks**. Here \(a\) lies in one of the three real
root boxes of \(E_b=4a^3-24a^2+39a-17\).
On those boxes the old \(C\) values, \(K(1),K(a)\), and \(\gamma\)
separate. By old rank three the missing old defect forces
\(k_b\ne0\), and the actual old-null pure line has mean
\(\mathbb R\,u\,E Q_2\), \(Q_2=(X-1)(X-a)\).
The first live response still has
\(u_y=-(J-I)K(y)/C(y)\) and \(V_y=\gamma Q(y)/C(y)\).
For \(z=1,a\), the second commutator entry is zero on
that pure line and \(V_z\ne0\), so \(y=z-2+1/C(z)\).
For \(z=b\), compare the two commutator entries on the line:
\[
 [1+(b-y-2)C(b)]\frac{(J-I)K(y)}{y-b}-\gamma Q_2(b)=0 .
\]
The quotient is polynomial by \((J-I)K(b)=0\) exactly.
This is the same five early boxes per old parameter,
hence fifteen total, as the existing missing-defect proof.

### Reuse the endpoint shape without dividing by \(K(b)\)

The normalized endpoint means are independent, and their
models are independent: a nonzero pure mean, with quadratic
cardinal numerator, cannot be supported at at most two of
the six distinct sites. Choose a nonzero combination with
model \(G(b)=0\) in their two-dimensional plane. Its mean
\(\mathbf v\) is supported on \(\tau,T\), and its coefficient
of the actual pure-kernel generator vanishes, by \(k_b\ne0\).
Thus \(\mathbf v=EG-u EF+\theta u EQ_2\), where the affine
\(F\) interpolates \(G(i)/K(i)\) at \(i=1,a\).

If \(\tau\ne b\), let \(d\) be the other old nonzero-defect
label. Since \(v_d=0\) and \(d\) is unmasked, \(G(d)=0\).
Thus \(G=Q_\tau A\) with \(Q_\tau=(X-b)(X-d)\) and
\(\deg A\le2\). With
\(F=G(\tau)(X-d)/[K(\tau)(\tau-d)]\),
the equation \(v_b=0\) fixes
\(\theta=G(\tau)/[K(\tau)(\tau-d)(b-\tau)]\).
Combining these two terms yields exactly
\[
 \mathbf v=EG-u E\bigl(Q_\tau A(\tau)/K(\tau)\bigr).
\]
If \(A(\tau)=0\), the two other non-old zero means at \(y,w\)
would make \(A\) vanish as well. Normalize \(A(\tau)=1\).
The same saturated endpoint mark as for regular clocks is paid,
now with \(L=C(y)\), \(n=L K[y,\tau]-\gamma Q_\tau(y)\)
and the second multiplier \(K(\tau)L\).

If \(\tau=b\), the zero means at \(1,a\) force \(G=Q A\)
with \(A\) affine and \(F=0\). Thus
\((x-b)A(x)=-\theta u_x\) at \(x=y,w\).
For \(F^\tau=L_0+\tau B\) as above, scalar exactness on the
six actual sites gives \(F^\tau(y)=-(w-\tau)D_w\) and
\(F^\tau(w)=-(y-\tau)D_y\), by scalar exactness.
Their ratio is the same as that of \(A(y),A(w)\), since
\(u_xD_x=\lambda\). The coefficient \(\theta\) cannot be
zero: then \(A\) would vanish at \(y,w\) and hence identically.
Consequently \(A\) is proportional to \(F^b\).
The paid endpoint mark is just \(\Delta_T(QF^b)=0\).
This argument applies at the actual missing-defect
penultimate; it is not a substituted regular formula.

### Test the same literal-\(Q\) primitive

Put \(r=R_T(b)\), \(j=JQ(b)\), and
\(P=rJQ-jR_T\). This is the model of the actual combination
of \(S(EQ)\) and the terminal input and has \(P(b)=0\).
The terminal mean is zero at \(y,z\). Let \(F\) now
interpolate \(P(i)/K(i)\) affinely on \(i=1,a\), and
put \(t_y=\gamma/C(y)\). The corrected mean of the
combination lies on \(u EQ_2\). At \(y\) it equals
\(rQ(y)-P(y)+u_yF(y)\); at an old distinguished \(z\),
where the corrected line vanishes, the equation is
\[
 t_y P(z)+rK(z)C(z)=0.
\]
Indeed the primitive mean there is
\(-r C(z)V_z/t_y\) from the physical second \(S\mathbf V\) row,
and \(V_z\ne0\). At \(z=b\), \(V_b=-u_b\) and \(P(b)=0\).
The corrected value there is
\(u_b[rC(b)/t_y+F(b)]\); compare it with the first
corrected value on \(u EQ_2\), giving
\[
 u_yQ_2(y)[rC(b)+t_yF(b)]
 -t_y Q_2(b)[rQ(y)-P(y)+u_yF(y)]=0 .
\]
Neither gate divides by \(R_T(b)\), a terminal scale,
or a fitted tap.

The two possible penultimates of each of the fifteen early
boxes are tested with the complete quadratic terminal cover.
By second label \(1,a,b\) and penultimate label \(1,a,b\),
the counts of terminal boxes are
\[
 \begin{pmatrix}0&0&2\\ 2&0&2\\8&4&0\end{pmatrix}.
\]
All eighteen displayed necessary cuts separate, by \(>4,>4,
>2^{-5}\) for the three second labels. A zero in the matrix
is an empty real cover or a forbidden equal role, not an
approximate clock-collision discard.

Together the two results treat precisely the stated zero-mask
mixed chronology at \(\gamma=0\) or \(K(b)=0\); the first
individually permits the sole penultimate mask. No regular
affine result or global width bound follows.

Run `sdirk16-nonsparse-old-terminal-old-first.py` with
`--fresh-terminal-affine-old-second-exceptions`.
It uses the same sealed head and keeps its old-terminal
default, old-first fresh-terminal mode, and complementary
mixed-start mode unchanged.

### Scope for a non-old terminal

Once \(T\) is non-old, the
[neither-endpoint-old result](SDIRK16-NONZERO-MEAN-NO-EARLY-KERNEL.md)
requires old \(\tau\). The
[positive-mask union](SDIRK16-OLD-TERMINAL-OFF-MASK.md#non-old-terminal-sole-mask-at-the-old-penultimate)
then excludes every allowed mask. The new zero-mask mixed-start
proofs cover the complementary family and the two stated affine
exceptions. The regular result below treats old second clock 1.
The other four regular affine mixed roles and the two-non-old-start
linked case remain outside these proofs. The
unrestricted real strict SDIRK10 interval is still **15–17**.

## No old second clock 1 with a regular affine fresh terminal

**Result.** In the real ordinary order-ten width-sixteen fixed-head
causal physical six-site chart, keep the actual feed, protected
isolation, weighted adjoint, distinctness, nonzero shares, \(M\mathbf
g\ne0\), and no pure mean kernel through length three. In the
regular affine old family \(b=2a-1\), with no masks, a genuinely
non-old terminal \(T\) and non-old first \(y\) cannot have old
second \(z=1\) and old penultimate \(\tau=a\) or \(b\).
Regular means that \(D,S_2,E_b,H_0,3a-5\) below are nonzero and
the old labels are distinct. Neither of the two middle orders is
assumed. These are two physical roles, not a global stage bound.

### Two lowered rows and one scalar cubic

Use \(Q=(X-1)(X-a)(X-b)\), \(Q_\tau=Q/(X-\tau)\),
\(D=a^3-7a^2+10a-2\), \(S_2=a^2-4a+2\),
\(e=E_b=4a^3-24a^2+39a-17\), \(h=3a-5\), and
\(H_0=(a-3)(a-2)^2(a-1)^3\).
The first calibration gives \(C(y)V_y=\gamma Q(y)\ne0\)
and \(C(y)u_y=-(J-I)K(y)\). At the old unmasked
second label, \(S_{zy}V_y=-C(1)V_z\) and \(V_z\ne0\).
If \(C(1)=0\) the legal adjacent physical swap makes the old
label first, already excluded by the fresh-terminal ingress.
Thus \(U_1=4a^2-7a+1\ne0\) because
\(3DC(1)=(a-3)U_1\).

Write \(A_z=1+(z-y-2)C(z)\), let \(R_X=J(XK)\), and let
\(B_R=CU_R/\gamma-F_R\), \(U_R=(KF_R-R)/Q\), with
\(F_R(i)=R(i)/K(i)\) on the old frame. The actual \(S(X\mathbf
V)\) and normalized-terminal second reads require
\[
 H_{\rm raw}=A_zp_X(y)+F_{R_X}(1)-1+yC(1)=0,\qquad
 G_{\rm raw}=A_z B_{R_T}(y)+2R_T(1)=0.
\]
Here \(p_X=X+B_{R_X}\) and its quadratic coefficient is
\(h/(4e)\). Put
\[
 \begin{split}
 P_X &=4e p_X=h[X^2-2(a+1)X]+4a^3-18a^2+26a-12,\\
 A_1 &=3D-(y+1)(a-3)U_1,\qquad
 H= A_1P_X(y)+12De(F_{R_X}(1)-1)+4e(a-3)U_1 y,\\
 B_R^n&=(2H_0e/D)B_R,\qquad
 G_b= A_1 B_{R_T}^n(y)+12H_0e R_T(1).
 \end{split}
\]
Thus \(H=12De H_{\rm raw}\) is a polynomial cubic. Use the
quadratic terminal row
\[
 G=(hG_b-[X^2]B_{R_T}^n\,H)/e .
\]
It is paid on \(H=0\), and is quadratic in \(y\) because
\(h B_R^n-[X^2]B_R^n P_X\) is affine.
The replay verifies exact polynomial division by \(e\)
on each of the five literal model monomials. Since \(R_T\)
is quadratic in \(T\), so is \(G\).

For the other terminal row use the previously paid saturated
endpoint equation
\(n\,\Delta_T(QF^\tau)+K(\tau)C(y)\Delta_T(Q_\tau[F^\tau+(y-X)B])=0\),
with \(n=C(y)K[y,\tau]-\gamma Q_\tau(y)\),
\(F^\tau=L_0+\tau B\), and \(L_0,B\) the standard scalar
moment expressions in the fresh-terminal proof.
Write \(K_n=2DK,\ C_n=3S_2DC\), and \(f_n=(J-I)K_n\).
The exact old identities
\[
 K_n(a)=-DS_2,\qquad K_n(b)=-S_2e,\qquad
 C_nK_n-2H_0 Q=-3S_2D f_n
\]
give a single normalization. Use
\[
 (\sigma_a,\eta_a)=(1,1),\qquad
 (\sigma_b,\eta_b)=(e,D),\qquad
 P_\tau=(\sigma_\tau C_n-3\eta_\tau f_n)/(X-\tau).
\]
The quotient is exact. Clearing \(6S_2D^2\) in the true
endpoint row and cancelling \(DS_2\) for \(\tau=a\) or
\(S_2\) for \(\tau=b\) leaves
\(\Delta_T(P_\tau(y)QF^\tau-\sigma_\tau C_n(y)
Q_\tau[F^\tau+(y-X)B])=0\).
Regroup via \(\sigma_\tau C_n(y)=(y-\tau)P_\tau(y)
+3\eta_\tau f_n(y)\), to obtain
\[
 E_\tau=\Delta_T\Bigl(Q_\tau\bigl[(X-y)P_\tau(y)(L_0+yB)
            -3\eta_\tau f_n(y)(L_0+(\tau+y-X)B)\bigr]\Bigr)=0 .
\]
This is quadratic in \(y,T\); no \(A_z\), tap or terminal
model value is divided out.

### Exact degree and local factors of the old projection

Let \(P\) be the padded quadratic Bézout determinant of \(G,E_\tau\)
in \(T\), and \(\Phi=\operatorname{Res}_{3,8;y}(H,P)\).
All common actual pairs \((y,T)\) force \(\Phi(a)=0\),
including a candidate degree drop. Exact coefficient expansion
gives the old degrees by ascending \(y\)-coefficient:
\[
 H:\ (6,6,5,4),\qquad G:\ (9,9,8),\qquad
 E_\tau:\ (d_\tau,d_\tau,d_\tau),\quad d_a=7,\ d_b=10
\]
as caps. At old infinity the cubic has one bounded root
\(y=1-\tfrac{1}{2a}+O(a^{-2})\), from its \(a^6\) coefficient
\(48(y-1)\) and its \(a^5\) coefficient at \(y=1\).
Along that bounded root, each side old Lagrange weight is
\(O(a^{-2})\). For \(i=a,b\), \(R(i)/K(i)+2[X^4]R\,i^2=O(a)\).
Interpolating that shifted quadratic gives \(F_R(y)=2R(1)+O(a^{-1})\).
Hence \(K(y)F_R(y)-R(y)=O(a^{-1})\) and
\(Q(y)\sim-a\), so \(U_R(y)=O(a^{-2})\).
Here \(C(y)=O(1)\) and \(\gamma\asymp a^{-2}\), giving
\(B_R(y)=O(1)\) and \(B_R^n(y)=O(a^6)\).
Thus \(G_b=O(a^9)\) and, on \(H=0\), \(G=(h/e)G_b=O(a^7)\).
The replay also checks the two exact leading coefficient
cancellations directly. The endpoint row has
\(E_\tau=O(a^{d_\tau})\) on this branch. The other two roots are \(O(a)\), by the cubic in \(y/a\)
whose leading scaled coefficient tends to \(-12\).
On those roots \(G=O(a^{10})\), \(E_\tau=O(a^{d_\tau+2})\).
The product formula, with the leading coefficient of \(H\) to
pad eight, bounds the old degree by \(94+6d_\tau\), or
\(136,154\), respectively.

The local factor proof uses the following simple projective
roots of \(H\), with order bounds for each coefficient of
the two quadratic terminal rows at the corresponding lifted
root, for both penultimate roles. A reciprocal centre uses \(1/y=0\) and binary pads
three for \(H\) and two for each terminal polynomial.

| Old prime | Root centre | Order of \(G\) at least | Order of \(E\) at least |
| --- | --- | ---: | ---: |
| \(a-1\) | \(y=3\) | 3 | 3 |
| \(a-2\) | \(y=2\) | 2 | 2 |
| \(a-3\) | \(y=1\) | 2 | 2 |
| \(a-3\) | reciprocal centre | 2 | 0 |
| \(U_1=4a^2-7a+1\) | \(y=1\) | 1 | 1 |
| \(U_1\) | reciprocal centre | 2 | 0 |

The replay lifts each root by exact polynomial Hensel steps
modulo the square and fourth power of its old prime, with an
invertible derivative, and checks the displayed lower bounds
for all literal model coefficients and all formal scalar moment
coefficients. The checks take place before specializing the
sealed head. The Bézout determinant is homogeneous of degree
two in each terminal row; hence each centre contributes twice
the sum of its two orders. In a valued splitting field, use
primitive binary root pairs for the other roots, so their
evaluation orders are nonnegative. The content of \(H\) is a
unit at each listed prime. This pays exact factors
\((a-1)^{12}(a-2)^8(a-3)^{12}U_1^8\) in \(\Phi\).

For the remaining factor let \(\Phi_b\) use \(G_b\) instead
of \(G\), with \(y\)-pad ten for its terminal determinant.
On roots of \(H\), \(G=(h/e)G_b\), so comparing the padded
product formulas gives
\(e^6(\operatorname{lc}_y H)^2\Phi=h^6\Phi_b\).
Since \(\operatorname{lc}_y H=-h(a-3)U_1\), and
\(e(a-3)U_1\) is a unit at \(h=0\), this pays \(h^4\).
Only local regularity of the unlowered row at \(h=0\) is
needed: \(D,S_2,e,H_0\) and the old differences are units there.
For \(\tau=b\) there is additionally an exact \(e^4\) factor.
Modulo the old prime \(e\), \(P_b\) is proportional to \(P_X\),
and \(H=A_1P_X\). The symbolic checks verify that \(P_X\)
has two distinct finite roots there and neither is a root of
\(A_1\). Each lifts simply, and the ungrouped \(E_b\) row
vanishes modulo \(e\) on both, since its first multiplier
vanishes and \(\sigma_b=e\). Their two resultant contributions
are at least two each, paying \(e^4\).
Every old factor removed is forbidden in the stated regular
role, including \(e=0\), already the missing-old-defect slice.
No exceptional restores are dropped. The retained degrees
are \(84,90\), with separated leading coefficients.

### Actual third-row comparisons

Use the actual length-three old-null input with mean
\(L(X-1)\mathbf V-\gamma(y-1)EQ\) and model
\(f=L(X-1)K-\gamma(y-1)Q\), where \(L=C(y)\).
Its first two entries are zero by the calibrated first row
and \(z=1\), a root of \(Q\). Its actual length-four primitive
therefore agrees with the input at the actual third row.
Let \(r=B_{R_T}(y)\), \(p=B_{Jf}(y)\). The two corrected
line coefficients are \(-r,-p\) from the first row.
At the old third alternative \(d\), the old label other than
\(1,\tau\), division by the true nonzero unmasked \(V_d\) gives
\[
 r[L(d-1)-F_{Jf}(d)]+pF_{R_T}(d)=0.
\]
At the other non-old clock \(w\), put
\(W_0=r(f-Jf)+p R_T,\quad
W_1=r(F_{Jf}-L(X-1))-pF_{R_T}\).
The same paid comparison, with the scalar identity
\(u_w\Omega(y)=u_y\Omega(w)\), is
\[
 L\Omega(y)W_0(w)-(J-I)K(y)\Omega(w)W_1(w)=0.
\]
Evaluate the polynomial homogeneously in pad four at
\((N_w,D_w)=(\mathcal M(XQ(X-y)(X-T)),
\mathcal M(Q(X-y)(X-T)))\), which gives the true \(w=N_w/D_w\).
This requires no numerical division by \(D_w\), a
correction coefficient, or a fitted strict tap.

Both third alternatives separate at every retained terminal lift.
The full directed interval replay uses no approximate collision
filter and no skipped degree pivot.

| Old penultimate | Retained degree | Old boxes | Cubic first boxes | Matched first boxes / terminal lifts | Strict third cuts | Old / non-old third margin \(>\) |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| \(a\) | 84 | 26 | 72 | \(26/26\) | 52 | \(2^{-9},2^{-30}\) |
| \(b\) | 90 | 32 | 96 | \(32/32\) | 64 | \(2^{-4},2^{-30}\) |

### Clock 1 cannot be among the first two live labels

Keep the same fixed-head physical chart, real ordinary order ten,
nonzero grouped defect mean, and no length-three pure mean kernel.
Allow either old family, any endpoints and every allowed mask.
The name 1 refers to the old live clock in this normal form, not
the first physical tableau stage. The [old-first exclusion](#consequence-the-first-live-clock-is-always-non-old)
already treats the first slot. For old second clock 1, an old terminal is
excluded by the [old-terminal start theorem](#an-old-terminal-requires-two-new-initial-live-clocks).
If the terminal is non-old, the [neither-endpoint-old result](SDIRK16-NONZERO-MEAN-NO-EARLY-KERNEL.md)
requires an old penultimate, and the [positive-mask theorem](SDIRK16-OLD-TERMINAL-OFF-MASK.md#non-old-terminal-sole-mask-at-the-old-penultimate)
leaves only zero masks. The complementary old-second result, including the overlap
\(3a-5=0\), and the affine zero-scale and missing-defect exceptions
then leave precisely the two regular roles proved here.
Thus 1 is impossible in both of the first two live slots.
The [four other regular affine mixed roles](#no-old-second-a-or-b-with-a-regular-affine-fresh-terminal)
use the separate shared side-second replay below. The linked
two-non-old-start chronology with non-old terminal remains separate.

Replay with `python3 -B sdirk16-affine-fresh-terminal-old-one-both-penultimates.py` (the compatibility entry point to the shared runner)
beside the tracked sealed providers. This is a written exact-arithmetic
result, not a Lean assertion or an unrestricted stage bound.

The independently replayed standalone penultimate-`a` proof and
Python were pinned at SHA-256
`4c73a6b85ceacf4e23e13ce36b6706fced73fbf88e6c5becd5543ea30791468e`
and `2e6f5d0c17cfa6dfede64211dbdad958cdceb654fe76c391696cb18555a1aa39`,
respectively. The shared replay reproduces its 26/72/26/26 boxes
and 52 comparisons without retaining a duplicate program.

## No old second a or b with a regular affine fresh terminal

**Result.** Keep the real ordinary order-ten width-sixteen fixed-head
causal physical six-site chart, with the actual feed, protected
isolation, weighted adjoint, distinct clocks and nonzero shares.
Assume nonzero grouped defect mean, no pure mean kernel through
length three, and zero masks. In the regular affine old family
\(1,a,b=2a-1\), if the first live label \(y\) and terminal \(T\)
are non-old, neither side \(a,b\) can be second when the
penultimate \(\tau\) is old. We treat precisely the four
\((z,\tau)\) roles \((b,1),(b,a),(a,1),(a,b)\), with both
possible physical middle orders in each. The regular guards
are those of the
[old-second-1 proof](SDIRK16-OLD-TERMINAL-NEEDS-TWO-NEW-STARTS.md#no-old-second-clock-1-with-a-regular-affine-fresh-terminal).
The conclusion is about this chart, not every sixteen-stage tableau.

### Two paid second-row models for either literal old site

Write \(D=a^3-7a^2+10a-2\), \(S_2=a^2-4a+2\),
\(e=4a^3-24a^2+39a-17\), \(h=3a-5\), \(H_0=(a-3)(a-2)^2(a-1)^3\),
and \(Q=(X-1)(X-a)(X-b)\).
The actual first calibration gives \(C(y)V_y=\gamma Q(y)\ne0\).
At the unmasked old second \(z\), \(S_{zy}V_y=-C(z)V_z\) and
\(V_z\ne0\). If \(C(z)=0\), the legal consecutive physical swap
would put an old label first, already excluded. Thus \(C(z)\ne0\).
With the old numerator factors
\[
 P_3=2a^3-14a^2+23a-9,\qquad
 P_5=a^5-14a^4+60a^3-90a^2+45a-6,
\]
the following scales implement the actual old \(C\) and \(F_R\)
evaluations. Here \(c_z=s_z C(z)\).
\[
 \begin{array}{c|rrrr}
 z&s_z&c_z&\xi_z&\beta_z\\ \hline
 a&3S_2D&-(a-2)P_5&-24De&-12H_0e\\
 b&3S_2&-P_3&-24D&-12H_0
 \end{array}
\]
Indeed \(K(a)=-S_2/2\) and \(K(b)=-S_2e/(2D)\).
The literal evaluation matters: the \(z=b\) read uses \(R_T(b)\),
not another old clock.

For a model \(R\), use \(F_R(i)=R(i)/K(i)\) at the old clocks,
\(U_R=(KF_R-R)/Q\), \(B_R=CU_R/\gamma-F_R\),
and \(B_R^n=(2H_0e/D) B_R\). Write \(R_X=J(XK)\) and
\[
 P_X=4e(X+B_{R_X})=
 h[X^2-2(a+1)X]+4a^3-18a^2+26a-12 .
\]
Let \(A_z^n=s_z+(z-y-2)c_z\).
The paid \(S(X\mathbf V)\) second row and actual normalized-terminal
second row of the old-second-1 framework, now at \(z\), give
\[
 H=A_z^n P_X(y)+\xi_z R_X(z)-4e s_z z+4e c_z y=0,\qquad
 G_n=A_z^n B_{R_T}^n(y)+\beta_z R_T(z)=0 .
\]
The first is the usual moment-free cubic multiplied by \(4e s_z\);
the second is the actual terminal row multiplied by \(2H_0e s_z/D\).
Use the lowered terminal polynomial
\[
 G=(hG_n-[X^2]B_{R_T}^n\, H)/e .
\]
The coefficient multiplying \(A_z^n\) is affine in \(y\), so this
is quadratic in \(y\) as well as \(T\). Division by \(e\) is exact
on the five literal model monomials. This also reflects the
rank-one residue: modulo \(e\), the pole parts of \(F_R,B_R\)
are multiples of \(R(b)\); removing the highest coefficient
via the \(R_X\) row removes that residue. No \(A_z\), physical
tap, or terminal model value is divided out.

### One endpoint normalization for all three old penultimates

Write \(K_n=2DK,\ C_n=3S_2DC,\ f_n=(J-I)K_n\).
The identities \(K_n(1)=D,\ K_n(a)=-DS_2,\ K_n(b)=-S_2 e\)
and \(C_nK_n-2H_0Q=-3S_2D f_n\) give a common normalized form
of the paid saturated endpoint row. For \(Q_\tau=Q/(X-\tau)\)
put
\[
 (\sigma_1,\eta_1)=(-1,S_2),\quad
 (\sigma_a,\eta_a)=(1,1),\quad
 (\sigma_b,\eta_b)=(e,D),\qquad
 P_\tau=(\sigma_\tau C_n-3\eta_\tau f_n)/(X-\tau).
\]
The three quotients are exact. Starting from the true scalar
endpoint formula with first multiplier \(C(y)K[y,\tau]-\gamma
Q_\tau(y)\), clear \(6S_2D^2\) and cancel \(D,DS_2,S_2\) for
\(\tau=1,a,b\), respectively. This yields
\(\Delta_T(P_\tau(y)QF^\tau-\sigma_\tau C_n(y)
Q_\tau[F^\tau+(y-X)B])=0\).
Here \(F^\tau=L_0+\tau B\), with \(L_0,B\) as in the
fresh-terminal scalar endpoint proof. Substituting
\(\sigma_\tau C_n(y)=(y-\tau)P_\tau(y)+3\eta_\tau f_n(y)\)
gives the grouped quadratic row
\[
 E_\tau=\Delta_T\Bigl(Q_\tau\bigl[(X-y)P_\tau(y)(L_0+yB)
             -3\eta_\tau f_n(y)(L_0+(\tau+y-X)B)\bigr]\Bigr)=0 .
\]
This uses the true endpoint mean plane and the first calibration,
not a fitted representative. Its degrees in \(y,T\) are each at
most two.

### Exact old degree and shared local guards

For each literal \((z,\tau)\), let \(P(y)\) be the padded
quadratic Bézout determinant of \(G,E_\tau\) in \(T\), and
\(\Phi(a)=\operatorname{Res}_{3,8;y}(H,P)\). Every actual common
finite \(y,T\) is retained, including specialization of a
leading coefficient. The exact old degree caps of the ascending
\(y\)-coefficients are
\[
 \begin{array}{c|cc}
 z&H&G\\ \hline
 a&(10,9,8,7)&(13,12,11)\\
 b&(7,5,5,4)&(10,8,8)
 \end{array}
 \qquad
 E_\tau:(d_\tau,d_\tau,d_\tau),\quad (d_1,d_a,d_b)=(9,7,10).
\]
At old infinity, all three roots of \(H\) have \(y=O(a)\):
the \(H(a,aY)\) cubic divided by \(a^{10}\) for \(z=a\)
or \(a^7\) for \(z=b\) has bounded coefficients with limiting
leading coefficient \(3\) or \(6\), respectively. Hence \(G\)
grows at most as \(a^{13}\) or \(a^{10}\), and \(E_\tau\)
at most as \(a^{d_\tau+2}\) at each root. The product formula
with the \(H\) leading coefficient to pad eight bounds the old
degrees of \(\Phi\) by \(146+6d_\tau\) for \(z=a\) and
\(104+6d_\tau\) for \(z=b\).

The finite and reciprocal simple Hensel centres used for local
factor removal are as follows. A pair of orders is the lower
order of every \(G\) coefficient and every \(E_\tau\) coefficient,
respectively, in the indicated old prime. The same pair applies
to both allowed \(\tau\)'s for that second clock.

| Old prime | Centre | For \(z=a\) | For \(z=b\) |
| --- | --- | --- | --- |
| \(a-1\) | \(y=3\) | \(3,3\) | \(3,3\) |
| \(a-2\) | \(y=2\) | \(3,3\) | \(2,2\) |
| \(a-2\) | reciprocal centre | \(2,0\) | not used |
| \(a-3\) | \(y=1\) | \(1,1\) | \(1,1\) |
| \(P_5\) or \(P_3\), respectively | \(y=z\) | \(1,1\) | \(1,1\) |
| same old \(C(z)\) prime | reciprocal centre | \(2,0\) | \(2,0\) |

The replay works over exact polynomial quotients, lifts every
centre to fourth order, and checks these orders on the five
literal terminal-model monomials and all scalar moment
coefficients before specializing the sealed head. The binary pads
are three for \(H\) and two for each terminal polynomial in
the reciprocal coordinate. The \(T\)-Bézout determinant is
homogeneous of degrees two and two, so each centre pays twice
the sum of its two orders. As in the old-second-1 proof,
the binary content of \(H\) is a unit and all other normalized
root-pair evaluations have nonnegative order.

Thus the common factors paid are \((a-1)^{12}(a-3)^4\),
with \((a-2)^{16}P_5^8\) for \(z=a\) and
\((a-2)^8P_3^8\) for \(z=b\).
The same padded comparison of the lowered and unlowered
terminal resultants pays \(h^4\): on \(H=0\), \(G=(h/e)G_n\);
\(\operatorname{lc}_y H=-h c_z\); and \(e,c_z\), and the
unlowered row denominators are units locally at \(h=0\).
For the remaining \((z,\tau)=(a,b)\) extra factor,
\(P_b\) is proportional to \(P_X\) mod \(e\) and
\(H=A_a^n P_X\) there. The two simple \(P_X\) roots are
separate from \(A_a^n\); each makes the \(E_b\) row vanish
modulo \(e\), since its second multiplier has \(\sigma_b=e\).
This pays \(e^4\). All removed factors are forbidden in
the regular literal role. No exceptional restore is silently
dropped: in particular \(e=0\) and \(a=2,3\) are different
already-audited affine exceptions.

### True third-row cuts and the four complete real covers

The actual length-three input with model
\(f=L(X-z)K-\gamma(y-z)Q\), \(L=C(y)\), has mean
\(L(X-z)\mathbf V-\gamma(y-z)EQ\).
It vanishes at both actual early live positions, so its
paid length-four primitive agrees with the input at the
actual third. With \(r=B_{R_T}(y)\), \(p=B_{Jf}(y)\), the
same corrected-line comparison as before gives at the
remaining old third \(d\)
\[
 r[L(d-z)-F_{Jf}(d)]+pF_{R_T}(d)=0 .
\]
Here \(d\) is the unique old label other than \(z,\tau\).
For the alternative third clock \(w\) outside the old
labels, use \(u_w\Omega(y)=u_y\Omega(w)\) and test
\[
 L\Omega(y)\,[r(f-Jf)+p R_T](w)
 -(J-I)K(y)\Omega(w)\,
 [r(F_{Jf}-L(X-z))-pF_{R_T}](w)=0 .
\]
The evaluation is homogeneous in pad four at the scalar
numerator/denominator of \(w\). Neither read fits a tap
or divides by the terminal response.

| \((z,\tau)\) | Raw / retained degree | Old boxes | Cubic first boxes | Matched first / terminal lifts | Strict thirds | Old / non-old third margin \(>\) |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| \((b,1)\) | \(158/106\) | 40 | 118 | \(40/40\) | 80 | \(2^{-9},2^{-30}\) |
| \((b,a)\) | \(146/94\) | 28 | 84 | \(28/28\) | 56 | \(2^{-6},2^{-30}\) |
| \((a,1)\) | \(200/124\) | 50 | 144 | \(50/50\) | 100 | \(2^{-12},2^{-44}\) |
| \((a,b)\) | \(206/118\) | 38 | 110 | \(38/38\) | 76 | \(2^{-3},2^{-39}\) |

Every degree pivot used separates, and no approximate collision
filter discards a candidate. The four covers share one
sealed-head setup and the same symbolic and interval pipeline.

### Consequence: both initial live labels are non-old

Keep the fixed-head causal physical chart, real ordinary order
ten, the nonzero grouped defect mean and no pure mean kernel
through length three, with its usual feed, isolation, adjoint,
distinctness and share assumptions. Allow either old family,
either endpoint type and every allowed mask.

The [old-first exclusion](#consequence-the-first-live-clock-is-always-non-old)
already treats the first slot. If the second is old and the
terminal is old, apply the [old-terminal start theorem](#an-old-terminal-requires-two-new-initial-live-clocks).
If the terminal is non-old, the [neither-endpoint-old theorem](SDIRK16-NONZERO-MEAN-NO-EARLY-KERNEL.md)
makes the penultimate old, and the [positive-mask exclusions](SDIRK16-OLD-TERMINAL-OFF-MASK.md#non-old-terminal-sole-mask-at-the-old-penultimate)
make the inventory empty. The [complementary old-second proof](#non-old-terminal-after-a-non-old-first-and-an-old-second-complementary-family),
including the affine-intersection old frame, and the
[affine zero-scale and missing-old-defect proofs](#affine-exceptional-mixed-starts-with-a-non-old-terminal)
dispose of their cases. The old-second-1 proof and the four present
roles exhaust the regular affine choices. Thus neither of the
first two live labels is old, under these physical guards.

This does not settle the linked two-non-old-start chronologies
or eliminate a general sixteen-stage tableau. In particular,
for a non-old terminal in this chart the two middle live labels
and the penultimate are the three old labels; work on that
remaining linkage is separate. The unrestricted real strict
SDIRK10 interval is unchanged.

Replay with `python3 -B sdirk16-affine-fresh-terminal-side-second-all.py`.
Use `--clock-one` for the two old-second-1 roles, or
`--all-old-second` for all six roles. The two original invocations
keep their sealed-head precisions and their output counts. Pin the
[former old-second-1 source](https://github.com/dzhang314/RKResearch/blob/65faca3de06380034a0d9f038efda1fcec3c5574/ai-generated/upper-bounds/real-algebraic/sdirk16-affine-fresh-terminal-old-one-both-penultimates.py) and the
[former side-second source](https://github.com/dzhang314/RKResearch/blob/65faca3de06380034a0d9f038efda1fcec3c5574/ai-generated/upper-bounds/real-algebraic/sdirk16-affine-fresh-terminal-side-second-all.py) for the historical exact checks.
The exact written result is not a Lean assertion.

The author replay hashes for the earlier standalone old-second-`b`,
penultimate-1 source and the shared old-second-`b` source are
`8ec9a1cf60f68a9cd08405f60e9ed4e197b117de054f49dae2bc0afc5c46e88f`
and `b17cb94210c43233bd017046c4bad281d7acb0a4fab452a110283256875ecf9e`.
The present shared replay reproduces both old-second-`b` covers,
without retaining duplicate tracked programs.

## Complementary linked non-old terminal with old penultimate 1

**Result.** Keep the real ordinary order-ten width-sixteen
fixed-head causal physical six-site chart, actual feed, protected
isolation, weighted adjoint, distinctness and nonzero shares,
nonzero grouped defect mean, and no pure mean kernel through
length three. Let \(b=4-a\), \(t=0\), and assume zero masks.
The first live clock \(y\), second \(z\), and terminal \(T\) are
all non-old; the penultimate is \(1\), and the connecting
strict coefficient \(S_{zy}\) is nonzero. This chart is
impossible, in either order of the actual middle labels \(a,b\).
The side penultimate and affine family are outside this proof.

### A scalar terminal graph from the first two paid rows

Set \(r=a(4-a)<4\), \(s=r/2-1\ne0\),
\(K=-X^2/2+2X-1\), \(f=(J-I)K\),
\(L=C_n=3sC=(5-X)s-2(X-1)\), and \(\gamma=1/(3s)\).
Then \(Q=(X-1)(X^2-4X+r)=3sf+LK\).
The first row gives \(C(y)V_y=\gamma Q(y)\ne0\) and
\(L(y)u_y=-3sf(y)\). Write
\(\Delta=z-y\), \(\nu=\Delta-2\), and
\(\delta=S_{zy}V_y=\gamma Q(z)-C(z)V_z\ne0\).
The commutator has \(Z_y=-V_y\) and \(Z_z=\nu\delta-V_z\).
Use the earlier correction \(F_R(i)=R(i)/K(i)\) on the old labels,
\(U_R=(KF_R-R)/Q\), \(B_R=CU_R/\gamma-F_R\).
For the true terminal input, its first two mean values are
zero. Its corrected line gives
\[
 \Delta V_z B_{R_T}[y,z]+\delta[U_{R_T}(z)/\gamma+\nu B_{R_T}(y)]=0 .
\]
This follows by replacing \(Q(z)\) in its corrected second
entry \(Q(z)U_{R_T}(z)-V_zF_{R_T}(z)\) using the actual
\(S\mathbf V\) relation. For the true primitive of \(X\mathbf V\),
the corresponding first and second values are \(yV_y\) and
\(zV_z+y\delta\). Replace the divided difference of \(B_{R_T}\)
by that of \(p_X=X+B_{J(XK)}\), and the second bracket by
\(y+U_{J(XK)}(z)/\gamma+\nu p_X(y)\).
Here \(p_X=1/4\) and \(U_{J(XK)}(z)/\gamma=(1-3z)/4\)
by the complementary old interpolation. Since \(\delta\ne0\),
the paid bracket gives \(z=(3y-1)/2\).

Put \(q_j=\mathcal M(X^jQ)\), and
\[
 D=q_2-(y+z)q_1+yzq_0,\quad
 N=q_3-(y+z)q_2+yzq_1,\qquad T=N/D .
\]
Indeed \(D=D_T\ne0\) isolates the terminal in scalar precision.
If \(d_x=q_2-xq_1,\ n_x=q_1-xq_0\), the cardinal identity is
\(\Omega(x)=d_xD-n_xN\) at \(x=y,z\).
Thus \(\Omega(y)=D_T D_z\ne0\) and
\(u_z\Omega(y)=u_y\Omega(z)\). Define the two cleared
early responses
\[
 V=L(y)\Omega(y)K(z)+3sf(y)\Omega(z),\qquad
 W=\frac{L(y)f(z)\Omega(y)-L(z)f(y)\Omega(z)}{\Delta}.
\]
They are exactly \(L(y)\Omega(y)V_z\) and
\(L(y)\Omega(y)\delta/\Delta\) at physical frames, so \(W\ne0\).

For the actual terminal model scaled homogeneously by \(D^2\),
\(R=D^2R_T\), put
\(g=B_R[y,z]\), \(h=U_R(z)/\gamma+\nu B_R(y)\).
The paid terminal graph row is \(G=gV+hW=0\).
The paid endpoint row comes from the actual terminal and
penultimate mean plane: its zero-corrected-line combination
has model \(Q_1 A\), \(Q_1=X^2-4X+r\), \(A(1)=1\),
and zero means at \(y,z\). The established
[saturated endpoint interpolation](#two-endpoint-equations-with-only-biquadratic-degree)
with \(n=L(y)K[y,1]-Q_1(y)\) and first cardinal
\(L(y)u_y=-3sf(y)\) gives
\[
 \Delta_T\!\left(nQF^1+\tfrac12 L(y)Q_1
           [F^1+(y-X)B]\right)=0 ,
 \quad B=q_2-Tq_1+X(Tq_0-q_1),\quad
 F^1=X(q_2-Tq_1)-(q_3-Tq_2)+B .
\]
Write \(E\) for its homogeneous numerator after \(T=N/D\)
in pad two. This comparison does not assume the second tap
zero or replace the second calibration by the first one.

### Remove graph and literal old-first ghosts without missing a physical root

The rows \(G,E\) lie in the third and second powers of
the ideal \((D,N)\), with the correct binary \(y\)-pads.
For the nontrivial multiplier check set
\[
 A=\frac{L(y)f(z)-L(z)f(y)}{z-y},\qquad
 B_*=\frac{yL(y)f(z)-zL(z)f(y)}{z-y},
 \quad M_*=f_3(L_1yz+L_0(y+z)).
\]
Here \(f_3=[X^3]f\), \(L=L_0+L_1X\) in this display only.
Before simplification the \(D,-N\) coefficients of \(W\) are
\(q_2 A-q_1 B_*,\ q_1 A-q_0 B_*\).
Adding to this pair \(M_*(N,D)\) leaves \(W\) fixed.
Since \(A-M_*(y+z)\) and \(B_*-M_*yz\) have degree at most
two in \(y,z\) by exact expansion, both reduced coefficients
of \(W\) have \(y\)-degree at most two. The coefficients of
\(V\) in \(D,N\) have degree at most four. The multipliers
\(g,h\) are quadratic in \(D,N\), with coefficient degrees
at most one and three. Hence \(G\) belongs to the cubic
ideal power with multiplier pad five, total pad eleven.
Similarly \(E\) has multiplier pad two and total pad six.
All \(q_j\) are affine in \(r\), so both outer old-degree
caps are five, and \(\Phi=\operatorname{Res}_{11,6;y}(G,E)\)
has old cap 85.

The
[universal binary graph-resultant rule](SDIRK16-OLD-TERMINAL-OFF-MASK.md#nested-graph-gain-retains-the-actual-first-clock-in-all-six-roles)
pays \(\mathcal N^6\), where
\(\mathcal N=\operatorname{Res}_{2,2;y}(D,N)\), old degree four.
Here is the needed fibre retention, independent of whether
\(\mathcal N\) vanishes elsewhere in the same old fibre.
In the universal coefficient ring for \(D,N\) and the
binary multipliers, translate the proposed common finite
root \(y_*\) to zero and invert \(D(0)\). The equations
\(G(0)=E(0)=0\) independently solve for the constant
coefficients of the multipliers of \(D^3,D^2\).
The resulting ring is a domain with the coefficients
of \(D,N\) still independent, so their universal resultant
is nonzero in that domain. The polynomial identity
\(\Phi=\mathcal N^6(\Phi/\mathcal N^6)\) therefore forces
the quotient to vanish in this domain. Every actual common
\(y_*\) with \(D(y_*)\ne0\) specializes this conclusion,
even when the old graph norm is zero. Thus the division
does not remove an actual terminal frame.

There is also a simple old factor
\[
 J_*=r^3+9r^2-72r+84 .
\]
At any root, \(y_*=(5s+2)/(s+2)\) satisfies
\(Q_1(y_*)=0\) and \(L(y_*)=0\), so \(f(y_*)=0\) by
\(Q=3sf+LK\). Here \(s+2\ne0,\ s\ne0\), and \(y_*\ne1\).
Both \(V,W\), and thus \(G\), vanish at this literal
old-first ghost. The two endpoint multipliers \(n,L(y_*)\)
vanish as well. The replay separates the derivative resultant
of \(J_*\) and its resultant with \(\mathcal N\), so the
roots are simple and the graph norm is a unit there.
Hence \(J_*\) divides the graph quotient. If a physical
first clock shared such an old parameter it would be
distinct from the old \(y_*\). Two distinct common
finite roots of the padded rows force at least two
independent Sylvester null vectors by evaluation, hence
determinant valuation at least two at the old parameter.
The retained quotient still vanishes there. No approximate
coincidence is used to remove a candidate. The final
projection has degree \(85-24-3=58\).

### One chronological norm for both possible third labels

Form the actual length-three input
\(W(X-y)\mathbf V-V(S-I)\mathbf V\), with model
\(F=W(X-y)K-Vf\). Its first two means vanish, since
\(W\Delta V_z=V\delta\). At an old clock \(i\) its value
is \(\chi_i F(i)\), with \(\chi_i=1-u_i/K(i)\ne0\).
Put
\(\mathscr R=B_R(y)(J-I)F-B_{JF}(y)R\).
If \(i\) is the actual third label, the primitive matches
the input there; the corrected comparison gives
\(\mathscr R(i)=0\). At the actual fourth label \(j\)
the primitive may gain exactly \(S_{ji}\chi_iF(i)\), so
\[
 \chi_j\mathscr R(j)=B_R(y)S_{ji}\chi_iF(i).
\]
In particular one must not impose both zero merely because
both middle labels are old. An independent expanded
four-row check uses the unscaled input
\(F_0=\delta(X-y)K-\Delta V_z f\).
If \(\Psi_i\) is the determinant of the first three
physical reads of \(\mathbf V,X\mathbf V,EQ\), then
\[
 \Psi_i=V_i[(y-i)V_yQ(z)-(z-i)V_zQ(y)],\qquad
 V_y(\mathbf v_{F_0})_i=-\gamma\Psi_i .
\]
Expanding the unit lower triangular four-row action
verifies the two initial zeros, the prefix determinant,
and the two chronological signs. Thus the genuine zero
third input is precisely the prefix-rank loss, and only
then the fourth equation automatically has zero extra gain.

There is also a useful equivalent scaled input
\(F_*=g(X-y)K+h f\). Indeed \(W F_*=g F\) from the
paid terminal row, with \(W\ne0\) physically. No division
by \(g\) is used, and if \(g=0\) the new necessary test
simply vanishes. For either input, if its coefficients
of \((X-y)K,f\) are \(u,v\), the complementary first
corrected coefficient is \(B_{JF}(y)=(u+3v)/4\).
Reduce \(\mathscr R\) modulo the quadratic \(Q_1\):
if the remainder is \(c+dX\), the necessary third
condition in either order is the single algebraic norm
\(c^2+4cd+rd^2=0\). Both input scalings give such
necessary norms. Each demands at least one possible
third zero, not that both labels be third.

The exact retained degree-58 cover has 30 old boxes, one
strictly outside \(r<4\); the other boxes give 166 first
boxes and 29 matched first boxes. At each match at least
one of the two chronological norms separates by \(>2^{-37}\),
ruling out either physical middle order. No collision filter,
third tap fit or terminal-root pivot is needed. Replay
`sdirk16-complementary-fresh-terminal-linked-penultimate-one.py`
beside the tracked exact sealed providers. This is a written
exact chart exclusion, not a Lean or unrestricted stage bound.

## Complementary linked non-old terminal with a side-old penultimate

**Result.** Keep the real ordinary order-ten, width-sixteen fixed-head causal physical six-site chart, the actual feed and protected isolation, weighted adjoint, six distinct live sites of nonzero share, nonzero grouped defect mean, and no pure mean kernel through length three. Let the complementary old family be \(1,a,b=4-a\), with zero masks. Suppose the first two live clocks \(y,z\) and terminal \(T\) are non-old, the penultimate \(\tau\) is one of the side-old labels, and \(S_{zy}\ne0\). This chart is impossible, for either side choice of \(\tau\) and either order of the other two old labels between \(z\) and \(\tau\). Neither an affine conclusion nor an unrestricted real stage bound is asserted.

### Literal relabeling and the paid endpoint

Only after the physical complementary identities have been derived, let \(a=\tau\) be a scalar name for the actual side-old penultimate and \(b=4-a\) its other side label. This is not a permutation of the old or live rows. Indeed \(r=ab,\ s=r/2-1,\ K=-X^2/2+2X-1,\ f=(J-I)K,\ L(X)=(5-X)s-2(X-1)\), and \(Q=(X-1)(X^2-4X+r)\) are unchanged under interchange of the names of the two sides. So are \(F_R,U_R\): their interpolation input is the unordered pairs \((i,R(i)/K(i))\), and \(U_R=(KF_R-R)/Q\). The terminal model still uses the literal actual \(T\). The common paid first-two equations keep exactly their previous chronological reads, and the endpoint factor \(Q_\tau=Q/(X-\tau)\) uses the real penultimate value. The middle comparisons remain at the physical third and fourth labels, in that order; they are not interchanged by this change of scalar parameter. Their unordered possible third labels are \(1,b\).

Use the preceding [linked penultimate-1 proof](#complementary-linked-non-old-terminal-with-old-penultimate-1) for the actual grade-four \(S(X\mathbf V)\) equation forcing \(z=(3y-1)/2\) and for \(D,N,V,W,R=D^2R_T\) and \(G=gV+hW=0\). The same \(D\ne0\) isolates the literal \(T\), and \(W\ne0\) since the real connecting strict coefficient is nonzero. The replay rechecks that the complementary \(B_R\) and \(sU_R\) do not depend on \(r\). The same first-two equations and cleared model are used below, with a different endpoint mark.

For the other necessary row, the zero-corrected-line combination of the two actual endpoint inputs has model \(Q_\tau A\), \(\deg A\le2\), with \(A(\tau)=1\). Both middle old labels are unmasked and off the endpoints, forcing the two old factors. If \(A(\tau)=0\), the old interpolant vanishes, so at the non-old zero-mean sites \(y,z\) the model itself also vanishes. This gives three distinct zeros of \(A\) and contradicts a nonzero combination of the endpoint means. The common saturated endpoint identity, applied with first \(y\) and the other off-endpoint non-old \(z\), is
\[
 \Delta_T\{nQF^\tau+K(\tau)L(y)Q_\tau[F^\tau+(y-X)B]\}=0,\qquad
 n=L(y)K[y,\tau]-Q_\tau(y),
\]
where
\[
 \Delta_T(P)=\mathcal M((X-T)(J-I)P),\quad
 B=q_2-Tq_1+X(Tq_0-q_1),\quad
 L_0=X(q_2-Tq_1)-(q_3-Tq_2),\quad F^\tau=L_0+\tau B .
\]
This is the paid endpoint mark, not the first-row calibration at \(z\). The only canceled site factors in the common identity are \(\tau-y\) and \(\Omega(y)\), nonzero at the actual distinct sites.

For a side penultimate \(K(\tau)=s\ne0\), and \(n=s(5-y)K[y,\tau]\). Divide by \(s\), a true old-defect guard. With \(h_y=(5-y)/2\) the expression inside the mark is exactly
\[
 Q_\tau(C_A L_0+C_B B),\qquad
 C_A=h_y[X(4-\tau-y)+\tau y-2]-2(y-1),\quad
 C_B=h_y[\tau y(4-X)-2(\tau+y-X)]-2(y-1)(\tau+y-X).
\]
Indeed first use \(C_A=(X-\tau)h_y(4-\tau-y)+L(y)\) and \(C_B=\tau(X-\tau)h_y(4-\tau-y)+L(y)(\tau+y-X)\), then \(2s=\tau(4-\tau)-2\). Both multipliers have old degree at most one and \(y\)-degree at most two. The normalized mark has prehomogeneous \(a,y,T\)-caps \(4,2,2\). Its homogeneous pad-two numerator \(E\) at \(T=N/D\) has old cap eight, binary \(y\)-pad six, and belongs to the square of the binary graph ideal \((D,N)\).

### Exact projection without omitting a physical first clock

The lowered response coefficients and graph syzygy from the linked penultimate-1 proof give \(G\) binary \(y\)-pad eleven and membership in the cube of \((D,N)\). Its old cap is five in \(r\), ten in \(a\): \(V,W\) have old cap six and the homogeneous terminal model contributes at most four. Thus the padded resultant \(\Phi=\operatorname{Res}_{11,6;y}(G,E)\) has old cap \(6\cdot 10+11\cdot 8=148\). The binary graph factor is \(\mathcal N^6\) for \(\mathcal N=\operatorname{Res}_{2,2;y}(D,N)\), old cap eight. The same universal \(D(0)\)-localized coefficient argument as in the linked penultimate-1 proof retains every genuine common \(y\) with \(D(y)\ne0\) after graph deflation, even if another first clock in the same old fibre makes \(\mathcal N=0\).

There is a simple extra old factor \(J_b=a^3-3a^2-6a+14=-2L(b)\). At any root, the literal old candidate \(y=b\) has \(L(y)=Q_\tau(y)=0\), hence \(f(y)=0\) from \(Q=3sf+LK\). Here \(b\ne1\) and \(s\ne0\): otherwise \(L(b)=0\) forces \(b=1,a=3,s=1/2\). Also \(a,b\) are distinct at every root of \(J_b\). Thus \(z-y=(y-1)/2\ne0\), \(V=W=0\), and both endpoint multipliers in the original bracket vanish. This exact common root gives \(J_b\mid\Phi\). The replay checks \(J_b\) squarefree and coprime to the graph norm, so it also divides the graph quotient. If an actual non-old \(y\) were a common root in the same old fibre, it would differ from the old \(b\). Two finite evaluation nulls of the padded Sylvester system are independent and force determinant valuation at least two. The genuine old fibre is still retained after removing the simple factor. No approximate old-clock coincidence is used.

The retained old projection \(\Phi/(\mathcal N^6 J_b)\) therefore has degree \(148-48-3=97\). Its leading coefficient, the graph leading coefficient before division, and every lifted first-polynomial leading coefficient separate.

### Compare the literal third read in either order

Use both actual length-three inputs \(F=W(X-y)K-Vf\) and \(F_*=g(X-y)K+hf\) and their grade-four primitives from the preceding proof. Their mean difference \(W\mathbf v_{F_*}-g\mathbf v_F=G(S-I)\mathbf V\) is zero, so both have zero first and second reads. For each input the same residual \(\mathscr R=B_R(y)(J-I)F_\bullet-B_{JF_\bullet}(y)R\) must vanish at the actual chronological third \(i\); at the actual fourth \(j\) the identity is \(\chi_j\mathscr R(j)=B_R(y)S_{ji}\chi_iF_\bullet(i)\), with \(\chi_x=1-u_x/K(x)\ne0\) at an unmasked old label. Both identities apply at the unchanged literal labels.

Reduce each \(\mathscr R\) modulo \(Q_\tau=(X-1)(X-b)\): for remainder \(c+dX\), its norm is \((c+d)(c+bd)=c^2+(1+b)cd+bd^2\). A physical frame makes both input norms zero because the actual third lies among \(1,b\). At a lifted box either norm may exclude the frame; a nonzero norm excludes both orders, rather than requiring both old-label residuals to vanish.

The exact same-byte replay has 47 real old boxes, 242 first-clock boxes, and 47 matches of \(E=G=0\) not already separated by evaluating \(G\). At every match one of the two chronological norms separates by more than \(2^{-40}\). All old boxes are included, without a collision filter or terminal-root computation. Run `sdirk16-complementary-fresh-terminal-linked-penultimate-side.py` beside the tracked sealed provider `sdirk16-affine-linked-terminal-one-old-a-exclusion.py`. This is a written exact fixed-head exclusion, not a Lean proof or an unrestricted sixteen-stage exclusion.

## Completion of the complementary fixed-head chart

Keep the real ordinary order-ten width-sixteen fixed-head causal physical six-site chart with actual feed and protected isolation, weighted adjoint, distinct clocks and nonzero masses and shares, \(M\mathbf g\ne0\), and no pure mean kernel through length three. The old labels are \(1,a,b=4-a\) and the third old strict tap of the complementary branch is \(t=0\). The preceding result completes the exclusion of this specified complementary chart. This is not a classification of all sixteen-stage tableaux.

The prior [two-new-start consequence](SDIRK16-OLD-TERMINAL-NEEDS-TWO-NEW-STARTS.md#consequence-both-initial-live-labels-are-non-old) gives non-old initial \(y,z\) with no tap, endpoint or mask assumption. There are exactly three old and three non-old labels among the six live sites. All old defects are nonzero: \(K(1)=1/2\), \(K(a)=K(b)=s\ne0\), and \(\gamma=1/(3s)\) is nonzero. Thus neither an affine primitive-scale exception nor an affine missing third defect is permitted by this complementary entrance. The paid old-null rank argument is independent of endpoints: if two old labels were masked, (1) of the [complementary old-pair proof](SDIRK16-COMPLEMENTARY-OLD-PAIR.md#paid-spaces-and-endpoint-projection) would force their two mean entries on all old-null inputs onto one line, contradicting surjectivity supplied by the nine paid physical columns and nonzero shares. Only zero masks or one old mask need checking.

In the following table, **Off-mask** denotes `SDIRK16-OLD-TERMINAL-OFF-MASK.md`; **Two starts** denotes `SDIRK16-OLD-TERMINAL-NEEDS-TWO-NEW-STARTS.md`; **Terminal mask** denotes `SDIRK16-MASKED-ONE-TWO-NEW-STARTS.md`. The listed headings determine the exact prior physical scopes. The scalar symmetry of the two side labels is only a relabeling after the complementary identities, not reordering any physical stage.

| Actual \(T,\tau\) | Inventory and connecting \(S_{zy}\) | Closing result |
| --- | --- | --- |
| \(T\) old, either type of \(\tau\) | Sole old mask at \(T\), any tap | Terminal mask: first part and “Masked terminal 1 and an old penultimate label” for \(T=1\); “Side-terminal mask after two non-old first labels” for side \(T\), either \(\tau\) type. |
| \(T,\tau\) old | Sole old mask at \(\tau\), any tap | Off-mask, “Old penultimate mask after two non-old first labels.” |
| \(T\) old, either type of \(\tau\) | Sole old mask at neither endpoint, any tap | Off-mask, opening “Old terminal, with the single mask off both endpoints.” |
| \(T\) old, either type of \(\tau\) | No masks, zero tap | Off-mask, “Complementary SDIRK10: no masks, terminal 1, and zero second strict coefficient” and “Complementary side old terminals with no mask and zero second strict coefficient.” Both permit either \(\tau\) type. |
| \(T=1\), either type of \(\tau\) | No masks, nonzero tap | Off-mask, “Linked complementary terminal 1 and an old penultimate: the zero-mask case” and “Linked complementary terminal 1 with a non-old penultimate.” |
| \(T\) side old, either type of \(\tau\) | No masks, nonzero tap | Off-mask, “Complementary linked side terminal with either old penultimate” and “Complementary linked side terminal with a non-old penultimate.” |
| \(T,\tau\) both non-old | Any permitted mask inventory, any tap | `SDIRK16-NONZERO-MEAN-NO-EARLY-KERNEL.md`; complementary coverage permits all masks. |
| \(T\) non-old, \(\tau\) old | Sole old mask at or off \(\tau\), any tap | Off-mask, “Non-old terminal, old penultimate, mask off the endpoints” and “Non-old terminal, sole mask at the old penultimate.” |
| \(T\) non-old, \(\tau\) old | No masks, zero tap | Off-mask, “Complete the fresh-terminal zero-tap chart,” complementary cases \(1\) and side \(\tau\). |
| \(T\) non-old, \(\tau\) old | No masks, nonzero tap | Two starts, the two linked non-old-terminal sections immediately above, covering \(\tau=1\) and either side. |

Any exceptional zero strict connecting coefficient is retained in the zero-tap rows, not divided away. Degenerate \(G\) or \(E\) coefficients, zero terminal corrections and incidental near-collisions are not a new physical chart: the linked new-terminal proofs use the true \(D_T\ne0\) and the full retained real covers. The union excludes \(t=0,\ b=4-a\) in this nonzero-mean, no-length-three-kernel fixed-head chart. It says nothing about the separate affine branch, a paid early mean kernel, zero defect mean, or other physical width-sixteen charts. The unrestricted real strict SDIRK10 interval remains **15–17**.

## Affine zero primitive scale with two non-old starts

Keep the real ordinary order-ten width-sixteen fixed-head causal physical six-site chart, with actual feed, protected isolation, weighted adjoint, distinct clocks and nonzero masses/shares, nonzero grouped defect mean and no pure mean kernel through length three. Assume affine \(b=2a-1\), primitive scale \(\gamma=0\), and two non-old initial live clocks \(y,z\). This chart is impossible, without assumptions on the terminal label, penultimate label, mask inventory or initial strict tap.

The existing affine zero-scale entrance identifies \(a=2,b=3,K=X/2,C=1-X/2\) or \(a=3,b=5,K=1/2,C=1-X\). The two cases have all old defects nonzero and \(C\) vanishes at an old label only. Therefore \(C(y),C(z)\ne0\). The true relation \((S-I)\mathbf V=-C(X)\mathbf V\) at scale zero gives \(V_y=0\) in the first row and then \(V_z=0\) in the second, even when the second row has nonzero first tap. The true commutator \(\mathbf Z=(XS-SX-S^2)\mathbf V\) has \(Z_y=Z_z=0\) as well. It still spans the old-null pure mean line: the old-null input of nonzero model \(K\) has nonzero mean by the mean isomorphism, and the commutator is triangular with diagonal \(-1\). This argument does not use either endpoint.

Let \(R_T\) be the sealed normalized actual terminal model, \(F_T\) interpolate \(R_T(i)/K(i)\) at the three distinct old labels, and \(U_T=(KF_T-R_T)/Q\), of degree at most one. The terminal mean itself vanishes at \(y,z\). Its corrected mean lies on the line of \(\mathbf Z\), so it vanishes at both rows. Since \(V_y=V_z=0\), the corrections there are \(Q(y)U_T(y)\) and \(Q(z)U_T(z)\). Thus \(U_T\) vanishes at two distinct non-old clocks, is identically zero, and forces \(R_T=KF_T\).

At \(a=2\) this requires \(R_T(0)=0\) and \([X^4]R_T=0\); at \(a=3\) it requires \([X^3]R_T=[X^4]R_T=0\). Each is a pair of quadratic polynomials in the actual \(T\), from the same sealed terminal basis. The two padded \(4\times4\) Sylvester determinants separate from zero respectively by \(>2^{15}\) and \(>2^7\), including any candidate leading-degree drop. Hence neither pair has a common finite terminal. This uses an actual terminal model, not a claim that two zero early defects imply a zero strict tap. It strengthens the prior old-terminal and zero-tap subcases, while leaving the distinct affine \(K(b)=0\) and regular linked cases untouched.

Replay `sdirk16-affine-zero-scale-two-nonold-starts.py` beside the tracked `sdirk16-affine-linked-terminal-one-old-a-exclusion.py` provider. The standalone tiny exact replay is a reusable numerical witness; it does not constitute an unrestricted stage bound.

## Fresh terminal in the affine missing-old-defect chart

**Result.** Keep the real ordinary order-ten width-sixteen fixed-head causal physical six-site chart, actual feed, protected isolation, weighted adjoint, distinct live clocks and nonzero masses and shares, nonzero grouped defect mean and no pure mean kernel through length three. Let the affine old labels be \(1,a,b=2a-1\), with \(K(b)=0\), zero masks, two non-old starts \(y,z\), a non-old terminal \(T\), and old penultimate \(\tau\). This chart is impossible for all three old penultimate labels and either order of the middle labels. No condition on the second strict coefficient is imposed. This does not use or prove an affine zero-scale exclusion, a regular affine exclusion, or an unrestricted stage bound.

### Two genuine early comparisons

Use the established affine \(K,C,\gamma\), \(Q=(X-b)Q_2\), \(Q_2=(X-1)(X-a)\), and \(f=(J-I)K\). The old parameter satisfies \(e=4a^3-24a^2+39a-17=0\), by the affine \(K(b)\) formula and the guarded old denominators. The three roots have distinct old labels, \(K(1),K(a)\ne0\) and \(\gamma\ne0\). From \(f+CK=\gamma Q\) write \(K=(X-b)K_1\), \(f=(X-b)f_2\); also \(f_2+CK_1=\gamma Q_2\). The replay works exactly modulo \(e\) for every old-model coefficient, with each division by a unit in \(\mathbb Q[a]/(e)\). The squarefree irreducible \(e\) has a complete three-box real cover.

Write \(\mathcal E\) for literal evaluation on the six live sites. The old-null pure mean line is spanned by \(u\mathcal E Q_2\): the zero old defect at \(b\) forces the old kernel entry \(k_b\ne0\), so an old-null pure vector has zero \(\mathbf k\)-coefficient, and its quadratic cardinal multiplier vanishes at \(1,a\). This is the same line as in the preceding missing-defect proofs, not the regular all-three-defect interpolation. The first-row identities give \(V_y=\gamma Q(y)/C(y)\), \(u_y=-f(y)/C(y)\), and \(Z_y=-V_y\). Thus \(C(y),f_2(y)\ne0\), and the actual commutator is \(\mathbf Z=(\gamma/f_2(y))u\mathcal E Q_2\). Put \(\nu=z-y-2\) and use the physical second row
\[
 \delta=S_{zy}V_y=f(z)+C(z)u_z,\quad
 V_z=K(z)-u_z,\quad Z_z=\nu\delta-V_z .
\]
Here \(\delta\) is not divided out. With \(q_j=\mathcal M(X^jQ)\) define
\[
 D=q_2-(y+z)q_1+yzq_0,\quad N=q_3-(y+z)q_2+yzq_1,\qquad DT=N,
\]
and \(\Omega(x)=(q_2-xq_1)^2-(q_1-xq_0)(q_3-xq_2)\). Then \(D=D_T\ne0,\ \Omega(y)=D_TD_z\ne0\) on the actual sites, and \(u_z\Omega(y)=u_y\Omega(z)\). Comparing the commutator value at \(z\) with its genuine line, and substituting the first calibration and the scalar cardinal ratio, gives the polynomial
\[
 E_0=C(y)\Omega(y)[-K(z)+\nu f(z)]
       +(y-b)\Omega(z)[-(1+\nu C(z))f_2(y)+\gamma Q_2(z)]=0 .
\]
We canceled only \(f_2(y)\ne0\). The polynomial vanishes identically at \(z=y\), by \(f+CK=\gamma Q\), so use \(E=E_0/(z-y)\); the actual \(y,z\) are distinct.

For the independent terminal equation put \(R=R_T\), \(r=R(b)\), and \(P=rJQ-JQ(b)R\). This is the model of the actual length-four combination \(r S(\mathcal E Q)-JQ(b)\mathbf v_{R_T}\); it has \(P(b)=0\) and is paid by the length-three literal \(\mathcal E Q\) input and the normalized actual terminal. It is **not** the b-cleared \(S(X\mathbf V)\) comparison, which is redundant here. Interpolate \(F_P(i)=P(i)/K(i)\) at \(i=1,a\) using an affine polynomial; \(U_P=(K F_P-P)/Q\) is then affine since \(K(b)=P(b)=0\). The corrected mean of this combination lies on \(\mathbb R\mathbf Z\). Denote
\[
 B(X)=C(X)(r+U_P(X))/\gamma-F_P(X),\quad \ell=B[y,z],\qquad
 h=\frac{r(C(y)+1)+U_P(z)}{\gamma}+\nu B(y).
\]
Its first corrected entry is \(V_y B(y)\), because the true first \(S(\mathcal E Q)\) read is \(Q(y)\). Its second corrected entry before comparison is
\(V_z B(z)+\delta[r(C(y)+1)+U_P(z)]/\gamma\):
the primitive has true second mean \(Q(z)+S_{zy}Q(y)=Q(z)+\delta C(y)/\gamma\), and \(\gamma Q(z)=\delta+C(z)V_z\).
The same pure line therefore gives \((z-y)V_z\ell+\delta h=0\).

Eliminate \(u_z\) between the last comparison and the commutator:
\[
\begin{split}
 &(1+\nu C(z)-\gamma Q_2(z)/f_2(y))u_z=K(z)-\nu f(z),\\
 &((z-y)K(z)\ell+f(z)h)+(-(z-y)\ell+C(z)h)u_z=0 .
\end{split}
\]
Cross multiply these two equations. Using \(f+CK=\gamma Q\), the cleared expression is a nonzero factor times
\[
 H_R=\ell(\nu f_2(y)-K_1(z))-f_2[y,z]h .
\]
Explicitly the factors in passing from the cross expression to \(H_R\) are \(\gamma Q_2(z)(z-b)(z-y)/f_2(y)\), all safe at an actual frame. No second coefficient, \(r\), early denominator coefficient of \(u_z\), or \(V_z\) is inverted. Thus the same \(H_R\) equation is necessary for every actual second tap.

### A degree-eighteen projection retaining the physical graph

For quadratic \(F=f_2\) and \(B\), the brace \(F(y)B[y,z]-F[y,z]B(y)\) is a linear combination of \(1,y+z,yz\). Hence the \(\nu\)-part of \(H_R\) has bidegree at most \((2,2)\), total at most three, and leading total form a multiple of \((z-y)yz\); the remaining terms have total degree at most two. The replay checks this for all five terminal model coefficient bases modulo \(e\). Scale \(R\) linearly to \(D^2R_{N/D}\) using the three sealed terminal-basis polynomials, and call the resulting row \(H\). Its binary bidegree caps are \((4,4)\), total at most seven; its top total form is a multiple of \((z-y)y^3z^3\). There is no terminal graph division here. For \(E\), the total-degree-seven terms of \(E_0\) cancel because \([X^3]f=[X^2]f_2\). The quotient has bidegree caps \((3,3)\), total at most five, and leading total form a multiple of \((z-y)y^2z^2\). This sign and cap are independently checked with free formal coefficients satisfying \(f_2+CK_1=\gamma Q_2\).

For \(\Phi(y)=\operatorname{Res}_{4,3;z}(H,E)\) the padded old-fixed \(y\)-cap first gives 24. In the reciprocal coordinates \(t=1/y,v=1/z\), reverse both binary factors in their actual pads. The two leading total forms just proved imply both reversed polynomials are in \((t^2,v-t)\). Indeed their constant terms vanish and their degree-one forms are multiples of \(v-t\), even if one leading coefficient is zero. The local-content resultant rule with height two and multiplicities \(1,1\) gives valuation at least two at \(t=0\), in the shifted coordinate \(v-t\). The reversed resultant is \(t^{24}\Phi(1/t)\) up to a fixed sign; thus the actual finite cap is 22.

One graph factor can be removed exactly. If \(\Omega(y_0)=0\), set \(\beta=q_1-y_0q_0,\ \xi=q_2-y_0q_1\). The replay separately checks \(\Omega\) has nonzero leading coefficient, simple roots, and is coprime to \(\beta\) and \(\xi-y_0\beta\), on each certified old fibre. At the graph base point \(z_0=\xi/\beta\ne y_0\), both \(D,N\) vanish. Also \(\Omega(z_0)=0\) by the symmetric identity \(\Omega(z_0)=(q_2-z_0q_1)D-(q_1-z_0q_0)N\), and therefore \(E(y_0,z_0)=0\). Locally, \(H\) is in the square of \((y-y_0,z-z_0)\) because it is homogeneous of degree two in \(D,N\); \(E\) is in its first power. The same local-content rule at height one, multiplicities \(2,1\), pays two powers at each simple root of \(\Omega\). Consequently \(\Omega^2\mid\Phi\), and this division preserves every actual \(y\), where \(\Omega(y)=D_TD_z\ne0\). No other finite factor is removed. The retained polynomial has degree \(22-4=18\) in each of the three old fibres, as certified by the leading enclosures.

### The actual endpoint marks exclude every penultimate

For each old fibre the degree-eighteen cover is followed by the full real cover in \(z\) of the better-separated polynomial of the \(H,E\) pair, with the other one used for exact separation. At every match \(D\) separates and the same \(T=N/D\) is used. Keep every box, regardless of proximity of labels.

For all three choices of \(\tau\), take a nonzero combination of the two actual endpoint inputs whose model \(G\) vanishes at \(b\). The combination has nonzero mean supported at \(\tau,T\), and cannot have zero model: a nonzero pure mean has quadratic cardinal numerator and cannot be supported at just two of the six distinct sites. The zero model value at \(b\) forces zero \(\mathbf k\)-coefficient in the actual old-null relation, even when \(b\) itself is the penultimate; in that relation \(\rho_b=0\). Thus its mean is \(\mathcal E G-u\mathcal E F\) for a correction \(F\) of degree at most two with the two old values \(F(i)=G(i)/K(i)\) at \(1,a\).

If \(\tau\ne b\), the distinct other old nonzero-defect label has zero mean and is unmasked, so \(G=Q_\tau A\), \(Q_\tau=Q/(X-\tau)\). Also \(F(b)=0\) because \(v_b=G(b)=0\), and this fixes \(F=Q_\tau A(\tau)/K(\tau)\). As in the shared saturated endpoint proof, \(A(\tau)\ne0\) since otherwise both fresh off-endpoint labels \(y,z\) as well as \(\tau\) would be zeros of \(A\), forcing zero mean. Normalize \(A(\tau)=1\), and use the genuine mark with the first \(y\)-calibration:
\[
 \Delta_T\{n_\tau QF^\tau+
     K(\tau)C(y)Q_\tau[F^\tau+(y-X)B_0]\}=0,\qquad
 n_\tau=C(y) K[y,\tau]-\gamma Q_\tau(y).
\]
Here \(\Delta_T(P)=\mathcal M((X-T)(J-I)P)\),
\(B_0=q_2-Tq_1+X(Tq_0-q_1)\), and
\(F^\tau=X(q_2-Tq_1)-(q_3-Tq_2)+\tau B_0\).
This uses the same safe saturated endpoint formula; it does not assume any first-row calibration at \(z\).

If \(\tau=b\), then both old nonzero-defect labels are off the endpoints and unmasked. Thus \(G=Q A\) with \(A\) affine and \(F=\theta Q_2\). At \(y,z\) one has \((x-b)A(x)=\theta u_x\), with \(\theta\ne0\) by nonzero mean. Scalar exactness gives \(F^b(y)=-(z-b)D_z\), \(F^b(z)=-(y-b)D_y\); their ratio agrees with that of \(A\) by \(u_xD_x=\lambda\). They are nonzero at the actual clocks, so \(A\) is proportional to \(F^b\). The mark in this role is therefore just \(\Delta_T(QF^b)=0\), not a formula divided by \(K(b)\). For both constructions the normalized endpoint-supported mean and its primitive differ only at the terminal, exactly paying the mark.

The replay gives first-box counts \(14,18,14\) and the same counts of matched second-clock lifts, for three old parameter boxes. On all 46 matches all three literal endpoint marks separate by more than \(2^{-13}\), for 138 strict cuts. No third-tap reconstruction, zero-tap premise, or mask assumption beyond the stated zero masks is needed. Run `sdirk16-affine-missing-defect-fresh-terminal.py` beside the tracked sealed provider `sdirk16-affine-linked-terminal-one-old-a-exclusion.py`. This exact written result does not improve the unrestricted real interval.

## Old terminal in the affine missing-old-defect chart

**Result.** Keep the real ordinary order-ten width-sixteen fixed-head causal physical six-site chart, with actual feed, protected isolation, weighted adjoint, distinct live clocks of nonzero masses and shares, nonzero grouped defect mean and no pure mean kernel through length three. Use affine old labels \(1,a,b=2a-1\), with \(K(b)=0\), two non-old starts \(y,z\), and an old terminal \(T\). This chart is impossible for every penultimate and every actual second strict coefficient. There is no further mask assumption: the shared old-null rank already allows at most one old mask, and \(b\) cannot be masked since \(K(b)=0\ne u_b\); neither possible mask at \(1,a\) is divided out. The result is not an unrestricted stage bound or a regular affine exclusion.

### Reuse the same two actual early rows

In the preceding fresh-terminal missing-defect theorem the first two comparisons only use the actual terminal mean being zero at \(y,z\). They do not require its abscissa to be non-old. In particular the old-null line is \(\mathbb R\,u\mathcal E Q_2\), \(Q_2=(X-1)(X-a)\), and the genuine commutator yields the same row \(E=E_0/(z-y)\), of bidegree at most \((3,3)\), total at most five. Let \(R_T\) be the literal actual normalized old-terminal model. The corrected combination of the paid \(R_T(b)S(\mathcal E Q)\) and the actual terminal mean with coefficient \(-JQ(b)\) has model \(P=R_T(b)JQ-JQ(b)R_T\), so the same \(H_{R_T}\) comparison applies, of bidegree at most \((2,2)\), total at most three. The early derivation does not divide by \(R_T(b),\delta,V_z,K(b)\) or by a mask. In particular \(T=b\) means that the actual normalized terminal unit is at \(b\); it does not mean its model value there vanishes.

Write \(w\) for the third non-old clock. The same moment pair \(D=q_2-(y+z)q_1+yzq_0,\ N=q_3-(y+z)q_2+yzq_1\) now gives \(w=N/D\), not \(T\). The scalar identities for \(\Omega(y),\Omega(z)\) and their nonvanishing are unchanged; \(D=D_w\ne0\) isolates the \(w\) site. Do not substitute this scalar graph for the literal old terminal in \(H_{R_T}\).

For each of the three real old-parameter boxes and each literal \(T\), project \(H_{R_T}\) and \(E\) to \(y\) by the padded resultant of degree pair \((2,3)\) in \(z\). Its initial \(y\)-cap is 12. Their leading total forms are multiples of \((z-y)yz\) and \((z-y)y^2z^2\), respectively, so both reversed polynomials are in \((t^2,v-t)\) at the reciprocal centre \(t=1/y,v=1/z\). The same independent local-content check as in the preceding proof pays two degrees at old-fixed \(y\) infinity. Thus the resultant has degree at most ten, with leading coefficient separating in each case. **No finite factor is removed**, in particular there is no division by \(\Omega\) and no finite base-point restoration. Lift the whole real cover and recover \(w\) with the separated \(D_w\) on every match.

### One actual endpoint determinant for all three penultimate choices

The two normalized actual endpoint means are independent and supported on the last two distinct sites. Choose a nonzero linear combination whose model \(G\) satisfies \(G(b)=0\); this is one homogeneous condition on two freely selectable endpoint coefficients. The same combination has nonzero mean. In the old-null relation the \(b\) read sets the pure mean-kernel coefficient to zero: \(K(b)/u_b=0\), \(G(b)=0\) and the old \(k_b\ne0\). This holds even if \(b\) is an endpoint. Thus the combined actual mean has form
\[
 \mathcal E G-u\mathcal E F,\qquad
 G=(X-b)\sum_{j=0}^3 g_j X^j,\qquad
 F=\sum_{j=0}^3 g_j F_j+\theta Q_2 ,
\]
where \(F_j\) is affine and interpolates \((i-b)i^j/K(i)\) at \(i=1,a\). Only \(K(1),K(a)\ne0\) and the two distinct old interpolation labels are needed. A nonzero mean guarantees the tuple \((g_0,g_1,g_2,g_3,\theta)\) is nonzero. The pure coefficient argument is valid at every allowed mask and does not depend on the mask-free normalization of \(Q_\tau\) used in the other theorem.

At each of the four off-endpoint sites \(x_i\) there is a genuine zero mean. Since \(u_iD_i=u_yD_y=-D_yf(y)/C(y)\), the zero equation is
\[
 C(y)D_i G(x_i)+D_y f(y)F(x_i)=0 .
\]
Here \(D_i=\mathcal M(\prod_{j\ne i}(X-x_j))\) for all six actual sites. These are cleared equalities; the replay never computes or divides by any \(u_i\). Use unknown \(\widehat\theta=D_yf(y)\theta\) in the fifth column, preserving a nonzero tuple since \(D_y f(y)\ne0\) in the actual chart, and the column is simply \(Q_2(x_i)\). This does not divide by \(\theta\). One more paid row is \(\Delta_T(G)=\mathcal M((X-T)(J-I)G)=0\), because the primitive of an endpoint-supported mean can differ from it only at the terminal site. The resulting five equations on the five nonzero-combination coefficients require the \(5\times5\) determinant to vanish. Its last column is zero in the moment row. No tap, penultimate scale, mask factor or terminal model coefficient is fitted or inverted.

For each literal old terminal the penultimate is one of the two other old sites or \(w\). These are all three choices; the endpoint determinant does not depend on which of the other two occurs third. For the three old boxes, in literal terminal order \(1,a,b\), the first-clock and matched second counts are \((10,10,8)\), \((8,8,8)\), \((10,10,10)\), respectively. There are 82 first boxes, 164 second boxes in the full lifts and 82 matches, with all 246 endpoint determinants separating by more than \(2^{-35}\). No approximate clock-collision filter is used.

Replay with `python3 -B sdirk16-affine-missing-defect-fresh-terminal.py --old-terminal`; the historical default still checks the fresh-terminal theorem, and `--both` shares one sealed provider. With the independently verified both-new-start ingress, non-old \(T\) leaves only an old penultimate (there are only three non-old labels). Therefore this result, the fresh-terminal missing-defect theorem and the earlier positive-mask exclusion for non-old terminals close the \(K(b)=0\) branch **only** in this guarded affine nonzero-mean, no-short-kernel fixed-head chart. No unrestricted stage bound changes.

The [original fresh-terminal checker](https://github.com/dzhang314/RKResearch/blob/5a089276b7ab4c774d7db3a0f314fcfec64838e3/ai-generated/upper-bounds/real-algebraic/sdirk16-affine-missing-defect-fresh-terminal.py)
is pinned for the historical replay. Its default computation and
report are unchanged in the shared checker.

## Regular affine linked fresh terminals: two nonzero calibrations

**Result.** Keep the real ordinary order-ten width-sixteen fixed-head causal physical six-site chart, the actual feed, protected isolation, weighted adjoint, distinct live sites of nonzero masses and shares, nonzero grouped defect mean and no pure mean kernel through length three. Use regular affine old labels \(1,a,b=2a-1\), \(K(1)K(a)K(b)\gamma\ne0\), outside the complementary intersection \(3a-5=0\). Let \(y,z,T\) be non-old, the actual penultimate \(\tau\) any old label, the mask inventory empty, and the second strict coefficient nonzero. Then the endpoint calibration coefficient \(J_\tau\) defined below is nonzero. This is not an exclusion of the general regular chart.

### Three small necessary minors when a coefficient vanishes

Let \(Q=(X-1)(X-a)(X-b)\), \(Q_\tau=Q/(X-\tau)\), \(s=y+z,\ p=yz,\ P_2=X^2-sX+p\), \(q_j=\mathcal M(X^jQ)\), and
\[
 b_0=q_2-Tq_1,\qquad \ell=Tq_0-q_1,\qquad c=q_3-Tq_2,\qquad B=b_0+\ell X .
\]
Scalar precision gives \(c=sb_0+\ell p\) and \(\Omega(y)=D_T B(y),\ \Omega(z)=D_T B(z)\); these actual factors are nonzero. Use \(f=(J-I)K\) and the true scalar \(r=f(y)/(C(y)B(y))\), giving \(u_y=-r B(y),\ u_z=-rB(z)\). Here \(C(y)\ne0\) follows from the first-row equation \(C(y)V_y=\gamma Q(y)\).

Take a nonzero combination of the two actual endpoint means with zero corrected line. The two unmasked off-endpoint old labels force its model \(Q_\tau H\) with \(H\in\mathcal P_2\). The two zero means at \(y,z\) imply \(K(\tau)H(x)=u_x\) after normalization \(H(\tau)=1\). This normalization is valid because otherwise both \(y,z\) and \(\tau\) would be distinct zeros of \(H\), contradicting the nonzero mean. Thus
\[
 K(\tau)H=-rB+\beta P_2,\qquad
 P_2(\tau)\beta=K(\tau)+r B(\tau).
\]
The endpoint-supported mean and its primitive differ only at the terminal; the usual paid mark \(\Delta_T(F)=\mathcal M((X-T)(J-I)F)\) therefore gives
\[
 K(\tau)\Delta_T(Q_\tau P_2)+r J_\tau=0,\qquad
 J_\tau=B(\tau)\Delta_T(Q_\tau P_2)-P_2(\tau)\Delta_T(Q_\tau B).
\]
Suppose \(J_\tau=0\). Since \(K(\tau)\ne0\) and \(P_2(\tau)\ne0\), both \(\Delta_T(Q_\tau P_2)\) and \(\Delta_T(Q_\tau B)\) vanish. Put \(A_j=\Delta_T(X^jQ_\tau)\) for \(j=0,1,2\), \(G=A_2-sA_1+pA_0\) and \(M=\ell A_1+b_0 A_0\). Thus \(G=M=0\), and the scalar relation gives two more necessary equations
\[
 V=\ell A_2+c A_0=\ell G+sM=0,\qquad
 W=b_0 A_2-c A_1=b_0 G-pM=0 .
\]
These are the three pair minors, not three asserted independent relations: \(b_0 V-cM=\ell W\). No division by \(\ell\) or \(b_0\) occurs in this deduction.

All three minors are quadratic in \(T\), of old degree at most four for \(\tau=1\) and at most three for \(\tau=a,b\). Indeed \(A_j\) is affine in \(T\), with old degree at most two or one respectively, while the coefficients of \(b_0,\ell,c\) have old degree at most two in every role. The padded quadratic resultant of \(M,W\) has old caps \(16,12,12\). Its leading coefficients separate with precisely those degrees. Cover all real old boxes, keep the other two padded resultants as possible necessary checks, and cover one leading-separated minor in \(T\) wherever those checks cannot separate. Then test all three original minors at every lift. This yields \(8,6,6\) old boxes and \(6,5,5\) joint old/terminal matches. Importantly all sixteen matched interval boxes for the necessary relations have separated \(\ell\ne0\); the overlapping \(\ell=0\) possibility is excluded by this full cover, not by assuming it away. No finite factor is removed.

### A quartic at each lifted old/terminal frame

Now \(p=(c-sb_0)/\ell\) is affine in \(s\). Use the actual first-two linked equations, with normalized pair \(((z-y)V_z,\delta)\), \(\delta=S_{zy}V_y\ne0\). In the common notation \(B_R=CU_R/\gamma-F_R\), and \(R=R_T\) is the literal actual terminal model. Write \(P(X)=X+B_{J(XK)}(X)\) and \(B_R(X)\) for the two quadratic model polynomials, and write \(U_X=U_{J(XK)}/\gamma,\ U_R^*=U_R/\gamma\) for their affine primitive polynomials. The two actual rows are
\[
 (L_X,H_X)=(P[y,z],\ y+U_X(z)+(z-y-2)P(y)),\quad
 (L_R,H_R)=(B_R[y,z],\ U_R^*(z)+(z-y-2)B_R(y)).
\]
They necessarily have zero determinant because their common physical vector is nonzero. No model row or second response is inverted.

For a quadratic \(B_\bullet(X)=B_{\bullet0}+B_{\bullet1}X+B_{\bullet2}X^2\), define
\[
 L_\bullet=B_{\bullet1}+sB_{\bullet2},\qquad
 \widehat B_\bullet=B_{\bullet0}-p B_{\bullet2}.
\]
The two choices of \(B_\bullet\) here are \(P\) and \(B_R\). The common wedge
\(F=L_X\widehat B_R-L_R\widehat P\) is affine in \(s\): the \(s p\) coefficient cancels. In \(L_X H_R-L_R H_X\), reduce \(y^2=sy-p\) and \(z=s-y\). The result is \(d_0(s)+d_1(s)y\), with
\[
\begin{split}
 d_0&=L_X(U_{R0}^*+sU_{R1}^*)-L_R(U_{X0}+sU_{X1})+(s-2)F,\\
 d_1&=-U_{R1}^* L_X-(1-U_{X1})L_R-2F .
\end{split}
\]
The contributions \(2p L_X L_R\) in the constant coefficient cancel, as do the common \(-(s+2)L_X L_R\) contributions in the slope. Thus \(d_0,d_1\) have degrees at most two and one. Their pair norm \(d_0^2+s d_0d_1+p d_1^2\) is a necessary quartic, including any case where the actual coefficient \(d_1(s)\) vanishes. No first-root solve using \(d_1(s)\) is required.

On each fixed old/terminal box, cover this quartic with a separated leading coefficient, then cover the pair quadratic in \(y\) and set \(z=s-y\), preserving the two chronology choices. Form the direct cleared scalar responses
\[
 V_c=C(y)B(y)K(z)+f(y)B(z),\qquad
 W_c=\frac{C(y)B(y)f(z)-f(y)C(z)B(z)}{z-y}.
\]
At true clocks these are \(C(y)B(y)V_z\) and \(C(y)B(y)\delta/(z-y)\). The divided difference is evaluated as its polynomial expression in \(s,p\), without interval division by \(z-y\). Thus \(L_X V_c+H_X W_c=L_R V_c+H_R W_c=0\) are necessary. The entire cover has \(18,18,20\) sum boxes and \(36,36,40\) first/second choices by literal penultimate \((1,a,b)\); at each choice at least one of the two calibrated rows separates. No old/terminal proximity test, tap fitting, independent-slope premise or division by \(V_z\) is used.

The default exact replay has 112 cuts with strict margin \(>2^{-10}\). Run `sdirk16-affine-linked-fresh-endpoint-coefficient.py` beside the tracked `sdirk16-affine-linked-terminal-one-old-a-exclusion.py` sealed provider. This proves \(J_\tau\ne0\) only in the stated linked regular chart and does not resolve the unrestricted real stage count.

### Balanced cardinal branch of regular affine linked fresh terminals

**Result.** In the preceding exact real regular affine linked scope, with both starts and the terminal non-old, zero masks and the actual penultimate old, \(\ell=Tq_0-q_1\ne0\). All three old penultimates are covered. Neither the remaining \(\ell\ne0\) regular chart nor the unrestricted stage bound is decided.

#### Eliminate the endpoint parameter before projecting a first clock

On the putative \(\ell=0\) branch, the sealed padded resultant of \(q_0,q_1\), viewed as quadratics in \(a\), separates by \(>2^{-11}\). Hence \(T=q_1/q_0\). Put
\[
 \Lambda=q_0q_2-q_1^2,\quad \Sigma=q_0q_3-q_1q_2,\quad
 s=y+z=\Sigma/\Lambda .
\]
Here \(\Lambda=q_0 b_0\ne0\): the scalar relation with \(\ell=0\) has \(b_0=B(y)=B(z)\ne0\). The actual means have \(u_y=u_z=u\), and \(P_2=(X-y)(X-z)\), with \(p=yz\) still free.

Use the previously paid normalized actual endpoint combination \(Q_\tau H\), \(\deg H\le2\), \(H(\tau)=1\), \(K_\tau H(y)=K_\tau H(z)=u\). The reviewed nonzero coefficient \(J_\tau\) now reads \(b_0 E_\tau\), where
\[
 A_\tau=\Delta_T(Q_\tau),\quad E_\tau=\Delta_T(Q(X+\tau-s)),\quad
 G_\tau=\Delta_T(Q_\tau P_2)=E_\tau+P_2(\tau)A_\tau .
\]
The last equality is polynomial division of \(Q_\tau P_2\) by \(X-\tau\), and this \(E_\tau\ne0\) follows from \(J_\tau\ne0\). The actual endpoint equation therefore determines \(u=K_\tau G_\tau/E_\tau\). In particular the common endpoint correction is meaningful regardless of any \(V_z\) or model slope.

The genuine first calibration \(C(y)u=-f(y)\) now gives
\[
 K_\tau C(y)P_2(\tau) A_\tau+(K_\tau C(y)+f(y))E_\tau=0 .
\]
Both summands have the literal \(y-\tau\) factor: \(P_2(\tau)=-(y-\tau)(\tau-z)\), and
\(K_\tau C(y)+f(y)=-(y-\tau)n_\tau\) for \(n_\tau=C(y)K[y,\tau]-\gamma Q_\tau(y)\), by \(f+CK=\gamma Q\). Cancel this true nonzero factor to obtain
\[
 \mathcal E_\tau(y)=K_\tau C(y)(\tau-z)A_\tau+n_\tau E_\tau=0 .
\]
This is quadratic in \(y\) at fixed \(s\); it is the reduced endpoint-calibration equation, not an extra calibration at the second row. The other projection uses the same actual two-row determinant \(L_XH_R-L_RH_X=0\) from the preceding proof, cubic in \(y\) after \(z=s-y\).

#### Small exact scale factors and physical retention

Use \(D_o=a^3-7a^2+10a-2,\ S_2=a^2-4a+2,\ e=4a^3-24a^2+39a-17,\ H_0=(a-3)(a-2)^2(a-1)^3\), and \(K_n=2D_o K,\ C_n=3S_2D_o C,\ f_n=(J-I)K_n\). Write \(\beta_\tau=D_o,D_o S_2,S_2\) for \(\tau=1,a,b\), respectively. All are units in the physical chart. Set \(K_\tau^n=K_n(\tau)/\beta_\tau\) and
\[
 n_\tau^n=\frac{C_n(y)K_n[y,\tau]-2H_0 Q_\tau(y)}{\beta_\tau}.
\]
This quotient is exact: multiplying by \(y-\tau\) gives \(-K_\tau^n C_n-(3S_2D_o/\beta_\tau)f_n\). Use the polynomial operator \(\Delta^n(P)=\mathcal M((q_0 X-q_1)(J-I)P)\) in place of \(q_0\Delta_T(P)\), and put \(F_0=\Lambda\Delta^n(XQ)+(\tau\Lambda-\Sigma)\Delta^n(Q)\). The cleared endpoint row is
\[
 E=K_\tau^n C_n(y)[(\tau+y)\Lambda-\Sigma]\Delta^n(Q_\tau)+n_\tau^n F_0 .
\]
It retains the actual equation since the cleared \(q_0,\Lambda,S_2,D_o,\beta_\tau\) factors are nonzero physically. Its old degrees are bounded by \(13,11,14\). For \(\tau=1\) the direct bounds use \(\deg_a n_\tau^n\le5\) and \(\deg_a F_0\le8\). For a side label, after multiplying by \(y-\tau\), the bracket multiplying \(K_\tau^n C_n\) is
\[
 \Lambda[y^2\Delta^n(Q_\tau)-\Delta^n(X^2Q_\tau)]
 -\Sigma[y\Delta^n(Q_\tau)-\Delta^n(XQ_\tau)] .
\]
This follows from \(Q=(X-\tau)Q_\tau\); it has old degree at most seven because \(Q_\tau\) is affine in \(a\) on a side. The other term is
\(-(3S_2D_o/\beta_\tau) f_n F_0\). Both terms have degree at most twelve for \(\tau=a\) and fifteen for \(\tau=b\), using \(\deg_a F_0\le9\). Division by the linear \(y-\tau\) reduces the old cap by one.

For the other row use \(R^h=q_0^2 R_0+q_0q_1R_1+q_1^2R_2\), literal \(R_T\) rescaled by \(q_0^2\). Normalize its model data by \((\widetilde B_R,\widetilde U_R)=(2H_0 e/D_o)(B_R,U_R/\gamma)\) and the \(X\)-row data by \(4e\). Scale each row by \(\Lambda\) before substituting \(z=(\Sigma-\Lambda y)/\Lambda\). The resulting determinant has an exact factor \(e\). At a root of \(e\), the other old denominators are units, \(K(b)/e\) is a unit, and \(eF_R\) is the single \(b\)-Lagrange term proportional to \(R(b)\). Therefore \(eU_R\) and \(eB_R\) have the same rank-one dependence on \(R(b)\); in the \(X\) row the additional \(X\) and first-mean terms carry \(e\). Both rows are proportional after reduction modulo \(e\), so their determinant vanishes. The checker constructs the polynomial quotient for each of the five quartic model directions, with old cap six before composing the two homogeneous \(\Lambda,\Sigma\) factors and the terminal \(q_0,q_1\) basis factors. Consequently the normalized determinant \(G\) has old degree at most eighteen, cubic in \(y\).

The padded resultant \(\Phi=\operatorname{Res}_{2,3;y}(E,G)\) has old caps \(75,69,78\). Its only finite deflation is \(H_0\), using a single common ghost clock of the needed local orders. At \(a=1,2,3\) the \(C\)-slope is a unit and the scalar \(\Lambda\) is separately checked nonzero. Write \(\omega=-C_n(0)/C_n'\). At \(y=\omega\), the endpoint row is in \((H_0)\) locally, since \(C_n(\omega)=0\) and \(n_\tau^n=-2H_0 Q_\tau/\beta_\tau\) there. For the other row the old interpolation \(F_R\) is regular at all three parameters: at the coincident \(a=1\) sites it is given by removable divided differences of the analytic \(R/K\) near \(X=1\), where \(K(1)\ne0\); at \(2,3\) the old sites are distinct with nonzero defects. The monic quotient \(U_R\) is then regular as well. Thus \(\widetilde B_R=C\widetilde U_R-(2H_0e/D_o)F_R\) gives \(\widetilde B_R(\omega)=0\bmod H_0\) and the exact difference \(\widetilde B_R[\omega,z]=C'\widetilde U_R(z)-(2H_0e/D_o)F_R[\omega,z]\), even at a repeated argument. Thus \(\widetilde L_R=C'\widetilde U_R(z)\bmod H_0\), \(\widetilde H_R=\widetilde U_R(z)\bmod H_0\). The exact affine model calculation used here is the identity
\[
 (L_X-C' H_X)\big|_{y=\omega}\in(H_0)
\]
in each of the three local rings, checked with a free \(z\) and unit denominators. Hence \(G(\omega)=0\bmod H_0\). Translation by \(y=\omega\) puts the two local constants in powers \(3,2,1\) at \(a=1,2,3\), so the padded resultant has those same divisors. These old factors are forbidden physically by distinctness and \(\gamma\ne0\). All other roots of the resulting degrees \(69,63,72\) are retained.

#### Exact lift and genuine early cut

Cover each retained old polynomial, then the better separated polynomial of the lifted \(E,G\) pair in \(y\), evaluating the other one on every box. The old, first and matched counts by \(\tau=1,a,b\) are respectively \(41,98,41;\ 37,87,37;\ 38,88,38\). Compute \(s=\Sigma/\Lambda,\ z=s-y,\ T=q_1/q_0\) with separated denominators on all retained boxes. From the actual endpoint value \(u=K_\tau G_\tau/E_\tau\), the homogeneous second responses are \(E_\tau K(z)-K_\tau G_\tau,\ E_\tau f(z)+C(z)K_\tau G_\tau\). Apply each of the same two actual linked rows to their appropriately scaled pair, without any fitted tap or division by \(E_\tau\) in the interval arithmetic.

The balanced exact companion uses the original endpoint-coefficient verifier as default. Run `sdirk16-affine-linked-fresh-endpoint-coefficient.py --balanced` for this slice, or `--both` for both with one sealed provider. All 116 matched chronological boxes are cut by at least one of the two actual calibrated rows, with margin greater than \(2^{-12}\). The generic \(\ell\ne0\) slice remains open.

## Finite ordered abscissae for regular linked affine fresh terminals

**Result.** In the real ordinary order-ten width-sixteen fixed-head causal physical six-site chart, keep the actual feed, protected isolation, weighted adjoint, distinct nonzero masses and shares, nonzero grouped defect mean and no length-three pure mean kernel. Let the old labels be regular affine \(1,a,b=2a-1\), \(K(1)K(a)K(b)\gamma\ne0,\ 3a-5\ne0\), with zero masks, non-old first two clocks and terminal \(y,z,T\), old penultimate \(\tau\), and nonzero second strict coefficient. Then only finitely many ordered abscissa frames are possible: finitely many old parameters, at most sixteen first clocks for each old parameter and literal penultimate, at most two terminal choices for each of those first clocks, and a uniquely recovered second clock. It applies to the unbalanced branch left after the prior \(\ell=0\) result, but does not assert finiteness of taps or tableaux, an example, or an exclusion.

### Use the actual scalar graph in \(y,T\)

Write \(q_i=\mathcal M(X^iQ)\), \(Q=(X-1)(X-a)(X-b)\), \(b_0=q_2-Tq_1,\ \ell=Tq_0-q_1,\ c=q_3-Tq_2,\ B(X)=b_0+\ell X\), and put \(B_y=B(y)\), \(Z=c-yb_0\), \(A=Z-yB_y\). The scalar precision equation yields \(z=Z/B_y\) with \(B_y=D_z\ne0\), by isolation of the actual \(z\) site. Neither the quartic model nor the endpoint is allowed to change the literal \(T\). The three-site cardinal relation gives \(B(z)=\Omega(T)/B_y\) and \(u_z=-f(y)\Omega(T)/(C(y)B_y^2)\), using the true first-row calibration \(u_y=-f(y)/C(y)\). Here \(f=(J-I)K\), \(\Omega(T)=b_0^2+\ell c\) and \(C(y)\ne0\).

Use the true response pair \(V_z=K(z)-u_z,\ \delta=f(z)+C(z)u_z=S_{zy}V_y\). Define
\[
 N=C(y)B_y^2 K(Z/B_y)+f(y)\Omega(T),\qquad
 W=\frac{C(y)B_y^3 f(Z/B_y)-f(y)\Omega(T)(C_0B_y+C_1Z)}{A}.
\]
Both expressions are polynomial after homogenization and exact cancellation. Indeed \(\Omega(T)-B_y^2=\ell A\), and the second numerator is exactly
\[
 A\{C(y)B_y^2 f[y,Z/B_y]-f(y)(\ell C(y)B_y+C_1\Omega(T))\}.
\]
Thus \(N,W\) have bidegrees at most \((3,2),(2,2)\) in \((y,T)\); the second \(y\) bound also follows by dividing a degree-at-most-four numerator by the quadratic \(A\), in the polynomial coefficient field. At the actual clocks \(N=C(y)B_y^2 V_z,\ W=C(y)B_y^2\delta/(z-y)\). No numerical division by \(A\), \(B_y\) or a model-row pivot is needed to evaluate the projected polynomials.

Let \(P=X+B_{J(XK)}\), \(B_R\) the normalized terminal correction for literal \(R=R_T\), and \(U_X,U_R^*\) the old quotients divided by \(\gamma\). Multiply the actual early rows \(r_X,r_R\) by \(B_y\); call them \((L_X^h,H_X^h)\) and \((L_R^h,H_R^h)\). For a quadratic \(F\) equal to \(P\) or \(B_R\), and the corresponding affine quotient \(U\), they have
\[
 L^h=B_y F_1+(yB_y+Z)F_2,\qquad
 H^h=B_y(\iota y+U_0)+Z U_1+[Z-(y+2)B_y]F(y),
\]
where \(\iota=1\) for \(X\) and zero for \(R\). The actual first-two equations imply both
\[
 X_c=L_X^h N+H_X^h W=0,\qquad
 G_c=L_X^h H_R^h-L_R^h H_X^h=0 .
\]
The latter is necessary because the physical response pair is nonzero. The calibrated \(X_c\) has bidegree at most \((6,3)\). For \(G_c\) the possibly higher-degree wedge collapses:
\[
 L_X^h B_R(y)-L_R^h P(y)
 =L_X^h B_{R0}-L_R^h P_0-yZ(P_1B_{R2}-B_{R1}P_2).
\]
The cancellation uses \(y^2B_y-y(yB_y+Z)=-yZ\). Hence \(G_c\) has bidegree at most \((4,4)\), including the quadratic \(T\)-dependence of the literal normalized \(R_T\).

### Two padded projections and an exact nonidentity witness

Use the genuine saturated endpoint row with \(Q_\tau=Q/(X-\tau)\),
\[
 n_\tau=C(y)K[y,\tau]-\gamma Q_\tau(y),\quad
 F^\tau=Xb_0-c+\tau B,\quad
 E_\tau=\Delta_T\{n_\tau QF^\tau+K(\tau)C(y)Q_\tau[F^\tau+(y-X) B]\}.
\]
To recover this row from the preceding actual endpoint law, put \(P_2=(X-y)(X-z)\), \(G=\Delta_T(Q_\tau P_2)\) and \(M=\Delta_T(Q_\tau B)\), where \(\Delta_T(F)=\mathcal M((X-T)(J-I)F)\). The paid law is \(K(\tau)G+rJ_\tau=0\) with \(r=f(y)/(C(y)B_y)\) and \(J_\tau=B(\tau)G-P_2(\tau)M\). The scalar relation \(c=b_0(y+z)+\ell yz\) gives
\[
 (X-\tau)F^\tau=B(\tau)P_2-P_2(\tau)B,\qquad
 F^\tau+(y-X)B=-\ell P_2+(\tau-z)B .
\]
Thus the two marks in \(E_\tau\) are \(J_\tau\) and \((J_\tau-B_yG)/(y-\tau)\). Multiplying the paid law by \(C(y)B_y\) and using \(f(y)+K(\tau)C(y)=-(y-\tau)n_\tau\) gives \(-(y-\tau)E_\tau=0\). The actual first clock is not \(\tau\), so this is a true cancellation. The equation has bidegree at most \((2,2)\) and uses no second first-row calibration.

The two necessary \(T\)-projections are \(P(y)=\operatorname{Res}_{2,3;T}(E_\tau,X_c)\) and \(S(y)=\operatorname{Res}_{2,4;T}(E_\tau,G_c)\). Their \(y\)-degree caps are 18 and 16 respectively. At a physical frame both vanish at its actual first \(y\); hence the padded \(\Xi_\tau(a)=\operatorname{Res}_{18,16;y}(P,S)\) vanishes. This implication holds even if a specialized leading coefficient is zero or a specialized polynomial in either resultant is identically zero, since finite common evaluation still gives a Sylvester null vector. No factors of any resultant are divided.

All these expressions have coefficients rational in \(a\), with the exact sealed moments and terminal model basis fixed, and only the already guarded old interpolation/scale denominators. The replay uses the **same actual sealed head**, not a rational surrogate, at the legitimate nonidentity probe \(a=0\) (a probe is not an assertion of a physical frame). For each literal \(\tau=1,a,b\), it evaluates the two inner resultants at enough exact rational first-clock samples, and interpolates their certified degree caps 18 and 16. Their leading coefficients separate. The outer padded \((18,16)\) determinant strictly separates in all three cases. Thus each rational \(\Xi_\tau(a)\) is not identically zero. Its nonzero numerator has finitely many real roots; the union of the three literal roles still has finitely many possible old parameters.

### The y-projection cannot become vertical

Let \(\mathscr S_\tau(a,y)\) be the padded \((2,4)\) terminal resultant of the endpoint and model-determinant rows \(E_\tau,G_c\). We check that this polynomial in \(y\) is nonzero on **each** regular old fibre, not just at an old-parameter sample. The only candidates for an identically-zero polynomial must make its \(y^{16}\) coefficient zero. By padded determinant homogeneity this coefficient is the terminal resultant of the \(y^2\) coefficient of \(E_\tau\) and the \(y^4\) coefficient of \(G_c\), retaining all degree-drop fibres. The following polynomial normalizations of those rows differ from the raw ones only by physically nonzero old scalars.

Use the same affine normalized data as in the balanced chapter: \(K_n=2D_o K,\ C_n=3S_2D_o C,\ f_n=(J-I)K_n,\ e=E_b,\ H_0=(a-3)(a-2)^2(a-1)^3\), and \(\beta_\tau=D_o,D_o S_2,S_2\) for \(\tau=1,a,b\). The normalized \(E_2=[y^2]E_\tau^n\) is
\[
 n_2\left[(b_0+\tau\ell)\Delta_T(XQ)+(\tau b_0-c)\Delta_T(Q)\right]
 + k_\tau^n[C_n]_1\left[\ell\Delta_T(Q)+(b_0+\tau\ell)\Delta_T(Q_\tau)\right],
\]
where \(k_\tau^n=K_n(\tau)/\beta_\tau\) and \(n_2=-3S_2 D_o[f_n]_3/\beta_\tau\). This follows by taking the first coefficient of \(C_n\) and the second coefficient of the normalized \(n_\tau\) in the saturated endpoint equation. The exact free-moment check gives degree at most two in \(T\) and old caps \(9,7,10\).

Write \(P^n=4e p_X\) and \((\widetilde B_R,\widetilde U_R)=(2H_0e/D_o)(B_R,U_R/\gamma)\), the same normalization independently checked in the balanced proof. Write \(P_j^n,\widetilde B_j\) for their \(X^j\) coefficients. In the two direct rows already multiplied by \(B_y\), now with the indicated row scalings, the \(y^4\) coefficient of the determinant is
\[
 -\ell e\,D_4,\quad
 D_4=\frac{
   \ell(P_2^n\widetilde B_0-\widetilde B_2 P_0^n+4e\widetilde B_2)
   +b_0(P_1^n\widetilde B_2-\widetilde B_1P_2^n)}{e}.
\]
Indeed the leading \(y\) term of \(B_y\) is \(\ell y\), that of \(Z\) is \(-b_0y\), and \([y^2](yB_y+Z)=\ell\). The preceding wedge cancellation leaves the displayed \(y^4\) term of its \(\nu^h\) multiple, plus the \(4e\,yB_y\) term in the actual \(X\) row. The free quartic model basis verifies exact division by \(e\) before specialization: this is the same old-\(b\) rank-one pole as the balanced determinant. It gives \(D_4\) of degree at most three in \(T\) and at most eight in \(a\), with the two \(q\)-dependent factors linear in \(T\).

Thus if \(\mathscr S_\tau(a,\cdot)\) is identically zero, one of
\[
 \operatorname{Res}_{2,1;T}(E_2,\ell),\qquad
 \operatorname{Res}_{2,3;T}(E_2,D_4)
\]
is zero, by padded multiplicativity. No terminal \(\ell\) zero or leading-degree drop is discarded. The exact degrees by old penultimate are \(13,11,14\) and \(43,37,46\), respectively, and the replay covers **all** real roots without finite deflation. The real-box counts are \(7,3,6\) and \(15,9,20\). At each of these sixty boxes, a direct evaluation of the same polynomial \(\mathscr S_\tau(a,y_0)\) at one of \(y_0=0,1,-1,2\) separates by \(>2^{-22}\). Such \(y_0\) are merely rational probes of a polynomial identity: no physical assumption about these trial clocks is made. All scale denominators in these evaluations separate. This contradiction proves \(\mathscr S_\tau(a,\cdot)\) nonzero in every regular old fibre. It has degree at most sixteen, so there are at most sixteen possible first clocks for each physical \(a,\tau\).

### At most two terminals on a fixed first-clock fibre

Let \(Q_\tau=Q/(X-\tau)\), \(A_j=\Delta_T(X^jQ_\tau)\) (\(j=0,1,2\)), \(b_0=q_2-Tq_1,\ \ell=Tq_0-q_1,\ c=q_3-Tq_2\). The published endpoint-coefficient proof already uses the three quadratic minors
\[
 M=\ell A_1+b_0 A_0,\qquad V=\ell A_2+c A_0,\qquad W=b_0 A_2-c A_1.
\]
Write \(B=b_0+\ell X,\ F^\tau=Xb_0-c+\tau B\), and \(n=C(y)K[y,\tau]-\gamma Q_\tau(y)\). The same saturated endpoint polynomial, without any specialization in \(T\), is exactly
\[
 E_\tau=n W+(\tau n-K(\tau)C(y))V+
   [(\tau+y)K(\tau)C(y)-\tau^2 n]M .
\]
Indeed the three corresponding marks are
\(\Delta_T(QF^\tau)=W+\tau V-\tau^2 M\),
\(\Delta_T(Q_\tau(F^\tau-XB))=-V+\tau M\), and
\(\Delta_T(Q_\tau B)=M\); expand \(Q=(X-\tau)Q_\tau\). This is an identity of the actual paid endpoint equation, not a new endpoint condition.

If \(E_\tau(a,y,\cdot)\equiv0\), its displayed coefficient vector in the order \(M,V,W\) is a nonzero right kernel vector because \(K(\tau)C(y)\ne0\). Hence the determinant of the matrix with the \(T\)-coefficient vectors of \(M,V,W\) as columns vanishes. Its old degree is at most \(12,9,9\) by role, using the established caps \(4,3,3\) on each minor. The replay has separated leading coefficients in all roles and a full \(6,5,5\) real old-root cover.

At every such box, one cross product of two \(T\)-coefficient rows separates from zero, so at any actual determinant-zero parameter the relation kernel has dimension one and is generated by that cross vector \((m,v,w)\). Form \(d=\tau w-v\) and \(Y=m+\tau v\). Any physical relation would have \(d\ne0\), \(Y=dy\), and \(d n(y)=K(\tau)C(y)w\), directly by comparison with the displayed coefficients. The cut is evaluated homogeneously:
\[
 (C_0d+C_1Y)[(K_1+\tau K_2)d+K_2Y]
 -\gamma\prod_{i\ne\tau,\ i\text{ old}}(Y-i d)
 -K(\tau)w(C_0d+C_1Y)=0 .
\]
In particular no computed kernel pivot \(d\) is inverted. All sixteen old boxes fail this actual calibration by more than \(2^{-21}\); there is no removal of a finite factor or an identification of near old labels. Thus at each physical \((a,y)\) the true terminal equation is a nonzero polynomial of degree at most two, including degree drops.

### Scope of the finite conclusion and replay

For each of the three literal old penultimate roles, the first proof confines the old parameter to a finite real set. The second proof applies even on a special old-parameter fibre of that first resultant, and the last proof applies even on a special first-clock fibre. Therefore there are at most \(16\cdot2=32\) ordered triples \((y,T,z)\) per admissible \(a,\tau\), since the scalar graph gives the unique real second \(z\). If recording the full live clock chronology, there are at most two orders of the other two old labels between \(z\) and \(\tau\), hence at most 64 such orders per \(a,\tau\). The statements concern abscissae only; taps, weights beyond their necessary normalization, existence, and global stage-count changes are not claimed. In particular we do not tabulate the roots of the outer old eliminant.

Run `sdirk16-affine-linked-fresh-finite-clocks.py` beside the tracked sealed provider `sdirk16-affine-linked-terminal-one-old-a-exclusion.py`. One replay verifies the genuine \(a=0\) probe, the sixteen terminal-coefficient kernel cuts, and the sixty first-clock cover vetoes with one shared head. This is a mathematical and exact-arithmetic certificate, not a Lean theorem.

## A full-rank first-three prefix is necessary in the regular linked affine fresh-terminal chart

**Result.** Keep exactly the real order-ten width-sixteen fixed-head causal six-site chart of the finite-abscissa theorem: actual feed and protection, weighted adjoint, distinct nonzero live masses and shares, nonzero grouped defect mean, no length-three pure mean kernel, regular affine old labels \(1,a,b=2a-1\) with \(K(1)K(a)K(b)\gamma\ne0\) outside \(3a-5=0\), zero masks, non-old first two and terminal clocks, and a nonzero linked second tap. The first three chronological rows of the actual grouped input bank \((\mathbf V,X\mathbf V,EQ)\) have rank three, where \(\mathbf V=\mathcal E(K)\) and \(Q=(X-1)(X-a)(X-b)\). This holds for all six literal assignments of the old third and penultimate clocks. It is a rank obstruction only, not a reconstruction, a count of taps or tableaux, or an existence decision.

### Three necessary rows depending only on the old parameter and the terminal

Write the six clocks in their actual order \(y,z,i,d,\tau,T\). The middle two clocks \(i,d\) and penultimate \(\tau\) are the three old labels, and \(T\) is genuinely non-old. Write \(Q_i=Q/(X-i)\), \(P_2=(X-y)(X-z)\), and \(\mu=J-I\). On every old site \(j\), a model \(\mathcal E(F)\) has mean \((1-u_j/K(j))F(j)\), with nonzero multiplier by zero masks. The three right inputs are actual old-null columns paid through length three.

If the prefix has rank less than three, a nonzero linear combination vanishes at \(y,z,i\). The old entry \(i\), with \(\mathbf V_i\ne0\) and \(EQ(i)=0\), makes its first two coefficients proportional to \((-i,1)\). The coefficient of \(X\mathbf V\) cannot be zero, because \(Q(y)\ne0\). Normalize to
\[
 v=(X-i)\mathbf V-\eta EQ,\qquad
 \eta=\frac{\gamma(y-i)}{C(y)},\qquad F=K-\eta Q_i .
\]
The first-row formula \(C(y)\mathbf V_y=\gamma Q(y)\) gives the expression for \(\eta\). The actual model of \(v\) is \((X-i)F\): its old interpolation is \(X-i\), since \(K(j)\ne0\) and \(Q(j)=0\). At \(x=y,z\), this same zero read states \(F(x)=u_x\), as \(x-i\ne0\).

Use the scalar notation \(B(X)=b_0+\ell X\), \(b_0=q_2-Tq_1,\ \ell=Tq_0-q_1,\ q_s=\mathcal M(X^sQ)\). The true first two means are \(u_x=-rB(x)\) with the same \(r\). Thus \(F+rB\) is a scalar multiple of \(P_2\). The functional
\[
 \Psi_T(F)=\mathcal M(Q(X-T)F)
\]
kills \(P_2\) by the actual scalar precision, and kills \(B\) by \(b_0(-\ell)+\ell b_0=0\). Hence \(\Psi_T(F)=0\).

Because \(v\) vanishes at the first three coordinates, the strictly lower grouped operator \(S-I\) sends it to a vector supported only at \(\tau,T\). Its actual model is \(\mu((X-i)F)\). The first three weighted moment rows on this length-at-most-four primitive therefore give
\[
 \Xi_{T,\tau,i}(F)
   =\mathcal M((X-\tau)(X-T)\mu((X-i)F))=0 .
\]

There is a second consequence of the same support, using its zero entries at \(i,d\). The normalized terminal unit has literal model \(R_T\) by the full moment model and the last column of the genuine unit-diagonal primitive. The difference of this unit and \(\mathcal E(R_T)\) spans the one-dimensional mean decoder kernel. It is nonzero: if the unit were \(\mathcal E(A)\) for a polynomial \(A\) of degree at most four, its three zero old entries would imply \(A=Q\) times an affine polynomial, and its zero entries at \(y,z\) would imply \(A=0\). At each off-terminal old site \(j\), removing the common nonzero multiplier \(1-u_j/K(j)\) therefore shows that \(\mu((X-i)F)(j)\) equals one common scalar times \(R_T(j)\) when the actual primitive defect entry there is zero. In particular
\[
 \Lambda_{T,i,d}(F)
  =\frac{R_T(d)\mu((X-i)F)(i)-R_T(i)\mu((X-i)F)(d)}{i-d}=0 .
\]
Only the true difference of distinct old clocks is canceled; the polynomial evaluation uses divided differences before specialization and never divides by a terminal model value. The two middle orders are not identified by symmetry. These three rows are affine, affine and quadratic in \(T\), respectively, and none involves \(y\) or \(z\).

### Exact finite projection with all six roles

Use the established \(D_o=a^3-7a^2+10a-2,\ S_2=a^2-4a+2,\ H_0=(a-3)(a-2)^2(a-1)^3\), and \(K_n=2D_o K,\ C_n=3S_2D_o C\). Replace the basis \(K_n,Q_i\) by \(L_i,Q_i\) using the exact polynomial identity
\[
 K_n=\rho_i L_i+([X^2]K_n+\rho_i\pi_i)Q_i .
\]
By literal \(i=1,a,b\), the triples \((\rho_i,\pi_i,L_i)\) are
\[
\begin{array}{c|c|c|l}
i &\rho_i&\pi_i& L_i\\ \hline
1&S_2&a-3&2a+2+(4a-12)X+(3-a)X^2\\
a&1&a^3&-16a^3+47a^2-50a+16+
 (18a^3-54a^2+60a-18)X-a^3X^2\\
b&D_o&1&-2+4X-X^2 .
\end{array}
\]
The \(\rho_i\) are nonzero in the chart and \(K_n,Q_i\) are independent since their evaluations at the other old labels are nonzero and zero respectively. Therefore the three rows evaluated on \(L_i,Q_i\) must have rank at most one. Let \(E,G,H\) be the three minors using \((\Psi,\Xi),(\Psi,\Lambda),(\Xi,\Lambda)\). Their \(T\) pads are \(2,3,3\).

The exact free-moment and quartic-model computation gives old degree caps of \(E,G\) by role
\[
\begin{array}{c|rrrrrr}
(i,\tau)&(1,a)&(1,b)&(a,1)&(a,b)&(b,1)&(b,a)\\ \hline
E&6&6&7&8&4&5\\
G&8&8&13&10&10&7 .
\end{array}
\]
This uses only moments through degree six and the independent five coefficients of each quartic model; specializing to the three actual \(R_T\) coefficients cannot increase the bounds. In particular the padded resultant \(\operatorname{Res}_{2,3;T}(E,G)\) has old caps \(34,34,47,44,32,29\). All six leading coefficients separate over the actual sealed head. No factor of any resultant is removed. If a finite actual terminal exists, all padded resultants of pairs of rows vanish even at specialized degree drops. Over the exact full real cover of the first resultant, use the other two padded pair resultants when they separate; otherwise cover a \(T\)-polynomial with a separated leading coefficient, and retain every box where all three original minors can vanish. A separated leading coefficient is verified on every required lift. No old collision or near-forbidden interval is used to omit a box.

### Homogeneous first-clock lift and final cut

At a retained box write \((s,t)\) for any of the three functional rows on \(L_i,Q_i\), choosing one with separated \(t\). Such a row is verified at every retained box. The true normalized linear relation \(K_n-(2D_o\eta)Q_i\) gives
\[
 e_h=([X^2]K_n+\rho_i\pi_i)t+\rho_i s=(2D_o\eta)t,\qquad
 d_y=2H_0t-[X]C_n\,e_h,\qquad
 Y=2H_0 i t+[1]C_n\,e_h .
\]
Since \(2D_o\eta=2H_0(y-i)/C_n(y)\), this yields \(Y=y d_y\) without division.

Apply the already-paid endpoint polynomial from the finite-abscissa proof, homogenized in this first clock. With \(F^\tau=Xb_0-c+\tau B\), \(Q_\tau=Q/(X-\tau)\), define
\[
\begin{split}
 C_h&=[1]C_n\,d_y+[X]C_n\,Y,\\
 n_h&=C_h\{([X]K_n+\tau[X^2]K_n)d_y+[X^2]K_n\,Y\}
                 -2H_0 Q_\tau^h(Y,d_y),\\
 E_h&=\Delta_T\big(n_h QF^\tau
       +K_n(\tau)C_h Q_\tau[d_y F^\tau+(Y-d_y X)B]\big).
\end{split}
\]
Here \(Q_\tau^h\) is the degree-two homogeneous form of \(Q_\tau\). At a physical lift \(E_h=6S_2D_o^2d_y^2 E_\tau(y,T)=0\); no fitted tap or division by \(d_y\), a model coefficient, or a response is used. The exact old, skipped-old, terminal-lift, and joint-box counts are
\[
 (14,5,27,9),\ (14,5,27,9),\ (19,6,37,13),\
 (18,6,36,12),\ (16,5,31,11),\ (11,5,16,6).
\]
All sixty joint boxes fail this genuine endpoint equality by more than \(2^{-16}\). This excludes a singular first-three prefix and proves the asserted rank condition. The full-rank case remains a separate feasibility problem.

Run the same three-level finite-abscissa checker with `--singular-prefix` for this test. The default still runs the three original finite-abscissa checks, and the new option uses the same single sealed-head provider. There are no stored root boxes and no Lean or unrestricted lower-bound claim.

## No old zero of C in the regular linked affine fresh-terminal chart

**Result.** In the same real width-sixteen fixed-head regular affine linked fresh-terminal chart as the finite-abscissa theorem, \(C(1)C(a)C(b)\ne0\). This is a specialized feasibility exclusion, not a full-rank assumption or an unrestricted stage-count change. In particular no second response is divided and the first-three rank result is not needed.

### Exactly how an old zero changes the endpoint row

Use the existing directed endpoint polynomial
\[
 E_\tau=\Delta_T\{n_\tau QF^\tau+K(\tau)C(y)Q_\tau[F^\tau+(y-X)B]\},\qquad
 n_\tau=C(y)K[y,\tau]-\gamma Q_\tau(y).
\]
Let \(i\) be the actual old clock at which \(C(i)=0\). Then \(C(y)=C_1(y-i)\), regardless of whether \(C_1\) is used as a pivot. If \(\tau\ne i\), then \(Q_\tau(y)=(y-i)(y-d)\), with \(d\) the third literal old label. Both summands have the exact factor \(y-i\); in the quotient the two factors \(n_\tau,C(y)\) are replaced by \(C_1 K[y,\tau]-\gamma(y-d),C_1\), respectively. The actual \(y\) is non-old, so \(y-i\ne0\). This is a genuinely independent factor from the already canceled \(y-\tau\). If \(\tau=i\) there is no such independent factor: the checker keeps the potentially quadratic \(E_\tau\), with no second cancellation at the same clock. Call the used polynomial \(\widehat E_\tau\), of bidegree \((d_y,2)\) with \(d_y=1\) or \(2\) in the two cases.

In the usual scale \(C_n=3S_2 D_o C\), the exact old evaluations are \((a-3)S_2 G_1,\ (2-a)G_a,\ -D_o G_b\), with
\[
 G_1=4a^2-7a+1,\quad
 G_a=a^5-14a^4+60a^3-90a^2+45a-6,\quad
 G_b=2a^3-14a^2+23a-9 .
\]
The other factors are excluded by the regular guards. The full exact real old covers of these three polynomials have \(2,5,3\) boxes, respectively. No interval resembling an exceptional old label is silently excluded.

### Two shared projections sufficed

At each old box use the actual \(X_c,G_c\) of the finite-abscissa proof and the same literal penultimate \(\tau\):
\[
 P(T)=\operatorname{Res}_{d_y,4;y}(\widehat E_\tau,G_c),\qquad
 S(T)=\operatorname{Res}_{d_y,6;y}(\widehat E_\tau,X_c).
\]
These are necessary even with degree drops at the actual finite \(T,y\). Their \(T\)-degree caps are \(16,18\) if \(\tau=i\) and \(12,15\) otherwise, by the two existing bidegree bounds and padded homogeneity. The replay certifies separation of both leading coefficients in all thirty old-box/penultimate roles. It uses interval interpolation with the exact existing \(y\)-coefficient caps; in the unequal case the monic quotient has coefficients \(E_1+iE_2,E_2\) for the exact \(E_\tau=E_0+yE_1+y^2E_2\). There is no division by the linear coefficient.

Cover all real \(T\) roots of \(P\). The counts by \(i=1,a,b\) are respectively \(14+14,\ 40+56,\ 12+28\), split by \(\tau=i\) first and \(\tau\ne i\) second. The second padded projection separates by more than \(2^{-86}\) on every one of the 164 terminal boxes. Thus no \(y\)-lift is needed; no root or factor of either terminal projection is removed.

#### Consequence for the alternative order of projection

At a physical \((a,T,\tau)\), the established endpoint coefficient \(J_\tau=\Delta_T(QF^\tau)\) is nonzero and independent of \(y\). In the direct endpoint identity, \(-(y-\tau)E_\tau=K(\tau) C(y)B_y\,\Delta_T(Q_\tau P_2)+f(y)J_\tau\). The product \(B_y\,\Delta_T(Q_\tau P_2)\) is polynomial in \(y\) of degree at most two after the true scalar graph \(z=Z/B_y\). If \(E_\tau(a,\cdot,T)\) were identically zero and \(C\) nonconstant, then \(C\) would divide \(f\) and hence \(\gamma Q\), contrary to the just-proved old zero exclusion. If \(C\) is constant, the cubic term \(f_3=K_2/3\) is nonzero: \([X^2]K_n=-(a-2)^2(a-3)\) by the regular affine formulas, and the right-hand correction through \(B_y\) has degree at most two. Thus the directed endpoint row is also nonzero on every physical \((a,T,\tau)\) fibre, with at most two first clocks on each. This guards the alternative projection order only; it does not settle the remaining regular nonzero-\(C\) feasibility problem.

Run `sdirk16-affine-linked-fresh-finite-clocks.py --c-zero-fibres` beside the same sealed head provider. This test needs neither the earlier singular-prefix exclusion nor a separate numerical head. It is exact interval arithmetic with no stored root boxes, not a Lean theorem.

## The zero X-model row is impossible at a regular linked affine fresh terminal

**Result.** Keep the real order-ten width-sixteen fixed-head causal physical six-site chart and the literal regular affine linked fresh-terminal scope of the finite-abscissa theorem: zero masks; non-old \(y,z,T\); old labels \(1,a,b=2a-1\) with \(K(1)K(a)K(b)\gamma\ne0\) and \(h=3a-5\ne0\); a literal old penultimate \(\tau\); and nonzero second strict tap. Then \(y+z\ne2(a+1)\), so in particular the coefficient \(L_X\) of the paid early X-model row cannot vanish. This is one reflected feasibility exclusion, not a decision for the remaining full-rank chart or a stage-count change.

### One cubic pays the exact reflected director

Write \(e=4a^3-24a^2+39a-17\), \(p_0=4a^3-18a^2+26a-12\). From the actual affine old model of \(J(XK)\),
\[
 4e\,p_X(X)=h(X^2-2(a+1)X)+p_0,\qquad
 4e\,U_X(X)=p_0-3(e+h)X ,
\]
where \(U_X=U_{J(XK)}/\gamma\). Thus \(L_X=p_X[y,z]=h(y+z-2(a+1))/(4e)\). If \(y+z=2(a+1)\), the genuine early X-row \(L_X(z-y)V_z+H_X\delta=0\) forces \(H_X=0\), since the actual linked response \(\delta\ne0\). Put \(y=a+1+Y,\ z=a+1-Y\). The explicit \(H_X=y+U_X(z)+(z-y-2)p_X(y)\) gives exactly \(2eH_X=\mathcal H(Y)\), where
\[
 \mathcal H(Y)=\{(a-2)(13a^2-39a+30)-hY^2\}(Y+1)
                +2(a-2)(a^3-9a^2+21a-15).
\]
This equation needs no division by an affine first-clock slope; it includes all of the double-zero coefficient fibres. Its cubic leading coefficient \(-h\) is nonzero physically.

Let \(s=2(a+1),\ p=(a+1)^2-Y^2\) and \(q_j=\mathcal M(X^jQ)\). The actual six-clock precision gives
\[
 N=q_3-sq_2+pq_1,\qquad D_T=q_2-sq_1+pq_0,\qquad T=N/D_T .
\]
Here \(D_T=\mathcal M(Q(X-y)(X-z))\ne0\) is the actual terminal cardinal numerator. Define \(b_h=D_Tq_2-Nq_1,\ \ell_h=Nq_0-D_Tq_1,\ c_h=D_Tq_3-Nq_2\), \(B_h=b_h+\ell_h X\), \(F_h=Xb_h-c_h+\tau B_h\), and \(\Delta_h(A)=\mathcal M((D_T X-N)(J-I)A)\). These are homogeneous evaluations of the true scalar graph, without requiring an interval division for the endpoint polynomial.

Use the existing normalized \(D_o,S_2,H_0,K_n=2D_o K,C_n=3S_2D_o C\), and \(\beta_\tau=D_o,D_oS_2,S_2\) for \(\tau=1,a,b\). With \(Q_\tau=Q/(X-\tau)\), set
\[
 k_n=K_n(\tau)/\beta_\tau,\qquad
 n_n=\{C_n(y)K_n[y,\tau]-2H_0 Q_\tau(y)\}/\beta_\tau .
\]
These are exact polynomial quotients. The actual endpoint equation in the reflected director is
\[
 E=\Delta_h\{n_n QF_h+k_n C_n(y)Q_\tau[F_h+(y-X)B_h]\}=0 .
\]
It equals the previous paid \(E_\tau\) times \(6S_2D_o^2D_T^2/\beta_\tau\); all scales are nonzero in the chart.

### Exact small projection and the sole old deflation

Give \(a,Y\) weight one and the model variable \(X\) weight zero. The weights of \(Q,D_T,N\) are at most \(2,4,4\). The weights of \(b_h,c_h\) are at most six, and \(\ell_h\) has weight at most five, as its \(p\)-term cancels:
\(\ell_h=q_0q_3-q_1q_2-s(q_0q_2-q_1^2)\).
The weight of \(C_n(y)\) is six; those of \(n_n,k_n\) are \(7/5/8\) and \(0/0/3\) by role. The direct caps on \(E\) are \(19,18,21\). At either side penultimate, the highest part of \(F_h\) is \(\tau b_h\), that of \(F_h+(y-X)B_h\) is \((y+\tau)b_h\), and \(Q=-\tau Q_\tau\) in the highest weight. Write a superscript \({\rm top}\) for the highest homogeneous part. Then \((\tau^{\rm top})^2 n_n^{\rm top} = k_n^{\rm top} C_n(y)^{\rm top}(y^{\rm top}+\tau^{\rm top})\), because those parts read the same leading \(K_{n,2}\). Thus the two highest side terms cancel before applying \(\Delta_h\). The exact weight caps are \(19,17,20\). The checker verifies this top identity before using sealed moments.

The \(Y\)-degree caps of \(\mathcal H,E\) are \(3,6\), and \(\mathcal H\) has weight at most four. The padded resultant in \(Y\) therefore has old caps \(6\cdot4+3(19,17,20)-18=(63,57,66)\): after substituting \(Y=aY'\), the padded resultant acquires \(a^{3\cdot6}\). All three exact leading coefficients separate in the actual sealed head.

There is one uniform forbidden-old deflation, by \(H_0=(a-1)^3(a-2)^2(a-3)\). At each of these three local parameters, \(C_{n,1}\), \(D_o\), and \(S_2\) are units. Set the moving ghost \(Y_c=-C_n(a+1)/C_{n,1}\). Exact substitution proves \(C_{n,1}^3\mathcal H(Y_c)\) divisible by \(H_0\). At this same ghost \(C_n(y)=0\), so \(n_n=-2H_0 Q_\tau(y)/\beta_\tau\), and the homogeneous endpoint also lies in \((H_0)\) in each local ring. Evaluating the padded Sylvester rows at the finite ghost gives a common null vector with a unit coordinate over that local ring modulo the appropriate power. This proves all the claimed factors without a leading-coefficient hypothesis there. Their roots are physically forbidden by regularity. The remaining degrees are \(57,51,60\). The replay verifies nonzero remainders at the three exact forbidden old values and covers all remaining real roots; there is no near-abscissa filter or further deflation.

### Both genuine chronological third reads cut every retained lift

Cover the cubic in \(Y\) over each old box, keep every lift on which the actual homogeneous endpoint can vanish, and recover the genuine \(T\) only with separated \(D_T\). For the following true paid test let \(B=b_0+\ell X\) be the unscaled scalar graph. Write \(V_z^h=C(y)B(y)K(z)+f(y)B(z)\) and \(\delta^h=C(y)B(y)f(z)-f(y)C(z)B(z)\), with \(f=(J-I)K\). These are the actual two responses multiplied by \(C(y)B(y)\). Set
\[
 F=\delta^h(X-y)K-(z-y)V_z^h f,\qquad A=(J-I)F .
\]
The model \(F\) is an actual old-null input through length three; its mean vanishes at \(y,z\) by construction. In fact \(\mathcal E(f)\) has first two reads \(0,\delta\) from the genuine calibration. Its strict primitive defect has model \(A\) and vanishes at the first three positions, whatever the actual third old label \(i\ne\tau\).

The common decoder kernel is the line of \(\mathcal E(R_T)-e_T/q_T\), with literal fresh terminal model \(R_T\). For any degree-at-most-four model \(P\), \(\mathcal E(P)_y=-V_y B_P(y)\), with \(V_y\ne0\). At an unmasked old \(i\), \(\mathcal E(P)_i=(1-u_i/K(i))P(i)\) with nonzero multiplier. Applying these two true zero reads to the primitive defect proves the no-pivot third comparison
\[
 B_{R_T}(y)A(i)-B_A(y)R_T(i)=0 .
\]
No \(R_T(i)\), model coefficient, second response, or tap is divided. The same lift is checked against both literal possibilities for the third; no old order is inferred by symmetry.

The shared exact replay covers the old, center, and joint-box counts \((29,87,29),(19,57,19),(30,90,30)\) respectively. On the \(29+19+30\) matched boxes all \(156\) possible literal third comparisons separate by more than \(2^{-19}\). No tableau is constructed. Run the same finite-abscissa checker with `--zero-X-row`; the other options and default keep the same exact provider and computations.

## A linked regular affine fresh-terminal frame cannot have zero second response

**Scoped result.** Keep the same real ordinary order-ten, width-sixteen, fixed-head physical six-site chart as the finite-abscissa theorem in `SDIRK16-OLD-TERMINAL-NEEDS-TWO-NEW-STARTS.md`: actual feed and protection, weighted adjoint, distinct live sites with nonzero shares and masses, nonzero grouped defect mean, no pure mean kernel through length three, regular affine old labels \(1,a,b=2a-1\) outside \(3a-5=0\), no masks, non-old first two and terminal clocks \(y,z,T\), and a nonzero linked second strict tap. The penultimate \(\tau\) is any old label; both possible literal old thirds \(i\ne\tau\) are covered. Then the actual second response \(V_z\) is nonzero. The claim does not touch the remaining nonzero-response feasibility problem or the unrestricted \(15\)–\(17\) interval. The branch \(V_z=0\) is not the zero-tap branch: its actual primitive response is \(\delta=\gamma Q(z)\ne0\).

### 1. One rational second-clock graph and two paid polynomial equations

Use \(D_o=a^3-7a^2+10a-2,\ S_2=a^2-4a+2,\ e=4a^3-24a^2+39a-17,\ h=3a-5,\ H_0=(a-3)(a-2)^2(a-1)^3\) and \(p_0=4a^3-18a^2+26a-12=e+h b\). Put \(P(y)=h[y^2-2(a+1)y]+p_0\). The known X-model coefficients satisfy \(4e\,p_X(y)=P(y)\), \(4e\,U_X(z)=p_0-3(e+h)z\). Its actual paid second row has the form \(L_X(z-y)V_z+H_X\delta=0\), where \(H_X=y+U_X(z)+(z-y-2)p_X(y)\). Thus
\[
 4eH_X=A(y)z-Z(y),\qquad
 A=P-3(e+h),\quad Z=(y+2)P-4ey-p_0 .
\]
If \(A=0\), the intercept is \((e-3h)y+p_0-6(e+h)\). Its two coefficients are coprime as old polynomials. The exact resultant of \(A\) and this affine intercept is
\[
 -4(a-1)(a^3-3a^2-6a+14)(32a^5-352a^4+1456a^3-2960a^2+3015a-1239).
\]
Only the already forbidden \(a=1\) factor is removed. Each of the other factors has a full three-box real cover. The affine coefficient separates on all six old boxes. On the resulting \(y\), use the genuine directed endpoint polynomial and the second-response numerator
\[
 C(y)K^h(c-yb_0,b_0+\ell y)+f(y)(b_0^2+\ell c),\qquad f=(J-I)K.
\]
Here \(b_0=q_2-Tq_1,\ \ell=Tq_0-q_1,\ c=q_3-Tq_2,\ q_j=\mathcal M(X^j Q)\), and \(K^h\) is quadratic homogenization. Cover a separated leading quadratic for each literal penultimate, and test both polynomials on every terminal box. All eight terminal boxes fail, with a strict margin \(>2^{-15}\). Henceforth \(A\ne0\) and \(z=Z/A\).

Set \(Q=(X-1)(X-a)(X-b)\), \(Q_\tau=Q/(X-\tau)\), and define in the first clock
\[
 d=q_2-yq_1,\quad l=yq_0-q_1,\quad c_0=q_3-yq_2,\quad
 \Omega=d^2+lc_0,\qquad D=dA+lZ,\quad N=c_0A-dZ .
\]
The actual scalar terminal graph is \(T=N/D\), with \(D=A\,\mathcal M(Q(X-y)(X-z))\ne0\). In this scope the cardinal relations also give \(D_T B(y)=\Omega(y)\) and \(D_T B(z)=\Omega(z)\), where \(D_T=D/A\) and \(B(X)=b_0+\ell X\) uses the actual \(T\). The first calibration \(u_y=-f(y)/C(y)\) and \(u_z/u_y=B(z)/B(y)\) are understood in the cross-multiplied sense, so no inverse of \(u_y\) is needed. Since \(V_z=K(z)-u_z=0\), multiplying its actual numerator by \(D_T\), then by \(A^2\) and the nonzero old scales, gives the padded degree-nine polynomial
\[
 V=C_n(y)\Omega(y)K_n^h(Z,A)+c_s f_n(y)\Omega^h(Z,A)=0,
\]
where \(K_n=2D_o K,\ C_n=c_s C,\ c_s=3S_2D_o,\ f_n=(J-I)K_n\). The reproduced identity is \(C_n K_n+c_s f_n=2H_0Q\).

For the actual endpoint row, let \(b_h=Dq_2-Nq_1,\ \ell_h=Nq_0-Dq_1,\ c_h=Dq_3-Nq_2,\ B_h=b_h+\ell_h X,\ F_h^\tau=Xb_h-c_h+\tau B_h\), and \(\Delta_h(F)=\mathcal M((DX-N)(J-I)F)\). Use the already exact divisors
\[
 \beta_\tau=(D_o,D_o S_2,S_2),\quad
 n_n=\{C_n(y)K_n[y,\tau]-2H_0Q_\tau(y)\}/\beta_\tau,\quad
 k_n=K_n(\tau)/\beta_\tau
\]
in the role order \(1,a,b\). The second paid equation is
\[
 E=\Delta_h\{n_n QF_h^\tau+k_n C_n(y)Q_\tau[F_h^\tau+(y-X)B_h]\}=0 .
\]
It is the genuine directed endpoint equation \(E_\tau\) times \(6S_2D_o^2D^2/\beta_\tau\), with pad ten in \(y\). In particular the following identity needs no inverse at a specialized old parameter:
\[
 (y-\tau)E=-k_n C_n(y)\Omega(y)\Delta_h[Q_\tau(X-y)(AX-Z)]
            -(c_s/\beta_\tau) f_n(y)\Delta_h(QF_h^\tau). \tag{1}
\]
For (1), use \(F_h^\tau+(y-\tau)B_h=\Omega(y)(AX-Z)\) and \((y-\tau)n_n=-(c_s/\beta_\tau)f_n(y)-k_n C_n(y)\). The order conditions pay both \(V,E\) without dividing by \(C(z)\), \(R_T(i)\), \(N\), \(Z\), a fitting tap, or a graph norm.

### 2. Two resultant divisions retain genuine common roots

All polynomials below are formed over the exact sealed coefficient field. Padded resultants are binary; a missing leading coefficient represents a root at infinity. Write \(U=\xi A^h\), where \(\xi\) is the binary homogenizer and \(A^h\) has degree two. Thus \(U,Z^h\) both have pad three. Up to the fixed resultant signs, their norm is \(\overline R=hR\), with
\[
 R=\operatorname{Res}_{3,2;y}(Z,A)
 =-4h^2(a-1)(a^3-3a^2-6a+14)(32a^5-352a^4+1456a^3-2960a^2+3015a-1239).
\]
The factor \(h^2\) in this formula is the pad cost when reducing \(Z\) modulo \(A\) to its affine intercept. The pad-four pair \(D^h=d^h U+l^h Z^h,\ N^h=c_0^h U-d^h Z^h\) has norm \(\pm\overline R\,L\), where
\[
 \Lambda=\operatorname{Res}_{1,1;y}(d,l)=q_1^2-q_0q_2,\qquad
 L=\operatorname{Res}_{2,4;y}(\Omega,D)/\Lambda
\]
(up to an immaterial sign convention). To see this, take the norm of \(l^hN^h+d^hD^h=\Omega^h U\) against \(D^h\), expand by padded multiplicativity, and cancel the common factor \(\operatorname{Res}(l^h,U)\) in the universal coefficient ring. The division by \(\Lambda\) is polynomial before specialization: in the universal \(q\)'s, the irreducible \(\Lambda\) makes \(d,l\) share the finite root \(q_1/q_0\) over the fraction field of the quotient, hence also makes \(\Omega,D^h\) share it. Each \(q_i\) has old degree at most two. The leading \(y^2\) coefficient of \(\Omega\) is \(\Lambda\), of certified old degree four. Its two binary roots are bounded at old infinity; \(D\) has fixed-\(y\) old degree at most five. The numerator degree is at most \(4\cdot4+2\cdot5=26\), so \(L\) has degree at most twenty-two, and the exact leading coefficient check gives equality. The computation divides by \(\Lambda\) only at separated rational interpolation samples.

We give the retention argument because deleting roots of either norm by proximity would be unsound. Work at any old prime over an algebraic closure of the coefficient field. Let \(v\) be its valuation and let the primitive binary roots of \(E\) be \(\alpha_r\), with content \(c\). At them put \(d_1=\min(v(U),v(Z^h))\) and \(d_2=\min(v(D^h),v(N^h))\). A generic linear combination of either pair has evaluation valuation equal to the corresponding minimum at every \(\alpha_r\). The polynomial \(E\) is quadratic in each pair, with integral binary multipliers at the displayed pads. The product formula, taken in both orientations against that linear combination, therefore gives
\[
 3c+\sum d_1\ \ge 2v(\overline R),\qquad
 4c+\sum d_2\ \ge 2v(\overline R\,L).
\]
Indeed, for a pad-\(r\) pair, reduction modulo the generic combination leaves the square of the other component times an integral multiplier; the content of the combination spends \(10\) against \(2r\le10\). The degree-nine \(V\) is quadratic in the first pair. This alone gives \(v\operatorname{Res}(E,V)\ge 4v(\overline R)+3c\), with strict inequality relative to \(4v(\overline R)\) at any genuine common root with \(A\ne0\): for \(c=0\) a reducing primitive \(E\) root at the actual \(y\) contributes a positive residual valuation with \(d_1=0\).

At a root of \(L\) use \(A V\) with its natural pad eleven. The identities \(B_h(y)=A\Omega(y)\) and \(b_hA+\ell_h Z=\Omega^h(Z,A)\) give at finite primitive roots
\[
 v(A V)\ \ge 2d_1+d_2 .
\]
For instance \(A V=C_n K_n^h(Z,A)B_h(y)+c_s f_n A(b_hA+\ell_h Z)\). At reducing infinity \(d_1=d_2=0\): \(h\ne0\) on \(L=0\), and the leading pair of \((D^h,N^h)\) is \(h(q_0,q_1)\); the latter cannot vanish simultaneously, by the sealed padded \(q_0,q_1\) resultant. Thus the same bound is valid there at pad eleven by integrality, without treating a pad-twelve reciprocal factor as a real constraint. It follows that
\[
 v\operatorname{Res}(E,A V)\ \ge 4v(\overline R)+2v(\overline R L)+c.
\]
Exactly \(\operatorname{Res}(E,A)=R^2 R_\infty\), by reducing the \(E\) pair modulo \(A\): then \((D,N)=Z(l,-d)\). Here \(R_\infty\) is the padded \((4,2)\) resultant of the endpoint at \((D,N)=(l,-d)\) and \(A\). The replay uses the endpoint before \(\beta_\tau\) normalization for the \(R_\infty\) check. Its weighted degree in \(a,y\) is at most twenty-one (before the resultant), so the old resultant cap is \(2\cdot21+4\cdot3-8=46\). All three padded \(L,R_\infty\) resultants separate on the actual sealed head, including complex old roots; thus the unnormalized \(R_\infty\), and consequently the normalized one, is a unit at \(L\). Since \(h\) is also a unit there, division gives
\[
 v\operatorname{Res}(E,V)\ \ge 4v(\overline R)+2v(L).
\]
It is strict for every genuine \(A D\ne0\) common root, including a simultaneous norm root: if \(c>0\) keep the displayed gain \(c\), and if \(c=0\) that reducing root has \(d_1=d_2=0\) but a positive residual valuation in \(A V\). This proves that the quotient by \(\overline R^4L^2\) is polynomial and still vanishes at every physical old parameter. The two graph-norm zero sets are never reasons to discard an old or first-clock box.

### 3. Degree bound at old infinity and exact forbidden factors

For weights give \(a,y\) weight one and the model indeterminate \(X\) weight zero. The old weights of \(A,Z,D,N\) are at most \(3,4,7,7\), respectively, and \(D,N\) have fixed-\(y\) old degree at most five. The weighted \(V\) cap is twenty-two, from
\[
 V=C_n(y)\{\Omega(y)K_n^h(Z,A)-K_n(y)\Omega^h(Z,A)\}
     +2H_0 Q(y)\Omega^h(Z,A).
\]
The bracket factors by \(Z-yA\) of weight four; the remaining terms are old coefficients of weight at most seven times \(A,Z+yA,yZ\) of weights \(3,4,5\). The second summand has weight at most twenty-one, and the fixed-\(y\) old degree is at most eighteen.

The \(E\) caps in \((a,y)\) weights are \((25,23,26)\) by \(\tau=1,a,b\). Indeed \((\deg n_n,\deg k_n)=(7,0),(5,0),(8,3)\) in this weighting, and the two side roles cancel their top term: the high parts have \(Q=-\tau Q_\tau\) and \(F_h^\tau=\tau B_h\), and the already checked normalization identity is \((\tau^2 n_n)_{\rm top}=(k_n C_n(y)(y+\tau))_{\rm top}\). This works before substituting \(D,N\), with them of weight seven. For the fixed-\(y\) caps, (1) gives right-side degrees at most \(19,18,21\): \(B_h,c_h\) have degree seven, \(\Delta_h(QF_h^\tau)\) at most \(14,15,15\), and \(\Delta_h(Q_\tau(X-y)(AX-Z))\) at most \(10,9,9\). Divide by \(y-\tau\) of old degrees \(0,1,1\) to get \(19,17,20\).

Put \(a=1/t,y=Y/t\) and homogenize with the indicated weights at \(t=0\). At \(Y=0\), the fixed-\(y\) caps give \((t,Y)^4\) for \(V\) and \((t,Y)^6\) for \(E\). At each of the two nonzero roots of \(Y^2-2Y-4\), the highest part of \(Z\) is \(3Y(Y^2-2Y-4)\), and both leading normalized \(D,N\) vanish. The weighted \(E\) is quadratic in those two normalized inputs with integral multipliers, so has order at least two at each such centre. The top-weight \(V\) can only come from the \(yZ\) summand of the displayed bracket factorization, so has order at least one there. The mixed-depth binary resultant bound already used in `SDIRK16-OLD-TERMINAL-OFF-MASK.md` gives old-infinity gain \(4\cdot6+2+2=28\). It applies to the three distinct centres with depth one; the total centre orders fit the pads (\(6+2+2=10,\ 4+1+1=6\le9\)). Subtract also \(9\cdot10=90\) for the substitution in the \(y\) pads. Thus the raw old caps are \(10\cdot22+9(25,23,26)-90-28=(327,309,336)\).

The remaining divisions below concern only **proved forbidden old parameters**, not guessed coincidences in the real cover. The replay checks the six auxiliary \(G_i,S_2,D_o,e\) factors against each other and the prior graph and integer-pole factors. Integer-pole valuations are paid independently, as follows.

* At \(a_0=1,2,3\), the simple moving \(C_n\)-zero \(y_c(a)\) specializes respectively to \(3,2,1\). At the nine centres, the slope of \(C_n\), \(A,D\), the scaled endpoint coefficient \(\Delta_h(QF_h^\tau)\), and \(E_y\) all separate. On \(y_c\), both \(E,V\) have at least the order of \(H_0\); both gain one whenever \(Q_\tau(y_c)\) contains the coinciding old label (\(a_0=2,\tau\ne a\) or \(a_0=3,\tau\ne1\)). The simple primitive \(E\) root \(y_E\) therefore differs from \(y_c(a)\) by that order, paying the same order in \(V(y_E)\).
* At \(a_0=1\) this order is in fact at least four, for all three \(\tau\). To see the fourth power, set \(P_2=(X-y)(X-z)\), \(G=\Delta_T(Q_\tau P_2)\), \(M_0=\Delta_T(Q_\tau B)\), \(\Phi=B G-M_0P_2\), and \(J_\tau=\Delta_T(QF^\tau)\). Then \(\Phi(\tau)=J_\tau\), and \(U_\tau=(J_\tau K-K(\tau)\Phi)/(X-\tau)\) is a polynomial, with the old and scalar graph denominators regular locally. Because \(\Phi(z)=B(z)G\), the published endpoint identity gives
\[
 B(z)(y-\tau)E_\tau+J_\tau[C(y)B(y)K(z)+f(y)B(z)]
  =C(y)B(y)(z-\tau)U_\tau(z).
\]
On the simple local \(E=0\) root, \(C(y)\) has order at least three and \(z-\tau\) has order at least one: \(A(3)\ne0\) and \(Z(3)/A(3)=1\) at \(a=1\), where all three old labels specialize to one. The scale and \(J_\tau\) are units. This proves the extra order without any division by a response. In particular \(a-1\) already divides \(\overline R\); it is **not** a coprimality claim. At the simple primitive \(E\) root reducing to \(y=3\), \(A(3)\) is a unit, so \(d_1=0\). Its independently proved \(v(V)\ge4\) contributes four additional units to \(9c+\sum v(V)\), beyond the \(2\sum d_1\) paying \(\overline R^4\). The same argument pays the independent local orders at the other two integer centres, and \(L\) is a unit at all three. The total \((a-1,a-2,a-3)\) exponents are \((4,3,1),(4,2,2),(4,3,2)\).
* For \(i\ne\tau\) the exact factor \(G_i\) of \(C_n(i)\) is a divisor of the projection. Here \(G_1=4a^2-7a+1,\ G_a=a^5-14a^4+60a^3-90a^2+45a-6,\ G_b=2a^3-14a^2+23a-9\). At every one of its complex old roots \(y=i\) makes \(C_n(y)=Q_\tau(y)=Q(y)=f_n(y)=0\), and hence \(E=V=0\). The previously proved no-old-\(C\)-zero theorem excludes these parameters for every \(\tau\) in this precise chart, with no second response divided there.
* For \(\tau=1\) at \(S_2=0\), and for \(\tau=b\) at \(D_o=0\), the two rows share the whole degree-two \(\Omega\) on the specialized fibre. In (1) the second coefficient \(c_s/\beta_\tau\) then vanishes, and the \(V\) formula has \(c_s=0\). The two quadratics' leading coefficients, discriminants and \(\Omega(\tau)\) separate at every root of the corresponding old pole. All these old roots are real and simple: the \(S_2,D_o\) sign alternations at \(0,1,4\) and \(0,1,2,6\) certify their two and three roots, respectively. A two-dimensional specialized Sylvester corank contributes at least a square of the old factor. This pays \(S_2^2\) in the first role and \(D_o^2\) in the last.
* In the last role \(\tau=b\), at \(e=0\) the normalized \(k_n=-e\) is zero. The exact identity \((y-b)n_n=-(3D_o)f_n(y)-k_n C_n(y)\) therefore identifies \(n_n\) with \(-3D_o f_n/(y-b)\) on this fibre, canceling the monic factor polynomially, not by division at a root. Explicit symbolic reductions give \(f_n(b)=0\), \(h f_n/(y-b)=([X^2]K_n)P/3\), and \(K_n(b/3)=0\), all modulo \(e\). Consequently \(E\) vanishes at both distinct roots of \(P\). At \(P=0\) one has \(A=-3h\ne0,\ Z=-p_0\), so \(z=b/3\); hence both terms of \(V\) vanish. The specialized \(P\) leading and discriminant are units modulo \(e\). This pays \(e^2\) by the same Sylvester corank argument.

These factors are forbidden by regularity (distinct labels, \(D_oS_2eH_0\ne0\), and the prior old-\(C\) theorem). Their valuations add to the graph divisions by the preceding extra contribution at the integer centres, and by exact coprimalities and sealed \(L\) unit tests for the auxiliary factors. The retained \(a\)-polynomial caps are **215, 204, 216**; subtract \(4\deg\overline R+2\deg L=92\), the listed three integer-pole exponents, the appropriate \(G_i\)'s and the extra squares from the raw caps. The replay interpolates only these bounded univariate polynomials, using outward pivoted Sylvester determinants of size nineteen at separated rational samples. It does not expand a symbolic resultant or truncate any unresolved leading coefficient.

### 4. Both genuine chronological third rows finish the certificate

At \(V_z=0\) the paid old-null input \((X-y)\mathbf V\), of length at most three, has zero actual entries at its first two sites. The genuine strictly lower \(S-I\) sends it to a column zero at the literal third site, with polynomial model \(F=(J-I)((X-y)K)\) of degree at most four. Its first entry is also zero. The one-dimensional decoder kernel spanned by the actual terminal unit minus \(\mathcal E(R_T)\) gives a cross-comparison without dividing by a terminal model coefficient: at \(y\) the model mean is \(-V_y B_F(y)\), and at an unmasked old \(i\) it is \((1-u_i/K(i))F(i)\). Both multipliers being nonzero, the two zero entries yield
\[
 B_{R_T}(y)F(i)-p_X(y)R_T(i)=0 .
\]
Here \(B_F=p_X\), since \(B_f=0\), \(B_{XK}=-X\) and \(p_X=X+B_{J(XK)}\). This argument uses the actual order of the three early rows. It does not infer a second first-row calibration, and checks each literal \(i\ne\tau\) independently.

For the replay let \(R^h=D^2R_0+DN R_1+N^2R_2\) in the exact sealed basis (these basis subscripts are unrelated to the graph norm \(R\)). The shared polynomial-normalized helper returns \(B_{R^h}^{\rm raw}=2H_0 F_s B_{R^h}\), with \(F_s=(a-1)^2 S_2 e\). Apply the entirely polynomial comparison
\[
 B_{R^h}^{\rm raw}(y)\,[(J-I)((X-y)K_n)](i)
 -D_o H_0(a-1)^2 S_2\,P(y)\, R^h(i) .
\]
This is the genuine equation just multiplied by \(4D_o H_0 F_s D^2\); it never divides an interval by \(A,D,\Omega\) or by a possible old/terminal model zero.

Use the full outward Bernstein real cover of each retained old polynomial and then a lifted \(y\)-polynomial with separated leading coefficient. On every first-clock box keep any joint possibility of \(E=V=0\); separate both actual-third comparisons on every retained box. No circle of near-collision or near-pole exclusions is used. The exact counts are
\[
\begin{array}{c|r|rrrr}
 \tau&\text{old degree}&\text{old boxes}&\text{first boxes}&\text{joint boxes}&\text{actual-third cuts}\\ \hline
 1&215&73&418&73&146\\
 a&204&74&424&74&148\\
 b&216&86&532&86&172
\end{array}
\]
All 466 third cuts separate by more than \(2^{-29}\). The small singular-\(A\) check above completes the whole scoped zero-second-response branch. No statement about the existence, uniqueness of taps, or feasibility of any of the remaining nonzero-response abscissae is made.

### Replay

Run `sdirk16-affine-linked-fresh-finite-clocks.py --zero-second-response` with the existing sibling providers. The `--zero-second-response-guards` option runs the singular \(A\), symbolic division, complex graph-norm and local unit checks. Options `--zero-second-response-1`, `--zero-second-response-a`, and `--zero-second-response-b` reproduce the three exact real covers individually. The original options and default are unchanged. All modes share one sealed head; there are no saved numerical boxes or unrestricted or Lean claim.

## The affine endpoint director cannot vanish at either off-penultimate old label

**Scope and result.** Keep the real ordinary order-ten width-sixteen fixed-head causal six-site chart of the existing regular affine linked fresh-terminal finite-abscissa theorem, with its actual feed, protection and weighted adjoint, distinct nonzero live masses and shares, nonzero grouped defect mean, no pure mean kernel through length three, regular affine old labels \(1,a,b=2a-1\) outside \(3a-5=0\), no masks, non-old starts \(y,z\) and terminal \(T\), old penultimate \(\tau\), and nonzero second strict tap. In the true chronological order \(y,z,i,d,\tau,T\), both \(U_\tau(i)\) and \(U_\tau(d)\) are nonzero for the affine endpoint director defined below. The result does not need the separate zero-second-response exclusion, and makes no feasibility or unrestricted stage-count claim.

### A paid endpoint determines the actual orientation

Write \(Q=(X-1)(X-a)(X-b),Q_\tau=Q/(X-\tau)\), \(f=(J-I)K\), \(q_j=\mathcal M(X^jQ)\), and \(b_0=q_2-Tq_1,\ \ell=Tq_0-q_1,\ c=q_3-Tq_2,\ B=b_0+\ell X\). Put \(s=y+z,p=yz\), so \(c=b_0s+\ell p\). With the previously paid \(\Delta_T(P)=\mathcal M((X-T)(J-I)P)\), let \(A_j=\Delta_T(X^j Q_\tau)\), and use the static minors
\[
 M=\ell A_1+b_0 A_0,\quad V=\ell A_2+c A_0,\quad W=b_0 A_2-c A_1,\qquad
 J_\tau=W+\tau V-\tau^2M .
\]
Here \(J_\tau\ne0\) by the existing endpoint guard, not by a projection sample. If \(P_2=(X-y)(X-z)\), \(G=\Delta_T(Q_\tau P_2)\), then \(\Phi(X)=W+VX-MX^2=B(X)G-MP_2(X)\). In particular \(\Phi(\tau)=J_\tau\). Define the affine polynomial
\[
 U_\tau(X)=\frac{J_\tau K(X)-K(\tau)\Phi(X)}{X-\tau}=u_0+u_1X .
\]
The quotient is polynomial before evaluation. The already paid saturated endpoint is exactly \(E_\tau(X)=C(X)U_\tau(X)-\gamma J_\tau Q_\tau(X)\), since its three-minor expansion is \(nJ_\tau+K(\tau) C[-V+(\tau+X)M]\) with \(n=C K[X,\tau]-\gamma Q_\tau\).

Let \(E_\tau(X)=e_2 X^2+e_1 X+e_0\) and \(H=e_1+e_2s\). The directed endpoint identity gives the following at the **actual** clocks:
\[
 E_\tau(y)=0,\quad (z-\tau)E_\tau(z)=-J_\tau\delta,\quad
 J_\tau V_z=(z-\tau) U_\tau(z).
\]
Indeed \((x-\tau)E_\tau(x)=-K(\tau)C(x)B(x)G-f(x)J_\tau\) for \(x=y,z\). Use the paid \(K(\tau)G=-r J_\tau,\ r=f(y)/(C(y)B(y))\), and the actual \(u_z=-r B(z)\). No second first-row calibration is assumed. Thus \(H=(E_\tau(z)-E_\tau(y))/(z-y)\ne0\), and
\[
 H=-J_\tau\delta/[(z-\tau)(z-y)],\qquad
 L_XU_\tau(z)-H_X H=L_RU_\tau(z)-H_R H=0
\]
are the two genuine linked rows after canceling only physical nonzero factors. This is also a useful orientation graph independent of the exclusion below. Since \(\ell\ne0\) is already known, write \(p=(c-s b_0)/\ell\). With \(C_s=c-sb_0,\ Y_s=e_2 C_s-\ell e_0,\ D_s=\ell(e_1+e_2 s)\), the true \(y=Y_s/D_s\) and \(z=s-y\); the pair equation is the genuine quadratic
\[
 Y_s^2+\ell(e_1+e_2s)[e_1 C_s+s\ell e_0]=0 .
\]
Its fibre cannot be identically zero physically: it is the padded endpoint/pair norm up to a fixed power of \(\ell\). A fixed root of all \(X^2-sX+p\) would force \(b_0^2+\ell c=B(y)B(z)=0\), and the endpoint is not the zero polynomial by the existing no-old-\(C\)-zero result.

The real old chronological input \(F=H(X-y)K+U_\tau(z)f\) is paid through length three and has zero actual entries at the first two sites. At its old third,
\[
 F(i)=K(i)(i-z)[C(y)u_1+\gamma J_\tau(i-y)]
     =-K(i)C(y)(i-z) U_\tau(d)/(y-d).
\]
For the first identity use \(f(i)=-C(i)K(i)\), \(H=C(y)u_1+C' U_\tau(z)-\gamma J_\tau Q_\tau[y,z]\), and \(C(y)U_\tau(y)=\gamma J_\tau Q_\tau(y)\). For the second, expand \(C(y)U_\tau(d)\) using \(Q_\tau=(X-i)(X-d)\). The genuinely full-rank first-three bank and no old masks force \(F(i)\ne0\), hence \(U_\tau(d)\ne0\). The only possible old zero is therefore the literal **third** \(i\). For reference, the projective determinant of the two affine functions of \(z\), \(H\) and \(U_\tau(z)\), is
\[
 u_1(e_1+e_2 y)-e_2 u_0=C(y)U_\tau(i)U_\tau(d)/Q_\tau(y).
\]
It follows by expanding \(E_\tau=C U_\tau-\gamma J_\tau Q_\tau\) and using its actual root \(y\). It becomes nonzero once the six cases below are excluded.

### If the third is a zero, two small primitive tests suffice

Assume \(U_\tau(i)=0\). The affine \(U_\tau\) is then \(u_1(X-i)\), with \(u_1\ne0\) by \(U_\tau(d)\ne0\); in particular \(V_z\ne0\) because \(z\) is non-old. Write \(\vartheta=u_1 C'-\gamma J_\tau\). The bracket in \(E_\tau(X)=(X-i)[u_1 C(X)-\gamma J_\tau(X-d)]\) has its actual root at \(y\). Its slope \(\vartheta\) is nonzero, since an identically zero bracket would give \(C(d)=0\). Thus \(H=\vartheta(z-i),\ U_\tau(z)=u_1(z-i)\); the true early \(X\) equation is \(u_1 L_X-\vartheta H_X=0\). The actual first-two null input is \(\vartheta(X-y)K+u_1 f\). Its strict primitive has zero actual first and third entries. The same actual terminal decoder and old unmasked multiplier as in the existing third-row proofs give \(B_R(y)\mu F(i)-B_{\mu F}(y)R(i)=0\), with \(\mu=J-I\) and literal \(R=R_T\). Here \(B_{\mu((X-y)K)}=p_X\), \(B_{\mu f}=1-p_X\); neither \(R(i)\) nor \(B_R(y)\) is inverted.

Use \(K_n=2D_oK,C_n=c_s C,f_n=2D_o f,c_s=3S_2D_o\), and \(C_nK_n+c_sf_n=2H_0Q\) as in the regular formulas. Put \(U_n=2D_o U_\tau=w_0+w_1 X\), and \(U_i^n=w_0+iw_1\). Define
\[
 d_\star=c-(i+\tau)b_0-i\tau\ell,\qquad
 \Psi=c[K_n]_2+b_0[K_n]_1-\ell[K_n]_0.
\]
The exact static syzygy
\[
 \Psi J_\tau=d_\star w_1+B(\tau) U_i^n
\]
follows by multiplying \(\ell J_\tau=B(\tau)V-(c+\tau^2\ell)M\) by \(K_n(\tau)\) and substituting the expressions for \(U_i^n,w_1\). It uses \(\ell W=b_0V-cM\) and is valid before dividing by a head factor. Thus on \(U_i^n=0\), either both \((d_\star,\Psi)\) are zero, or \(d_\star\ne0\) (since \(J_\tau\ne0\)) and \((w_1,J_\tau)\) may be replaced projectively by \((\Psi,d_\star)\).

Let \(\lambda_o=D_o,1,S_2\) by unordered pair \(\{i,\tau\}=\{1,a\},\{1,b\},\{a,b\}\), respectively, local units on the physical chart. For either chosen pair \((w,j)=(\Psi,d_\star)\) or the restored \((w_1,J_\tau)\), set
\[
 \theta=(C_n' w-2H_0 j)/\lambda_o,\quad
 Y=(-C_n(0)w-2H_0 d\,j)/\lambda_o,\quad
 v=c_s w/\lambda_o .
\]
Also use \(U=U_i^n/\lambda_o\). These are polynomial divisions. Modulo \(D_o\), \(K_n=-2h(X-1)(X-a)\) and \((-2h)C_n=2H_0(X-b)\). Modulo \(S_2\), \(K_n=[K_n]_2(X-a)(X-b)\) and \([K_n]_2 C_n=2H_0(X-1)\). In both cases \(K_n(\tau)=0\) and its divided difference on \(i,\tau\) is zero modulo the factor, and \(U_n=J_\tau(K_n/(X-\tau))\) there. Likewise \(\Psi\) is the common quadratic leading coefficient times \(d_\star\) there. This proves all three divisions in \(\theta,Y,U\); the one in \(v\) follows from \(c_s\). At actual coordinates \(\theta\ne0,\ y=Y/\theta,\ z=Z/B_h\) with \(B_h=b_0\theta+\ell Y\ne0,\ Z=c\theta-b_0Y\). No new denominator is assumed.

Put \(P=(4e)p_X\), \(P^h=\theta^2P(Y/\theta)\), with coefficients \(P_0,P_1,P_2\) (the subscript \(P_2\) here is not the pair hull). The verifier uses the following two polynomial rows:
\[
\begin{split}
 X_r={}&\theta v\,[P_1\theta B_h+P_2(Y B_h+\theta Z)]\\
       &-\theta^2[4e Y B_h+\theta p_0B_h-3\theta(e+h)Z]
        -[\theta Z-(Y+2\theta)B_h]P^h,\\
 I_r={}&\widetilde B_R^h(Y,\theta)\,\mu F_n(i)
           -H_0[(\theta-v)P^h+4e v\theta^2]R(i),\qquad
 F_n=(\theta X-Y)K_n+v f_n .
\end{split}
\]
The first is \(4e\theta^2 B_h(v L_X-\theta H_X)\); \(v,\theta\) have precisely the same physical scale in this equality. The second is the true third comparison multiplied by the homogeneous first-clock and shared old-model scales; \(\widetilde B_R=(2H_0 e/D_o)B_R\), and \(B_{\mu F_n}=2D_o[\theta p_X(y)+v(1-p_X(y))]\). This fixes the sign and needs no division by a model value. The restored tests evaluate the same third row at the further scale \(D_o(a-1)^2S_2\), using the already tracked raw model helper.

### Complete covers with genuine graph-factor retention

The affine-pair norm \(L(a)=\operatorname{Res}_{1,1;T}(d_\star,\Psi)/\lambda_o\), up to a fixed sign, is polynomial by the same two reductions modulo \(D_o,S_2\). Its exact degree by unordered pair is \(5,8,7\). On all these old roots, the restoring linear pair has a separated slope; it gives \(5,6,5\) full terminal-cover boxes. Test the **raw** pair \((w_1,J_\tau)\) at each box for both literal \((\tau,i)\) orders. All 32 cuts separate by more than \(2^{-41}\), using at least one of the two genuine rows. The removed \(D_o,S_2\) factors are forbidden already. This handles the joint \(\Psi=d_\star=0\) branch without treating an overlapping interval as a zero.

For the other branch use \((w,j)=(\Psi,d_\star)\). Both \(X_r,I_r\) have \(T\)-pad five, are homogeneous of degree four and three, respectively, in the projective pair, and have integral old coefficients after the displayed polynomial divisions. The full complex unit tests on the actual sealed head prove \(L\) shares no root with the \(T\)-slope of \(d_\star\), the affine-pair resultant \(\operatorname{Res}_T(d_\star,B(\tau))\), or the normalization \(\lambda_o\); also \(L(1)L(2)L(3)\ne0\). At a root of \(L\) of order \(k\), the moving \(d_\star\)-root \(\beta\) is therefore finite, with \(B(\tau)(\beta)\) a unit. Both pair components lie in \((t^k,T-\beta)\) for a local uniformizer \(t\). The exact syzygy gives \(U(\beta)\in(t^k)\).

For a primitive binary factorization of the padded \(U\), of content \(c_U\), write \(\rho_r=\min(k,v(T_r-\beta))\) at roots reducing to the centre and zero elsewhere, including infinity. The Gauss/product formula gives \(c_U+\sum_r\rho_r\ge k\). A homogeneous row of degree \(m=4\) or \(3\) contributes at least \(m\rho_r\) at these roots. Because its pad is five, the resultant valuation is at least \(m k+(5-m)c_U\). It is **strict** above \(m k\) on any actual common finite root outside the pair base: if the content is positive the displayed surplus is positive, and otherwise its reducing primitive root contributes positive valuation separately from the centre. Thus division by \(L^4,L^3\) respectively is both polynomial and preserves every actual non-base root, including old fibres with a graph root at another terminal.

There is one additional early factor only. At \(a=1,2,3\), the old slopes and scales are units. Modulo \(H_0\) the homogeneous graph has \(Y=\omega\theta\), \(\omega=-C_n(0)/C_n'\), and \(v=(c_s/C_n')\theta\). These identities do not divide by \(\theta\), so they also apply if it vanishes. The already proved affine identity \((L_X-C'H_X)|_{y=\omega}\in(H_0)\), checked with free \(z\), makes \(X_r\) divisible by \(H_0\) coefficientwise (evaluate it homogeneously in \(z\)). Consequently the pad-two \(U\) pays \(H_0^2\) in its resultant with \(X_r\). Those explicit roots are forbidden; the \(L\) unit tests make these divisions disjoint.

For completeness, \(U\) has old cap \(m_U=7+\deg_a i-\deg\lambda_o\), as both \(w_0,w_1\) have old cap seven from
\[
 w_1=[K_n]_2(W+\tau V)+([K_n]_0+\tau[K_n]_1)M,\quad
 w_0=([K_n]_1+\tau[K_n]_2)W-[K_n]_0(V-\tau M).
\]
On the linear projective row \(\theta,Y,v\) have old cap \(n=10-\deg\lambda_o\), because \(\Psi\) has cap five and \(d_\star\) cap \(2+\deg i+\deg\tau\). The free quartic model check gives every \(\widetilde B_R\) coefficient old degree at most six before terminal specialization. Thus the old caps of \(X_r,I_r\) are \(4n+5,3n+9+4\deg i\), respectively, and the raw padded norms have caps \(5m_U+2(4n+5),5m_U+2(3n+9+4\deg i)\). Subtract \(4\deg L+12\) or \(3\deg L\), respectively. These are explicit coefficient bounds, not measured interpolation truncations.

The retained early/third degrees and full early real-cover counts are
\[
\begin{array}{c|rr|r}
(\tau,i)&\text{early degree}&\text{third degree}&\text{early old boxes}\\\hline
(1,a)&59&78&11\\(1,b)&86&102&20\\
(a,1)&54&65&12\\(a,b)&64&83&14\\
(b,1)&81&89&15\\(b,a)&64&83&18
\end{array}
\]
All 90 old boxes are rejected by the independent third norm, by more than \(2^{-53}\). No old or terminal collision interval is silently discarded. Along with the 32 restoring cuts this excludes the literal third zero in all six roles.

Run `sdirk16-affine-linked-fresh-finite-clocks.py --old-U-zero` beside the existing sibling providers. The `--old-U-zero-guards` option checks the structural units and all 32 restored comparisons. To split the full cover, use `--old-U-zero-1-a`, `--old-U-zero-1-b`, `--old-U-zero-a-1`, `--old-U-zero-a-b`, `--old-U-zero-b-1`, and `--old-U-zero-b-a` in the table order. The default and all earlier modes are unchanged. All modes use the same sealed head. This is exact outward arithmetic, not a Lean certificate or an unrestricted stage-count change.

## The old penultimate cannot zero B and C cannot be constant

**Scope.** Keep the existing real ordinary order-ten width-sixteen fixed-head causal physical six-site chart with its actual feed, protected isolation, weighted adjoint, distinct nonzero live masses and shares, nonzero grouped defect mean, no pure mean kernel through length three, regular affine old labels \(1,a,b=2a-1\) outside \(3a-5=0\), zero masks, non-old starts \(y,z\) and terminal \(T\), and nonzero linked second strict tap. In actual order \(y,z,i,d,\tau,T\), both \(i,d\) and the penultimate \(\tau\) are literal old labels. In this chart \(B(\tau)\ne0\). Separately the same direct rows show \(C'\ne0\). These are different slices, with one shared replay. No claim excludes the remaining chart, a zero of the endpoint norm of \(B\) with \(B(\tau)\ne0\), or any unrestricted stage range.

### One denominator-free direct projection bank

Use \(Q=(X-1)(X-a)(X-b)\), \(Q_\tau=Q/(X-\tau)\), and \(q_j=\mathcal M(X^jQ)\). Define \(b_0=q_2-Tq_1,\ \ell=Tq_0-q_1,\ c=q_3-Tq_2,\ \Omega=b_0^2+\ell c\), \(B(X)=b_0+\ell X\), \(B_y=B(y)\), \(Z_y=c-b_0y\). The actual scalar relation is \(z=Z_y/B_y\), with \(B_y\ne0\). As before the static endpoint uses \(M,V,W\) from the true three moment minors, \(\Phi=W+VX-MX^2,\ J_\tau=\Phi(\tau)\ne0\), \(\ell W=b_0V-cM\), and the affine director \(U_\tau=(J_\tau K-K(\tau)\Phi)/(X-\tau)\). Its genuine saturated endpoint is \(E_\tau=C U_\tau-\gamma J_\tau Q_\tau\). If \(H=e_1+e_2(y+z)\) for its coefficients, the actual calibration gives
\[
 J_\tau V_z=(z-\tau)U_\tau(z),\qquad J_\tau\delta=-(z-\tau)(z-y)H .
\]
Thus \(H\ne0\). These facts use the actual paid first calibration and endpoint; \(E_\tau(z)\) is not assumed zero.

Use \(K_n=2D_o K,\ C_n=c_s C,\ f_n=2D_o(J-I)K,\ c_s=3S_2D_o,\ H_0=(a-3)(a-2)^2(a-1)^3\) with \(C_nK_n+c_s f_n=2H_0Q\). Let \(U_n=2D_o U_\tau=w_0+w_1X\), and put
\[
 E^n=(C_n U_n-2H_0J_\tau Q_\tau)/\beta_\tau,\qquad \beta_\tau=(D_o,D_oS_2,S_2).
\]
These are the existing polynomial endpoint divisions, before scalar-clock substitution. Write \(\mathcal L_T(P)=\mathcal M(Q(X-T)P)\). The direct endpoint coefficient \(B_*=\mathcal L_T(E_\tau)=e_2c+b_0e_1-\ell e_0\) is \(B_y H\) at the actual root; more generally \(B_y[e_1+e_2(y+z)]=B_*+\ell E_\tau(y)\). Thus \(B_*\ne0\) physically, with no quadratic leading pivot. A useful universal normalization is
\[
 B_{\mathrm{flat}}=2D_o B_*=
    -J_\tau\mathcal L_T(f_n[X,\tau])
    +f_n(\tau)\mathcal L_T(\Phi[X,\tau]).
\]
Indeed \((X-\tau)(C_n U_n-2H_0J_\tau Q_\tau)=-c_sJ_\tau f_n-K_n(\tau)C_n\Phi\). Using \(K_n(\tau)C_n(\tau)=-c_s f_n(\tau)\), divide polynomially and use \(\mathcal L_T(\Phi)=0\). This proves the denominator-free formula without imposing a spectral pole. Put \(U_h=w_0 B_y+w_1Z_y\). The actual ratio \(U_\tau(z)/H\) is \(U_h/B_{\mathrm{flat}}\).

Normalize the true early \(X\) row by \(4e\), \(e=4a^3-24a^2+39a-17\), and set \(P=4e p_X\), with \(P_2=h=3a-5,\ P_1=-2h(a+1),\ P_0=p_0=4a^3-18a^2+26a-12\); also \(4eU_X=p_0-3(e+h)X\). The \(B_y\)-scaled early polynomials are
\[
 L^h=P_1 B_y+P_2(yB_y+Z_y),\qquad
 H^h=B_y(4ey+p_0)-3(e+h)Z_y+[Z_y-(y+2)B_y]P(y).
\]
The actual early comparison is then \(X_{\mathrm{dir}}=L^h U_h-B_{\mathrm{flat}}H^h=0\).

For the true third let \(R=R_T\) and \(\widetilde B_R=(2H_0e/D_o)B_R\). At the literal \(i\) define
\[
 A_1=\widetilde B_R(y)\,\mu((X-y)K_n)(i)-H_0P(y)R(i),\qquad
 A_2=\widetilde B_R(y)\,\mu f_n(i)-H_0(4e-P(y))R(i),\quad\mu=J-I.
\]
Then \(I_{\mathrm{dir}}=B_{\mathrm{flat}}A_1+U_h A_2=0\). Indeed \(H(X-y)K+U_\tau(z)f\) is the paid length-three actual input with first two reads zero, by the displayed actual response identities. Its strict primitive has zero actual third read, giving the literal fresh-terminal decoder wedge. Use \(B_{\mu((X-y)K)}=p_X\), \(B_{\mu f}=1-p_X\), and \((2D_o)(2H_0e/D_o)/(4e)=H_0\) for the two normalized comparisons above. This derivation does not invert a model value, a third response, or \(V_z\).

The \((y,T)\)-pads of \(E^n,X_{\mathrm{dir}},I_{\mathrm{dir}}\) are \((2,2),(4,4),(3,5)\). Their old caps are \(m=(9,7,10)\), \(14\), and \(18+4\deg_a i\). For these bounds \(w_0,w_1\) have cap seven by the static minor formulas, hence \(U_h\) cap nine. Likewise \(\mathcal L_T(E^n)\) has cap \(m+2\), and \(B_{\mathrm{flat}}=\mathcal L_T(E^n)/(c_s/\beta_\tau)\) is a polynomial by the universal identity above, so has cap nine. Both early-row caps are five. The free quartic model calculation gives cap six for \(\widetilde B_R\), and each \(A_j\) then cap \(9+4\deg_a i\). The padded \(y\)-norms
\[
 \Pi_X=\operatorname{Res}_{2,4;y}(E^n,X_{\mathrm{dir}}),\qquad
 \Pi_I=\operatorname{Res}_{2,3;y}(E^n,I_{\mathrm{dir}})
\]
both have \(T\)-degree at most sixteen. Any actual frame makes both norms zero, even under a specialized degree drop.

### Two exact old divisions; the e-square is polynomial

First \(H_0\) divides each padded \(y\)-norm coefficientwise in \(T\). In the local rings at \(a=1,2,3\) let \(\omega=-C_n(0)/C_n'\), whose slope divisor and the other old scales are units. At \(y=\omega\), \(E^n\in(H_0)\), and \(\widetilde B_R(\omega)\in(H_0)\) by the exact free quartic old-model interpolation (the coincident old interpolation at \(a=1\) is removable). Therefore \(I_{\mathrm{dir}}(\omega)\in(H_0)\). For the early row the identity
\[
 c_s B_{\mathrm{flat}}
 =C_n' U_h+C_n(y)(b_0 w_1-\ell w_0)-2H_0J_\tau\,\mathcal L_T(Q_\tau)
\]
gives \(B_{\mathrm{flat}}=(C_n'/c_s)U_h\) modulo \(H_0\) at \(\omega\). The already exact affine relation \(L_X-C'H_X\in(H_0)\) at that ghost, checked with free \(z\), makes the homogeneous early row zero modulo \(H_0\) there as well. A finite evaluation vector at \(\omega\) gives a common Sylvester null over the corresponding power-quotient of each local ring, with a unit coordinate. This proves the old factor before homogenizing or substituting any terminal clock.

There is a second, disjoint factor only for \(\tau=b\). Modulo the squarefree old \(e\), the other \(D_o,S_2,h,H_0,a-1\) scales are units. The exact reductions are
\[
 K_n=\kappa(X-b)(X-b/3),\quad f_n(b)=0,\quad
 h\, f_n/(X-b)=\kappa P/3,\qquad \kappa=[K_n]_2 .
\]
The existing symbolic guards verify the polynomial remainders, including exact \(K_n(b)=-S_2e\); the displayed factorization also uses the checked \(K_n(b/3)=0\bmod e\) and \(b\) a unit modulo \(e\). Then \(U_n=J_\tau\kappa(X-b/3)\) and
\[
 E^n=-(c_s/\beta_\tau)J_\tau\kappa P/(3h)\pmod e.
\]
Consequently \(B_{\mathrm{flat}}=-J_\tau\kappa\mathcal L_T(P)/(3h)\bmod e\). Modulo \(P(y)\), \(L^h=\mathcal L_T(P)\) and \(H^h=-3h[Z_y-(b/3)B_y]\), since \(p_0\equiv hb\) and \(4e=0\). This proves \(X_{\mathrm{dir}}\in(P(y))\bmod e\) without dividing by \(J_\tau\) or a clock. For the literal-third row, the raw model at \(e=0\) has only the old \(b\)-interpolation summand. Write \(Q_b=Q/(X-b)\); its normalized interpolation numerator is \(-D_o Q_b R(b)\) modulo \(e\). The numerator of the quotient model becomes \(-D_oR(b)K_n/(X-b)\), so the raw correction is
\[
 D_o R(b)[2H_0Q_b-C_n K_n/(X-b)]
   =D_o c_s R(b)f_n/(X-b)\pmod e .
\]
Divide only the unit normalizing scales to get the same factor \(P\) in \(\widetilde B_R\). With \(P=0\) and \(4e=0\), both \(A_j\) vanish modulo \(e\), so \(I_{\mathrm{dir}}\in(P(y))\bmod e\). Both specialized Sylvester pairs therefore have a common degree-two polynomial \(P\), of leading coefficient \(h\) a unit. The corank is at least two over every residue field of \(e\), and the two norm determinants have valuation at least two at each old prime. Thus **both norms are polynomially divisible by \(e^2\)** before any terminal substitution. This is not a statement about proximity of a lifted old interval to a forbidden pole.

### Full old-penultimate zero lane

Assume \(B(\tau)=0\), with no condition on the endpoint norm of \(B\). Set \(t_0=\tau q_1-q_2,\ t_1=\tau q_0-q_1\). Since \(B(\tau)=t_1 T-t_0\), the affine row fixes \(T=t_0/t_1\) on all actual frames: the exact sealed padded resultant in \(a\) of \(t_0,t_1\) separates for each \(\tau\), using old caps \(d_\tau=2,3,3\). Thus neither a double-zero fibre of the linear terminal row nor a common complex root is dropped. Homogenize each T norm to pad sixteen and substitute \((t_0,t_1)\). The resulting old polynomial is divided by the proven \(H_0\), and additionally by \(e^2\) in the last role. All these removed roots are forbidden by the regular chart, regardless of a possible specialized terminal degree drop. No other old, terminal or near-collision factor is removed.

The raw old caps before the stated divisions are \(4m+28+16d_\tau\) for the early norm and \(3m+2(18+4\deg_a i)+16d_\tau\) for the literal-third norm. Their retained degrees and complete old real covers (cover the smaller-degree polynomial and evaluate the other by exact outward Taylor recentering) are:
\[
\begin{array}{c|rr|r}
(\tau,i)&\text{early degree}&\text{third degree}&\text{complete old boxes}\\\hline
(1,a)&90&97&40\\(1,b)&90&97&40\\
(a,1)&98&99&38\\(a,b)&98&107&38\\
(b,1)&104&102&52\\(b,a)&104&110&52
\end{array}
\]
Every inherited leading coefficient at the displayed cap separates on the actual sealed head. All 260 old boxes are cut by the other norm (strict margin \(>2^{-127}\)); no T or y lift is discarded by approximate pole overlap. This excludes the full \(B(\tau)=0\) lane in all literal orders, whether or not the endpoint's norm of \(B\) is zero. The independent axis \(N_B=0\) with \(B(\tau)\ne0\) is not part of this result.

### Constant-C lane with the same direct rows

If \(C_n'=0\), the explicit old polynomial is \(-a^5+11a^4-42a^3+62a^2-34a+6\). It has a complete three-box real cover; this slice has \(e_2=-\gamma J_\tau\ne0\) in unscaled endpoint coordinates. Evaluate the same two terminal norms at each old box, without the \(B(\tau)\) condition or any old or terminal deflation, and cover the first \(T\) norm of pad sixteen with separated leading coefficient. For role order as above the three old-box counts are \((4,4,4,4,6,6),(6,6,4,4,4,4),(4,4,4,4,4,4)\). All 80 terminal boxes are separated by the true-third norm with normalized margin \(>2^{-48}\). This uses the same direct bank, with no extra terminal comparison.

Run `sdirk16-affine-linked-fresh-direct-guards.py` beside the tracked shared finite-clock replay and its siblings. This opt-in sibling does not change the finite-clock runner or any of its modes. Its own default runs both independent slices; `--B-tau-zero` and `--constant-C` split them, `--guards` checks the structural identities and three affine terminal units, and `0`–`5` split only the six \(B(\tau)=0\) roles in table order. All checks use one sealed provider per invocation and exact outward arithmetic. No separate numerical boxes are stored and no Lean or unrestricted stage-count claim is made.

## The first-clock endpoint remains quadratic

**Scoped result.** Keep the real ordinary order-ten width-sixteen fixed-head causal six-site chart, actual feed and protection, weighted adjoint, distinct nonzero live masses and shares, nonzero grouped defect mean and no length-three pure mean kernel, regular affine old labels \(1,a,b=2a-1\) outside \(3a-5=0\), no masks, non-old first two and terminal clocks, and a nonzero linked second strict tap. In actual chronology \(y,z,i,d,\tau,T\), the three old labels are \(i,d,\tau\). The paid directed endpoint \(E_\tau(X,T)\), seen as a first-clock polynomial \(e_2X^2+e_1X+e_0\), has \(e_2\ne0\). This is exactly the linear-endpoint slice \(e_2=0\), not the general regular chart or an unrestricted stage bound. The proof uses neither a division by \(V_z\) nor the zero-response or old-\(U\) exclusions.

### From a linear endpoint to a linear terminal projective pair

Use the already paid endpoint notation \(Q=(X-1)(X-a)(X-b)\), \(Q_\tau=(X-i)(X-d)\), and \(b_0=q_2-Tq_1,\ \ell=Tq_0-q_1,\ c=q_3-Tq_2,\ q_j=\mathcal M(X^jQ)\). Thus \(z=Z_y/B(y)\), \(Z_y=c-yb_0\), \(B(X)=b_0+\ell X\), with actual \(B(y)\ne0\). For \(A_j=\Delta_T(X^j Q_\tau)\), let \(M=\ell A_1+b_0 A_0,\ V_{\rm m}=\ell A_2+c A_0,\ W_{\rm m}=b_0 A_2-c A_1\), \(\Phi=W_{\rm m}+V_{\rm m}X-MX^2\), and \(J_\tau=\Phi(\tau)\ne0\). The paid affine director is \(U_\tau=(J_\tau K-K(\tau)\Phi)/(X-\tau)\); the paid endpoint is
\[
 E_\tau=C U_\tau-\gamma J_\tau Q_\tau.
\]
Indeed its three-minor form is \(n J_\tau + K(\tau) C[(\tau+X)M-V_{\rm m}]\), with \(n=C K[X,\tau]-\gamma Q_\tau\). This identity and the first-row endpoint law are valid in literal chronology, not a reverse calibration.

Write \(K_n=2D_o K,\ C_n=c_s C,\ f_n=2D_o(J-I)K,\ c_s=3S_2D_o,\ H_0=(a-3)(a-2)^2(a-1)^3\), so \(C_nK_n+c_s f_n=2H_0 Q\) and \(2D_o c_s\gamma=2H_0\). Set \(C_0=C_n(0), C_1=C_n'\), \(U_n=2D_oU_\tau=w_0+w_1X\). By \(\tau=1,a,b\), let
\[
 \beta=(D_o,D_oS_2,S_2),\quad k=K_n(\tau)/\beta=(1,-1,-e),\quad s_\beta=D_oS_2/\beta=(S_2,1,D_o).
\]
The normalized quadratic leading coefficient is \(E_2=(C_1 w_1-2H_0 J_\tau)/\beta\). On \(E_2=0\), \(w_1,C_1\ne0\) by \(H_0J_\tau\ne0\). The remaining endpoint is nonzero (the existing no-old-\(C\)-zero result and its nonvertical directed-endpoint consequence), so its actual finite root has nonzero linear coefficient.

Define, both affine in \(T\),
\[
 \Psi=c[K_n]_2+b_0[K_n]_1-\ell[K_n]_0,\qquad
 B_\tau=B(\tau).
\]
The static identity \(\ell W_{\rm m}=b_0V_{\rm m}-cM\) gives
\[
 \Psi J_\tau=(c-\tau b_0)w_1+B_\tau w_0 .
\]
It holds identically, before substituting \(E_2=0\). Hence on that slice either \(B_\tau=0\) or the quadratic pair \((w_0,w_1)\) has the same ratio as the pair
\[
 W=C_1\Psi-2H_0(c-\tau b_0),\qquad V=2H_0 B_\tau .
\]
Here \(V\) is a projective coefficient, not \(V_z\). At an actual \(B_\tau\ne0\), this pair is obtained by multiplying \((w_0,w_1)\) by \(2H_0 B_\tau/w_1\ne0\). For the restored branch use instead the original pair \(W=w_0,V=w_1\).

For either pair construct
\[
 \theta=C_0V+C_1 W-C_1 V[Q_\tau]_1,\quad
 Y=C_1 V[Q_\tau]_0-C_0W,\quad
 B_h=b_0\theta+\ell Y,\quad Z=c\theta-b_0Y,\quad U_h=W B_h+VZ .
\]
At a physical linear endpoint \(\theta\ne0,\ y=Y/\theta,\ z=Z/B_h\) with \(B_h\ne0\). In this normalization \(c_s(W+VX)\) and \(\theta\) multiply the unscaled \(U_\tau(X)\) and \(e_1\) by exactly the same nonzero physical scale. No coefficient of either early model has been inverted.

### Two genuine rows and their primitive normalization

Let \(P=4e p_X\), so \(P_0=p_0=4a^3-18a^2+26a-12,\ P_1=-2h(a+1),\ P_2=h=3a-5\). Put
\[
 P_h=\theta^2P(Y/\theta),\quad
 L_h=P_1\theta B_h+P_2(Y B_h+\theta Z),\quad
 H_h=\theta^2[4e Y B_h+\theta p_0B_h-3(e+h)\theta Z]+[\theta Z-(Y+2\theta)B_h]P_h .
\]
The actual early equation \(L_X U_\tau(z)-H_X e_1=0\) gives
\[
 X_r=c_s \theta L_h U_h-B_h H_h=0.
\]
In fact \(L_h=4e\theta B_h L_X\), \(H_h=4e\theta^3 B_h H_X\); this is only multiplication by the true scales.

For the true third use \(F^h=B_h(\theta X-Y)K_n+c_s U_h f_n\). The genuine responses \(J_\tau V_z=(z-\tau)U_\tau(z)\), \(J_\tau\delta=-(z-\tau)(z-y)e_1\) show that this actual paid length-three old-null input has zero first two means. Its strict primitive has zero mean at the literal third \(i\). As in the tracked third-comparison proof, the first and third zero reads of the primitive give the literal terminal-decoder wedge, without a terminal-model pivot. With \(R=R_T,\ \widetilde B_R=(2H_0 e/D_o)B_R,\ \widetilde B_R^h=\theta^2\widetilde B_R(Y/\theta)\) the polynomial form is
\[
 I_r=\widetilde B_R^h\,\mu F^h(i)
    -H_0R(i)\big[\theta B_h P_h+c_s U_h(4e\theta^2-P_h)\big]=0,\qquad \mu=J-I .
\]
Here \(B_{\mu((X-y)K)}=p_X\) and \(B_{\mu f}=1-p_X\); the signs follow by linearity and the scale \( (2H_0e/D_o)2D_o/(4e)=H_0\). The restored verifier uses this row before dividing the additional old unit \((a-1)^2S_2D_o\) out of the known raw terminal model helper. For the projective \((W,V)\) pair both rows have padded terminal degree seven and are homogeneous in that pair of degrees five and four, respectively.

One important old division is available before any norm. Define the affine row
\[
 V_r=s_\beta[K_n]_2(c-\tau b_0)+C_1 k\ell .
\]
The exact identities
\[
 W=C_1(K_{n,1}+\tau K_{n,2})B_\tau-\beta V_r,\qquad
 W+VX=C_1 K_n[X,\tau]B_\tau+\beta(s_\beta K_{n,2}X B_\tau-V_r)
\]
use \(2H_0=(C_1+S_2D_o)K_{n,2}\). Hence \(C_n(W+VX)-C_1 V Q_\tau\) has both coefficients \(\theta,-Y\) divisible by \(\beta\): the remaining bracket \(C_n K_n[X,\tau]-2H_0Q_\tau\) is the exact old-divisible endpoint factor already used in the finite-clock and reflected proofs. Replacing \(\theta,Y\) by \(\theta/\beta,Y/\beta\) and \(c_s\) by \(c_s/\beta\) therefore divides \(X_r,I_r\) by \(\beta^5,\beta^4\), respectively, by plain homogeneity. This is a polynomial division, not an exclusion of any neighbourhood of a pole.

### Restoring the projective joint-zero fibre

The exact syzygy above also gives
\[
 (c-\tau b_0)E_2=C_1 k\,B_\tau(V_{\rm m}-\tau M)-V_r J_\tau .
\]
At a physical \(B_\tau=0,E_2=0\) one must have \(V_r=0\) since \(J_\tau\ne0\); the restored calculation uses the raw \((w_0,w_1)\), not the zero projected pair. The affine-pair norm \(G_\tau=\operatorname{Res}_{1,1;T}(B_\tau,V_r)\) has exact old degrees \(9,8,11\). To see the caps, write \(R(A,B)=\operatorname{Res}_{1,1;T}(A,B)\) with consistent orientation. This norm is
\[
 s_\beta K_{n,2}[R(b_0,c)+\tau R(\ell,c)]
 +(s_\beta K_{n,2}\tau^2+C_1k)R(b_0,\ell).
\]
The affine-pair minors have old cap four. The combined coefficient in the second term has old degrees \(5,4,7\), not the naive side \(5,8\); direct old-polynomial cancellation is checked symbolically. Exact leading coefficients separate. All \(5,4,7\) old boxes have a separated restoring slope, so there is one terminal lift each. Both literal thirds are tested at each lift by the actual early/third rows above. All 32 comparisons cut, with maximum available separation on each \(>2^{-49}\).

### Retained projective norm factors, and final six real covers

On the remaining branch use \((W,V)\) projectively and \(B_\tau\ne0\). The replay checks over the exact sealed coefficient field that \(G_\tau\) is coprime to the \(T\)-slope of \(B_\tau\), to \(R(B_\tau,c-\tau b_0)\), and to \(D_o,S_2,(a-1)(a-2)(a-3)\). These are padded complex resultant unit checks, not merely checks against real old strips. At a root of \(G_\tau\) of order \(k_0\), the moving \(B_\tau\)-root \(\eta\) is finite with \(c-\tau b_0\) a unit. The pair \(W,V\) lies in \((t^{k_0},T-\eta)\) in the old local ring, because both \(B_\tau,V_r\) do, and the last exact syzygy gives \(E_2(\eta)\in(t^{k_0})\).

For the primitive binary roots of \(E_2\) let \(\rho_j=\min(k_0,v(T_j-\eta))\) at roots reducing to the centre and zero elsewhere, including infinity, and let \(c_E\) be the content of padded \(E_2\). Gauss/product gives \(c_E+\sum\rho_j\ge k_0\). A homogeneous pair row of degree \(m=5\) or \(4\) contributes at least \(m\rho_j\) there. Its pad seven gives resultant valuation at least \(m k_0+(7-m)c_E\). This is strict beyond \(m k_0\) at any actual finite root with \(B_\tau\ne0\): if the content is positive keep the displayed surplus; otherwise its reducing primitive root is off the graph centre and its paid row vanishes as a separate positive contribution. Thus the \(G_\tau^5,G_\tau^4\) divisions are polynomial and retain actual roots even in a fibre with a graph root at another terminal.

Other retained-resultant divisions concern only exact forbidden old parameters. At the three old roots of \(H_0\), \(C_1,D_o,S_2,e\) are units and \(\theta=C_1W,\ Y=-C_0W,\ U_h=W B_h\pmod{H_0}\), in homogeneous form, without dividing by \(\theta\). Put \(\omega=-C_0/C_1\). The already checked free-\(z\) identity \((L_X-C'H_X)|_{y=\omega}\in(H_0)\) gives \(X_r\in(H_0)\). Also
\[
 F^h=2H_0 W B_h Q+V[B_h((C_0-C_1[Q_\tau]_1)X-C_1[Q_\tau]_0)K_n+c_s Z f_n]
\]
and \(V=2H_0B_\tau\), so \(F^h\in(H_0)\). The normalized quartic model satisfies \(\widetilde B_R(\omega)\in(H_0)\), checked on all five free quartic monomials. The second term of \(I_r\) gains another \(H_0\) since its remaining bracket, modulo \(H_0\), is \(B_h W\theta^2[(C_1-c_s)P(\omega)+4e c_s]\), and the last old factor is identically divisible by \(H_0\) after clearing the unit \(C_1\). Thus \(I_r\in(H_0^2)\). With the pad-two \(E_2\), these give \(H_0^2,H_0^4\) in the two norms.

There is also one cross-pole \(p=S_2,1,D_o\) by \(\tau=1,a,b\). At either nontrivial \(p=0\), exact reductions give \(K_n=K_{n,2} Q_\tau,\ C_n=C_1(X-\tau),\ K_{n,2}C_1=2H_0\) and \(c_s=0\). Substitution gives
\[
 \theta=-2H_0 C_1 Q_\tau(\tau)\ell,\qquad Y=2H_0 C_1 Q_\tau(\tau)b_0
 \pmod p .
\]
Thus \(B_h=0\pmod p\) and both polynomial rows lie in \((p)\), contributing \(p^2\) to both padded norms. The old \(\beta,H_0,p\) divisors are pairwise coprime in each nontrivial role (constant factors aside), and the \(G_\tau\) unit checks prove the graph contributions are disjoint. No approximate collision handling is used.

For the degree ledger, \(w_0,w_1\) have old cap seven by their static three-minor formulas; the degree-two endpoint coefficient \(E_2\) has old caps \(9,7,10\) by role. In the projective pair \(W,V\) have old caps ten and nine respectively, so \(\theta,Y\) have cap fifteen, \(B_h,Z\) cap seventeen, \(U_h\) cap twenty-seven. The normalized terminal model coefficients have old cap six. With \(T\)-pad seven, the raw old caps of \(X_r,I_r\) are \(82,\ 71+4\deg_a(i)\). Hence their raw outer norm caps are \(7\deg_a E_2+164\) and \(7\deg_a E_2+2(71+4\deg_a i)\) using the displayed \(E_2\) caps. Subtract the proved \(G_\tau^5/G_\tau^4,\ \beta^{10}/\beta^8,\ H_0^2/H_0^4,\ p^2/p^2\) old degrees. The retained early/third degrees and complete real covers of the third old polynomial are
\[
\begin{array}{c|rr|r}
(\tau,i)&\text{early degree}&\text{third degree}&\text{third old boxes}\\\hline
(1,a)&136&125&35\\(1,b)&136&125&35\\
(a,1)&111&95&10\\(a,b)&111&103&15\\
(b,1)&141&122&31\\(b,a)&141&130&32
\end{array}
\]
All 158 old boxes are cut by the independent early norm using outward Taylor expansion at each box centre, with absolute separation \(>2^{-94}\) (this avoids avoidable cancellation inflation from interval Horner near old poles). Every old leading coefficient separates at the stated cap; no unresolved leading tail has been truncated. The restored and principal branches therefore give the complete \(e_2=0\) exclusion in this scope.

Run `sdirk16-affine-linked-fresh-direct-guards.py --linear-endpoint` to check all six roles. Append `0`–`5` to split the listed roles or `--guards` to run the structural checks and 32 restores. These opt-in projective rows share the direct runner's sealed head, model-bank checks, and outward Taylor evaluation. Its existing default and all earlier modes are unchanged. No old or terminal boxes are stored.

## B does not vanish at any old clock

Keep the exact real width-sixteen guarded regular affine linked zero-mask fresh-terminal chart of the shared direct projection, with actual chronological order \(y,z,i,d,\tau,T\). For **every** old label \(r\in\{1,a,b\}\), \(B(r)\ne0\). The published \(r=\tau\) exclusion is unchanged. The new part treats \(r\ne\tau\) and is independent of the endpoint's \(B\)-norm and of the affine director's leading coefficient. It does not change the unrestricted 15–17 interval.

For a putative \(B(r)=0\), set \(t_{0,r}=r q_1-q_2,\ t_{1,r}=r q_0-q_1\), so \(B(r)=t_{1,r}T-t_{0,r}\). The three exact affine-pair unit checks of the original \(B(\tau)=0\) proof are indexed by the **evaluation label** \(r\), not by the penultimate role. They give \(T=t_{0,r}/t_{1,r}\) on this slice without dropping a double-zero fibre. Keep the actual \(\tau\), the normalized endpoint \(E^n\) for that \(\tau\), and the genuine third \(I_{\rm dir}\) for the literal \(i\). The already proved \(H_0\) and, when actual \(\tau=b\), \(e^2\) divisions of both padded \(y\)-norms hold coefficientwise in \(T\), before any of these substitutions. Thus the exact same degree-sixteen homogeneous projection and pole division apply to this different linear terminal graph. No symmetry or clock interchange is used.

Writing \(m=(9,7,10)_\tau,\ d_r=(2,3,3)_r\), and \(v_\tau=6+6[\tau=b]\), the retained early cap is \(4m+28+16d_r-v_\tau\), and the literal-third cap is \(3m+2(18+4\deg_a i)+16d_r-v_\tau\). The early row is independent of the third label, so one complete early old cover per \((r,\tau)\) serves both literal middle chronologies. All early leads separate at the caps:
\[
\begin{array}{c|r|r}
(r,\tau)&\text{early degree}&\text{complete old boxes}\\\hline
(1,a)&82&34\\(1,b)&88&42\\(a,1)&106&30\\(a,b)&104&42\\(b,1)&106&42\\(b,a)&98&48
\end{array}
\]
The corresponding 476 genuine third checks on the 238 old boxes all separate by more than \(2^{-85}\), using outward Taylor recentering exactly as in the original direct projection. No omitted collision intervals or independent tableau hypotheses are introduced.

Use the shared runner `sdirk16-affine-linked-fresh-direct-guards.py --other-old-B`, optionally followed by `0`–`2` to choose the evaluation label in order \(1,a,b\). There is no change to the original default, old-penultimate mode, linear-endpoint mode, or separate finite-clock runner.

## Physical pair and mass coordinates for the remaining regular affine chart

**Necessary reduction, not an exclusion.** Keep the real ordinary order-ten width-sixteen regular affine linked, zero-mask fixed-head fresh-terminal chart of the existing finite-abscissa theorem. In actual chronology \(y,z,i,d,\tau,T\), the three distinct old labels \(i,d,\tau\) are \(1,a,b=2a-1\), the first two and terminal labels are non-old, and the six live grouped masses are nonzero. The feed, weighting, protected isolation, true five-row bank, and old/model reductions are exactly the tracked hypotheses. Below are four necessary polynomials in the *unordered* early sum \(s=y+z\) and product \(p=yz\), with the actual first clock then oriented by the paid endpoint. Their total \((s,p)\) degrees are at most \(6,6,8,8\). No existence or converse about physical tableaux is inferred.

### Terminal graph paid by the literal quadrature

Let \(Q=(X-1)(X-a)(X-b)\), let \(P_r\) denote the protected cubic hull, and let \(\mathcal M(F)=\mathcal I_r(P_r F)\) in the reverse coordinates of the actual scalar quadrature. The literal scaled grouped weights at the six live sites are \(q_\xi\); by definition this is the pooled output weight multiplied by \(P_r(\xi)\). The protected sites have zero contribution to this functional. Scalar accuracy to degree nine implies
\[
 \sum_{\xi\ {\rm live}} q_\xi F(\xi)=\mathcal M(F)\quad(\deg F\le6)
\]
because \(\deg P_r=3\); repeated physical rows at a live label simply pool their weights. Write \(m_j=\mathcal M(X^jQ)\). For \(A(X)=Q(X)(X-y)(X-z)\) the only possibly nonzero live evaluation is at \(T\). Its degree is five, and \(XA\) has degree six. Consequently the following unit is the **actual** terminal cardinal mass:
\[
 \mathcal D=m_2-s m_1+p m_0=\mathcal M(A)
           =q_TQ(T)(T-y)(T-z)\ne0,\qquad
 \mathcal N=m_3-s m_2+p m_1=\mathcal M(XA)=T\mathcal D .
\]
No sign assumption is made on \(q_T\). Set \(T=\mathcal N/\mathcal D\) homogeneously. This is not a determinant pivot guessed from a projected box.

Set \(B(X)=m_2-Tm_1+(Tm_0-m_1)X\) as in the earlier direct projection. The same cardinal argument on the two omitted early sites gives \(D_y=B(z),D_z=B(y)\), where \(D_\xi=q_\xi\prod_{\chi\ne\xi}(\xi-\chi)\). Define the quadratic
\[
 \Theta(X)=(m_2-Xm_1)^2-(m_1-Xm_0)(m_3-Xm_2).
\]
Writing \(A_y=m_2-ym_1,\ E_y=m_1-ym_0,\ F_y=m_3-ym_2\), one has \(\mathcal D=A_y-z E_y,\ \mathcal N=F_y-z A_y\), hence
\[
 \Theta(y)=\mathcal D B(y)=D_TD_z,\qquad
 \Theta(z)=\mathcal D B(z)=D_TD_y .
\]
Both are nonzero physically. In particular, the usual transform denominator \(\Omega=B(y)B(z)\) is represented by the explicitly symmetric \(\Theta(y)\Theta(z)=\mathcal D^2\Omega\), with no assumption on the leading coefficient of \(\Theta\). If desired, every earlier old-label \(B(r)\) guard is a linear condition \((m_2-rm_1)\mathcal D-(m_1-rm_0)\mathcal N\ne0\) in these coordinates; the reduction below does not require those guards.

### The early strict ratio without the endpoint

Let \(K,C,f=(J-I)K,\gamma\) be the established regular affine head functions, with \(f+CK=\gamma Q\), \(V=EK-u\), and \(u_\xi=\lambda/D_\xi\). The true primitive is \(SV=E(JK)+(C-1)u\); thus \(((S-I)V)_x=f(x)+C(x)u_x\). At the causal first live row this is zero, and \(C(y)\ne0\) by the known first calibration with \(Q(y)\ne0,\gamma\ne0\). Therefore
\[
 u_y=-f(y)/C(y),\quad u_z=-f(y)\Theta(z)/(C(y)\Theta(y)).
\]
The actual second response \(V_z\) and strict difference \(\delta=f(z)+C(z)u_z\) have common denominator \(C(y)\Theta(y)\). Normalize them using \(K_n=2D_oK,\ f_n=2D_of,\ C_n=c_sC\), \(c_s=3S_2D_o\). Define
\[
 \mathscr V=C_n(y)\Theta(y)K_n(z)+c_s f_n(y)\Theta(z),\qquad
 \mathscr D=\frac{C_n(y)\Theta(y)f_n(z)-C_n(z)\Theta(z)f_n(y)}{z-y}.
\]
Then \((\mathscr V,\mathscr D)=(2D_o c_s C(y)\Theta(y))(V_z,\delta/(z-y))\). The quotient defining \(\mathscr D\) is polynomial before evaluation. Do **not** interpret \(V_z\) as an independent model scalar; these formulas use the actual first calibration and literal cardinal masses.

Reduce in the ring with \(Y^2-sY+p=0\), taking \(Y=y,\ z=s-Y\). Every \(y^j z^k\) with \(j\le3,k\le2\) reduces to affine-in-\(Y\) with coefficient degrees at most two in \((s,p)\): cancel common \(yz=p\), then use the quadratic for the remaining powers. Hence \(\mathscr V\) has this form. For \(\mathscr D\), the determinant of two cubics divided by \(z-y\) is symmetric with joint degree at most two in \((s,p)\): for \(0\le j<k\le3\),
\[
 \frac{y^j z^k-z^j y^k}{z-y}=p^j(1,\ s,\ s^2-p)_{k-j-1}.
\]
In particular \(\mathscr D\ne0\) on the linked physical branch.

### Orientation by the true endpoint, and three affine paid comparisons

Use the normalized \(E^n(X,T)=(C_n U_n-2H_0 J_\tau Q_\tau)/\beta_\tau\) from the tracked direct bank, where \(\beta_\tau=(D_o,D_oS_2,S_2)_\tau\), together with \(E_\tau,C,U_\tau,J_\tau\) and the paid identities
\[
 E_\tau(y)=0,\qquad J_\tau V_z=(z-\tau)U_\tau(z),\qquad
 J_\tau\delta=-(z-\tau)(z-y)H,\quad H=[X]E_\tau+s[X^2]E_\tau .
\]
The identities use the actual chronological endpoint and second calibration. In particular \(H\ne0\) from actual \(\delta\ne0\) and the literal distinct clocks. Homogenize only the \(T\) argument of \(E^n\) to pad two at \((\mathcal N,\mathcal D)\); call the resulting coefficients \(\widehat e_0,\widehat e_1,\widehat e_2\). These are polynomials of degree at most two in \((s,p)\). Set
\[
 H_*=\widehat e_1+s\widehat e_2,\qquad
 Y_*=\widehat e_2 p-\widehat e_0,\qquad
 {\cal G}=Y_*^2+H_*(p\widehat e_1+s\widehat e_0).
\]
Since \(H_*=\mathcal D^2(2D_oc_s/\beta_\tau)H\), \(H_*\ne0\) physically. Reducing the endpoint modulo \(Y^2-sY+p\) gives the exact row \((-Y_*,H_*)\) on \((1,Y)\).
Thus the unique admissible orientation is \(y=Y_*/H_*,z=s-y\); the pair is genuine exactly when \(Y_*^2-sH_*Y_*+pH_*^2={\cal G}=0\). This stays valid for a linear endpoint, a degenerate moment Hankel minor, and a balanced pair: it never divides by \(e_2,\ell,C'\), or by a head sample.

Use the already paid early model rows \(L_FU_\tau(z)-H_FH=0\) and literal third \(A_1H+A_2 U_\tau(z)=0\). The signs are therefore
\[
    L_F\mathscr V+H_F\mathscr D=0,\qquad
    A_1\mathscr D-A_2\mathscr V=0
\]
by the two displayed second-response identities. Both equations are homogeneous and still valid without dividing by \(V_z\) or a model read. For the early row take \((F,U_F,\iota)=(P,4e U_X,4e)\) or \((\widetilde B_{R^\#},\widetilde U_{R^\#},0)\), with \(P=4e p_X,\ e=4a^3-24a^2+39a-17\), \(R^\#=\mathcal D^2 R_T(\mathcal N/\mathcal D)\) in the quadratic terminal parameter, and \((\widetilde B_R,\widetilde U_R)=(2H_0e/D_o)(B_R,U_R)\). These simply scale the two actual model rows. Writing \(c_F=F_0-pF_2,\ L_F=F_1+sF_2\), the affine remainder of \(H_F=\iota y+U_F(z)+(z-y-2)F(y)\) is
\[
 (U_F)_0+s(U_F)_1+(s-2)c_F+2pL_F
  +Y[\iota-(U_F)_1-2c_F-(s+2)L_F] .
\]
For the third use the already paid direct-bank \(A_1,A_2\), with \(R=R^\#\) for the same common scale and with the literal \(i\). Reduce the indicated products in the same pair quotient; the old labels are not permuted after orientation. Let \(X_{\rm pair},R_{\rm pair},I_{\rm pair}\) denote those three remainder pairs. Cross each with the endpoint pair \((-Y_*,H_*)\) to get the three polynomial equations \(\Pi_X=\Pi_R=\Pi_I=0\). No division by an early coefficient is made. On \(\mathcal D H_*\ne0\), these polynomials and \({\cal G}\) are equivalent to these four **scalar necessary tests** at the reconstructed oriented clocks, not to physical existence.

### Exact degree ledger and remaining guards

The endpoint pair has \((s,p)\)-degree at most three, with top row \(\widehat e_2^{[2]}(-p,s)\). The early \(X,R\) rows have caps four and six, with top homogeneous parts proportional to \((-p,s)\): the highest-degree part of the \(H_F\) row is \(s F_2^{[\deg F_2]}(p,-s)\) at the stated padded degrees. The third affine pair has cap six. Its possible top part from \(\mathscr D A_1\) is proportional to \((-p,s)\), because the sole degree-raising operation in \(A_1\) is the square reduction in \(\widetilde B_R(y)(g_1-yf(i))\), with \(y^2\mapsto(-p,s)\). Likewise the only degree-six part of \(\mathscr V A_2\) comes from the same square reduction (\(A_2\) has cap three). Thus the highest nominal degrees of the three determinants cancel without a division or generic-leading assumption. The resulting caps are
\[
\begin{array}{c|cc}
 &\deg_{s,p}&\deg_a\\\hline
 {\cal G}&6&2m+8\\
 \Pi_X&6&m+19\\
 \Pi_R&8&m+26\\
 \Pi_I&8&m+29+4\deg_a i
\end{array}
\qquad m=(9,7,10)_\tau .
\]
For the old ledger, \(\mathcal D,\mathcal N\) have old cap two, \(\widehat e_j\) old cap \(m+4\), and \(\mathscr V,\mathscr D\) old cap twelve. The fixed early \(P,4e U_X\) coefficients have old cap three. The fixed-\(R\) old model scales have cap six for both \(\widetilde B_R\) and \(\widetilde U_R\). In the existing exact polynomial model, \(\widetilde U_R=3U_{\rm raw}/(a-1)^2\); all ten free-quartic coefficients divide exactly with old cap six. Substituting \(R^\#\) adds four. The affine third coefficients then have old cap \(13+4\deg_a i\). These are coefficient bounds before any numerical specialization. The universal top cancellation can also be verified with arbitrary quadratic coefficient polynomials along the generic ray \((s,p)\mapsto(ts,tp)\).

The only new coordinate reversal denominators are \(\mathcal D,H_*\), both paid above. Reversing on their zero loci is not allowed. Even on \( \mathcal D H_*\ne0\), projection roots must satisfy all chart guards before any reconstruction claim: distinct real \(y,z,T\) off the old and protected labels; distinct regular old labels and their nonzero coefficient denominators; nonzero literal pooled masses and valid physical shares; \(C(y)\Theta(y)\Theta(z)\ne0\), the actual nonzero defect-mean scale, linked \(\mathscr D\ne0\), \(J_\tau\ne0\), unmasked old reads, and actual decoder and right-bank rank. When targeting the already reduced generic lane one must also retain its independently proved \(V_z\), endpoint, and other nonzero guards, not impose them in unrelated cases. No rank of the physical reconstruction, no existence of a tableau, and no unrestricted stage bound follows from this reduction alone.

### The actual mass makes the common elimination small

Write \(J_m=m_0m_2-m_1^2\). The previous pair-coordinate reduction did not invert it. If \(J_m\ne0\), invert the true two-by-two linear map \((s,p)\mapsto(\mathcal D,\mathcal N)\):
\[
 s=s_0+(m_1-m_0T)\mathcal D/J_m,\quad
 p=p_0+(m_2-m_1T)\mathcal D/J_m,\quad
 s_0=(m_0m_3-m_1m_2)/J_m,\quad
 p_0=(m_1m_3-m_2^2)/J_m .
\]
The new variable is the literal already nonzero mass \(\mathcal D=D_T\), not an unconstrained normalization. There is an exact polynomial content reduction: the polynomial \(\Theta(X)-(m_2-m_1X)\mathcal D+(m_1-m_0X)\mathcal N\) equals \(-J_m(X^2-sX+p)\). Thus the linear expression gives \(\Theta\) at either root of the pair hull. It follows that the two early-response numerators \(\mathscr V,\mathscr D\) have coefficients in the ideal \((\mathcal D,\mathcal N)\). This is also true for the divided antisymmetric row \(\mathscr D\): replace \(\Theta\) by this linear expression **before** the divided difference, which is a polynomial in each of its two components. The homogeneous endpoint coefficients and \(R^\#\) lie in the square of the same ideal. Hence along \(\mathcal N=T\mathcal D\) the four equations have factors \(\mathcal D^4,\mathcal D^3,\mathcal D^5,\mathcal D^5\), respectively, removed exactly at the already-paid nonzero mass. The earlier total degree bound now gives degrees \(2,3,3,3\) in \(\mathcal D\) at fixed \((a,T)\). Equivalently feed the two numerators divided by their common mass into the existing early and third templates, using the fixed \(T\) endpoint and terminal model without their extra homogenizing powers.

This also identifies the previously unresolved endpoint \(B\)-norm branch. Write \(P_0(X)=X^2-s_0X+p_0\). The divided mass projector is exactly the padded norm
\[
 G_T(d)=\operatorname{Res}_{2,2;X}\bigl(E^n(X,T),\,P_0(X)+d B(X)/J_m\bigr),
 \qquad d=\mathcal D.
\]
The hull in its second argument is monic. Its \(d^2\) coefficient is \(e_2^n\operatorname{Res}_{2,1;X}(E^n,B)/J_m^2\), by the binary product formula or direct expansion. At fixed physically admissible \((a,T)\) this polynomial is not identically zero. A fixed common root of every pair hull would have to satisfy \(B(x)=P_0(x)=0\); if \(\ell\ne0\), evaluating at \(x=-b_0/\ell\) gives \(P_0(x)=\Omega/\ell^2\ne0\), and if \(\ell=0\), \(B\) is a nonzero constant by \(\Omega\ne0\). Infinity cannot be a fixed root of the monic hulls. The endpoint is nonzero. Thus in the already quadratic endpoint chart the \(B\)-norm-zero case is precisely a drop to a **linear** mass projector when there is a physical root. Its linear coefficient is nonzero on a physical frame (nonzero polynomial with a finite root and vanishing quadratic coefficient), so the mass has an exact linear reconstruction rather than a quadratic pivot. This characterizes the branch; it does not itself exclude it.

The \(J_m=0\) moment-map rank loss is separate from the linear mass projector. The fixed-head quartic \(J_m\) has a separated leading coefficient and four complete real old boxes. At each, take the same published early and literal-third padded \(y\)-norms without any terminal factors removed. Each early terminal polynomial has separated degree sixteen. The four complete terminal cover rows, in order of the old boxes and \(\tau=1,a,b\), are \((10,12,10),(8,14,12),(10,8,14),(10,12,12)\). Each of the 132 terminal boxes is cut by the third norm in both literal middle chronologies, making 264 exact cuts, each by more than \(2^{-64}\). No near-collision is omitted. This excludes the actual moment-map rank loss for the stated guarded chart irrespective of the endpoint norm or director slope. Consequently the mass-coordinate change is valid on every remaining physical frame in that chart, with the other physical reversal guards above still needed at projected candidates.

Run `python -B sdirk16-affine-linked-fresh-mass-rank.py` in this directory to replay the four-box guard with the same sealed head and the existing direct-row provider. No numerical boxes are stored.

## The endpoint B-norm cannot vanish in the guarded affine linked fresh-terminal chart

**Scoped exclusion.** In the existing guarded real ordinary order-ten width-sixteen regular affine linked fresh-terminal chart, take the actual chronological order \(y,z,i,d,\tau,T\), with \(i,d,\tau\) a literal permutation of \(1,a,b=2a-1\), zero masks, and the same sealed physical head, nonzero mean, rank, feed, protection and weighted-adjoint hypotheses. The first two and terminal sites are non-old. Then \(N_B=\operatorname{Res}_{2,1;y}(E^n,B)\ne0\) in **all six** literal roles. This does not decide the remaining \(N_B\ne0\) generic feasibility or the unrestricted 15–17 stage interval. The proof uses the already paid nonzero \(\ell\), actual linked response and quadratic endpoint guards, and the four-box exclusion above of the degenerate mass-moment minor \(J_m\). It needs neither the constant-director veto nor the other-old \(B\) veto.

### Physical root and exact coefficient specialization

Use the same direct bank as in the tracked \(B(\tau)=0\) proof. Set \(b_0=q_2-Tq_1,\ell=Tq_0-q_1,c=q_3-Tq_2,\Omega=b_0^2+\ell c\), \(B(y)=b_0+\ell y\), and \(J_m=q_0q_2-q_1^2\). Here \(\beta_\tau=(D_o,D_oS_2,S_2)_\tau\) and \(q_j=\mathcal M(X^jQ)\); \(J_m\) is the exact unit already established from the literal mass-coordinate proof. Mark the static moment minors \(M,V,W\) using \(A_j=\Delta_T(X^j Q_\tau)\), with \(Q_\tau=Q/(X-\tau)=(X-i)(X-d)\), and put \(\Phi=W+VX-MX^2,\ J_\tau=\Phi(\tau)\). Recall \(U_n=(J_\tau K_n-K_n(\tau)\Phi)/(X-\tau)=w_0+w_1X\) and \(E^n=(C_n U_n-2H_0J_\tau Q_\tau)/\beta_\tau=e_2X^2+e_1X+e_0\). In this note the \(e_j\) are those of the normalized endpoint.

Suppose \(N_B=e_2 b_0^2-e_1 b_0\ell+e_0\ell^2=0\). The endpoint shares the finite root \(-b_0/\ell\) with \(B\). The actual root \(y\) cannot be that root because \(B(y)\ne0\). Thus its oriented projective coordinates are
\[
 (Y,\theta)=(e_2b_0-\ell e_1,\ \ell e_2),\qquad y=Y/\theta .
\]
These formulas use the already proved quadratic endpoint, with \(\ell e_2\ne0\) physically. In particular \(b_0Y=N_B-\ell^2 e_0\). Let \(X^\#(T)\) and \(I^\#(T)\) be the actual direct early-\(X\) and literal-third polynomials \(X_{\rm dir},I_{\rm dir}\) homogenized in \(y\) at \((Y,\theta)\) to pads four and three. They are necessary at the physical terminal because the same actual \(E^n\) and actual decoder are used, not a fictitious first calibration at the discarded endpoint root.

Let \(m=(9,7,10)_\tau\) be the old cap of \(E^n\), and \(d_i=\deg_a i\). The \((a,T)\) caps for \(N_B,X^\#,I^\#\) are \((m+4,4),(4m+22,16),(3m+24+4d_i,14)\): \(X_{\rm dir}\) has old cap fourteen, \(I_{\rm dir}\) has old cap \(18+4d_i\), and \((Y,\theta)\) each have old cap \(m+2\) and terminal pad three. Thus the two old polynomials
\[
 {\cal R}_X=\operatorname{Res}_{4,16;T}(N_B,X^\#),\qquad
 {\cal R}_I=\operatorname{Res}_{4,14;T}(N_B,I^\#)
\]
have respective caps \(32m+152,\ 26m+152+16d_i\). The terminal resultants are binary padded: specialized leading-degree drops do not change their definition.

All coefficients are in the [exact degree-432 sealed-head field](SDIRK16-SEALED-HEAD-FIELD.md). Its complete simple scalar place mod 1019 has actual normalized model determinant 274, a unit. The head moments and model coefficients are integral at this place; the polynomial normalizations of \(E^n,\widetilde B_R,B_{\rm flat}\) use exact old monic divisions and rational units at that prime. In particular \(B_{\rm flat}=\beta_\tau\mathcal L_T(E^n)/c_s\) has the already proved denominator-free form. The remaining operations preserve integrality. Thus the polynomials can be verified in the scalar residue without assuming \(a,y,T\) are rational or that they pick any particular residue. In every role the outer caps separate in the residue. The modular gcd degrees are \(180,156,204\) by \(\tau=1,a,b\), for either literal third. Each is an **upper** bound on the genuine old gcd degree, since a monic common factor of the unit-leading integral polynomials is integral, and its degree survives reduction.

### Three small graph polynomials

Let \(L(T)=(\ell,-b_0,-c)=L_0+T L_1\), \(A(T)=(A_0,A_1,A_2)\), \(F(T)=\det(L_0,L_1,A(T))=F_0+T F_1\). The first-two-component minor of \(L_0,L_1\) is \(J_m\), and \(L\times A=(-W,-V,M)\). Define
\[
 \begin{split}
 K_{\rm base}&=\operatorname{Res}_{1,2;T}(F,M)/J_m,\\
 L_e&=\operatorname{Res}_{1,2;T}(\ell,e_2),\\
 L_\tau&=\operatorname{Res}_{1,1;T}(B(\tau),c-\tau b_0),\\
 K_\Omega&=\operatorname{Res}_{2,2;T}(\Omega,J_\tau)/L_\tau .
 \end{split}
\]
All stated quotients are polynomial. Indeed at a root of the squarefree \(J_m\), \(q_0\) is a unit, \(g=q_1/q_0\) gives \(b_0=-g\ell\), and \(F\) is a scalar multiple of \(A_1-gA_0\) while \(M=\ell(A_1-gA_0)\). Even if a leading degree drops, these are binary pads one and two with the same common linear factor (or a zero row), so the numerator vanishes. At a root of the squarefree \(L_\tau\), the finite \(B(\tau)\)-root exists since its slope is a unit. There \(\ell\ne0\) by disjointness from \(J_m\), \(c-\tau b_0=0\) and \(\Omega=0\). With \(g=-b_0/\ell=\tau\),
\(\Phi(g)=-M\Omega/\ell^2=0\), so \(J_\tau=0\). This proves the second exact division.

Let \(u=\deg_a Q_\tau\), i.e. \(u=2,1,1\) by penultimate. The old caps of \(K_{\rm base},L_e,L_\tau,K_\Omega\) are \(6+3u,\ m+4,\ 4+2[\tau\ne1],\ 12\), all attained at the residue. For example \(F\) has old cap \(4+u\), \(M\) cap \(2+u\), so its raw resultant cap is \(10+3u\), less the quartic \(J_m\). The raw \((\Omega,J_\tau)\)-norm cap is \(16+2[\tau\ne1]\), less the corresponding \(L_\tau\). The prime-1019 checks certify that \(J_m,K_{\rm base},L_e,L_\tau,K_\Omega\) are squarefree, that the five factors \(H_0,J_m,K_{\rm base},L_e,K_\Omega\) are pairwise coprime, and the following center units. These are coefficient gcd checks in the residue; by monic reduction they prove the actual complex guard, not merely a separation on a projected real interval.

* \(q_0\) is a unit on \(J_m\) and \(L_e\). At the moving \(\ell=0\) center of \(L_e\), the \(T\)-derivative of \(N_B\) is a unit. The two \(L_\tau\) units are the slope of \(B(\tau)\) and \(J_m\).
* At a root of \(K_{\rm base}\), \([T:S]=[-F_0:F_1]\) is a **primitive projective center**, because \(F_0,F_1\) do not vanish together there. The two binary partial derivatives of \(N_B^h\) at this center do not vanish together. No claim that \(F_1\) alone is a unit is used: its modular gcd with \(K_{\rm base}\) really has degree one.
* On \(K_\Omega\), the leading coefficient of \(\Omega(T)\) is a unit and \(L_\tau\) is a unit. The \(H_0\) roots, the chart's explicit old scales, and the graph factors have the coprimalities reported by the replay.

### Exact old divisibility and physical-root retention

Work locally in the old parameter at a complex root of the named factor; use the padded primitive factorization of the terminal forms, with primitive roots and their valuation contributions to the resultant. A finite or reciprocal simple center of \(N_B^h\) lifts by the unit local derivative, and evaluation at a reducing primitive root contributes its full local vanishing order. All other primitive factors have nonnegative valuation, regardless of terminal degree loss.

**Forbidden old poles \(H_0^3\).** Put \(U_g^h=\ell w_0-b_0w_1,\ C_g^h=C_n(0)\ell-C_n'b_0\). At each old \(H_0\) root \(1,2,3\), the checks distinguish three simple finite roots of the cubic \(U_g^h\), none a root of \(C_g^h\); the cubic lead and its derivative resultant are units. Since \(\beta_\tau N_B=C_g^h U_g^h-2H_0J_\tau Q_\tau^h(-b_0,\ell)\), each of these centers lifts a primitive \(N_B\) root with \(U_g^h\in(H_0)\). At that root,
\[
 C_n(0)\theta+C_n'Y\equiv -(C_n')^2 U_g^h/\beta_\tau\pmod{H_0}.
\]
Thus \(Y=\omega\theta\bmod H_0\) with the same unit-slope ghost \(\omega=-C_n(0)/C_n'\) as in the published direct bank. Its earlier exact early-row and free-model third-row vanishings imply \(X^\#,I^\#\in(H_0)\) there. This is homogeneous in \((Y,\theta)\), even if \(\theta\) vanishes. Three such primitive roots prove \(H_0^3\) in each resultant. Those old parameters are forbidden.

**Forbidden moment-map poles \(J_m^6\).** At a zero of \(J_m\) with \(q_0\) a unit, use the moving center \(\ell=0\) and the ideal \(\mathfrak a=(J_m,\ell)\). Then \(b_0\in\mathfrak a\) by \(q_0 b_0+q_1\ell=J_m\), so \(N_B\in\mathfrak a^2\). The coordinates \(Y,\theta\) lie in \(\mathfrak a\), while \(B^h(Y,\theta)\in\mathfrak a^2\), \(Z^h=c\theta-b_0Y\in\mathfrak a\), and \(U_h=w_0B^h+w_1Z^h\in\mathfrak a\). In the homogenized direct rows, the divided-difference component \(L^h\) has order at least two, \(H^h\) order at least four, and \(A_1^h,A_2^h\) orders at least three and two. Hence \(X^\#\in\mathfrak a^4,I^\#\in\mathfrak a^3\). At depth \(k=v(J_m)\), Gauss content of \(N_B^h\) around this center gives \(c_N+\sum_j\rho_j\ge2k\), with \(\rho_j\) the root distance valuation capped at \(k\) and zero off-center, including at infinity. The third resultant has valuation at least \(14c_N+3\sum\rho_j\ge6k\); the early is at least \(16c_N+4\sum\rho_j\ge8k\). The exact mass-coordinate guard already excludes these physical old fibers.

**Projective all-minors ghost \(K_{\rm base}^4\).** At its primitive center \(F=0\), the first-two minor \(J_m\) makes \(A\) a regular combination of \(L_0,L_1\). There \(M\) vanishes to order at least \(k=v(K_{\rm base})\) by its homogeneous resultant definition. The two first coordinates of \(L\) cannot both be zero, so collinearity and the cross product give \(M,V,W\) all of order at least \(k\). This works also at the binary infinity center. Hence \(E^n,w_0,w_1,J_\tau\) vanish to that order. The checked binary derivative lifts a primitive \(N_B^h\) root at the same order in the appropriate chart. At that root the early row has degree five and the third degree four in the vanishing static-minor data (each \((Y,\theta)\) is linear and \(U_h\) quadratic). This pays at least \(5k,4k\) in the two old norms. The center cannot itself be physical: at a finite center all endpoint data are zero, and at infinity it is not a literal terminal. Any actual root at that old parameter has a different primitive terminal root and contributes strictly positive extra valuation to the third norm as well as the early. Thus no physical common root is erased by \(K_{\rm base}^4\).

**Zero leading/linear-pair ghost \(L_e^6\).** The \(\ell=0\) center is finite by the \(q_0\) unit. There \(e_2\) vanishes to order at least \(k=v(L_e)\); \(b_0\) is a unit since \(J_m\) is. The checked derivative lifts a primitive \(N_B\) root with \(\ell,e_2\) both of order at least \(k\). At that root \(b_0Y=-\ell^2 e_0\) and \(\theta=\ell e_2\), so both homogeneous first-clock coordinates have order at least \(2k\). Their pads therefore give valuation at least \(8k,6k\) in the two old norms. A physical root has \(\ell\ne0\) and hence is a separate reducing primitive root, again giving strict surplus in the third norm. This proves safe division by \(L_e^6\), not a numerical removal of overlapping root boxes.

**Terminal \(\Omega,J_\tau\) ghost \(K_\Omega\).** Every root of its squarefree old projection has a finite common root of \(\Omega,J_\tau\) because the \(\Omega\)-lead is a unit. There \(\ell\ne0\) by disjointness from \(J_m\), and \(B(\tau)\ne0\) by disjointness from \(L_\tau\). Thus at \(g=-b_0/\ell\ne\tau\), \(\Phi(g)=0,J_\tau=0\) give \(U_n(g)=0,E^n(g)=0\). In particular \(N_B=0\), and \(B_{\rm flat}=0\) by \(\ell\mathcal L_T(E^n)=e_2\Omega-N_B\). Also \(Z^h=gB^h\) at the center, so \(U_h=0\). Both homogeneous direct rows vanish there. This supplies one old factor. Any additional actual reducing terminal at that old parameter is distinct because actual \(\Omega\ne0\). The two finite common points give independent evaluation null vectors of each padded Sylvester matrix, so their determinants vanish to order at least two. Squarefreeness makes this the required strict surplus.

**The additional forbidden \(e^{10}\) factor when \(\tau=b\).** Here \(e\) is squarefree and coprime to all other named factors. The published direct old normalization gives
\[
 E^n\equiv-\frac{c_s}{\beta_b}\frac{\kappa}{3h}\,J_b P \pmod e,\qquad
 K_n(b)=-S_2e,\quad \kappa=[X^2]K_n,\quad P=4e\,p_X.
\]
At the \(e\)-roots the indicated scalar is a unit. The two \(T\)-quadratics \(J_b(T)\) and \(P^h(-b_0,\ell)\) have unit leading coefficients, simple roots, and no common root, all checked by exact lifted modular discriminant and resultant tests. Thus the four simple finite \(N_B\)-roots modulo this pole lift separately. At each of the two \(J_b\) roots, all \(U_n\) and \(E^n\) coefficients vanish to old order at least one, by \(K_n(b)=0\bmod e\) and the polynomial divided difference defining \(U_n\). The early homogeneous row has order at least five there and the third at least four. At the other two roots the ghost \(-b_0/\ell\) is a root of \(P\); \(\ell\ne0\) there since \(\ell=b_0=0\) would give \(J_m=0\). The reconstructed other \(y=Y/\theta\) is also a root of \(P\bmod e\), with \(\theta\) a unit at these centers. The already proved \(\tau=b\) coefficientwise \(P\)-divisibility of both direct rows modulo \(e\) supplies one more factor at each of these centers. Therefore the two old resultants have valuations at least \(5\cdot2+1\cdot2=12\) and \(4\cdot2+1\cdot2=10\), respectively. We only divide \(e^{10}\) from each; these are forbidden old poles. No extra \(e\)-factor is used in the other penultimate roles.

The named old factors are pairwise coprime. Thus the shared product
\[
 H_0^3J_m^6 K_{\rm base}^4 L_e^6 K_\Omega
 \begin{cases} e^{10},&\tau=b,\\1,&\tau=1,a\end{cases}
\]
divides both actual old norms. Its degree is \(180,156,204\) by penultimate. The scalar residue gcd has **exactly** those degrees and those monic shapes for both literal third assignments, so no additional common old multiplicity is possible over the head field. A physical frame would supply a common old root: outside these factors that is already impossible; on \(H_0,J_m,e\) it violates the chart; on a remaining graph it forces the strict surplus proved above. This excludes \(N_B=0\) in all six roles, without deciding the remaining unbalanced generic feasibility.

### Replay

Run `python -B sdirk16-affine-linked-fresh-NB-all-six.py` in this directory. The sibling [head-field verifier](sdirk16-sealed-head-field-check.py) establishes the complete scalar place and model unit. The shared replay reconstructs the bounded-degree projections, checks every center unit and projective derivative, and verifies the gcd shape in all six roles. Argument `0`, `1`, or `2` chooses the old penultimate in order (1,a,b) and still checks both literal third orders. The separate mass-rank replay above is used as a proved guard and is not rerun here. No old-parameter or terminal boxes are stored. This is a characteristic-zero exact certificate, not a characteristic-1019 RK stage bound.

## Exact exclusion of the regular affine linked zero-mask fresh-terminal chart

**Scope.** In the same width-sixteen regular affine linked zero-mask fixed-head chart, there is no actual chronology \(y,z,i,d,\tau,T\) with fresh \(y,z,T\) and \((i,d,\tau)\) a permutation of the literal old labels \((1,a,b)\), \(b=2a-1\). The proof uses the paid quadratic endpoint and the literal direct rows, not a different head, endpoint assignment, or clock order. It does not assume \(N_B\ne0\), a nonzero response or remainder slope, or distinct roots of the endpoint. It therefore includes repeated endpoints in all six roles. Other masks, head or ingress types, and the unrestricted stage count are separate.

### Same-root projections

Keep \(E=E^n=e_2Y^2+e_1Y+e_0\) and the actual early and third rows of the direct bank. Use \(Q_\tau=Q/(Y-\tau)\) and \(\beta_\tau=D_o,D_oS_2,S_2\) at \(\tau=1,a,b\), respectively. The third always uses the actual \(i\) in both primitive evaluations and in \(R_T(i)\), with the terminal model taken at the fresh \(T\). For \(F=P\) or \(\widetilde B_R\), write
\[
 L_F^h=F_1B+F_2(YB+Z),\qquad
 H_F^h=\iota YB+\widetilde U_F^h(Z,B)+(Z-(Y+2)B)F(Y),
\]
where the pairs \((\iota,\widetilde U_F)\) are \((4e,4eU_X)\) and \((0,\widetilde U_R)\). The actual early comparisons are \(X=L_X^hU_h-B_{\rm flat}H_X^h=0\) and the same equation for \(R\). Therefore \(C_\times=L_X^hH_R^h-H_X^hL_R^h=0\), since the paid \(B_{\rm flat}\ne0\). No \(L_F^h\) pivot is required. Keep the true \(I=I_{\rm dir}\) at the actual \(i\).

If \(i=b\), divide \(I,C_\times\) by \(e\) coefficientwise before projecting. To see these exact divisions, let \(\kappa=[X^2]K_n\). Modulo the squarefree \(e\), the previous old reduction gives \(K_n=\kappa(X-b)(X-b/3)\), \(f_n=\kappa(X-b)P/(3h)\). From the raw old interpolation \(-D_oR_T(b)Q_b\), its quotient \(-D_oR_T(b)K_n/(X-b)\), and \(C_nK_n+c_s f_n=2H_0Q\), the normalized \(R\) model pair is
\[
 (\widetilde B_R,\widetilde U_R)=\rho(P,-3h(X-b/3)),\qquad
 \rho=\frac{D_o\kappa R_T(b)}{(a-1)^2h}.
\]
It is proportional to the normalized \(X\) pair because \(4e=0\) and \(P_0=hb\). Thus \(C_\times\) vanishes identically modulo \(e\). At \(i=b\) the literal primitive readings are \(f_n(b)=0,\ g_1=\mu(XK_n)(b)=-\kappa b^4/36,\ g_2=\mu f_n(b)=-g_1\): integrate \(XK_n\), and use \(JK_n(b)=0\) in \(J^2K_n(b)=bJK_n(b)-J(XK_n)(b)\). Exact reduction gives
\[
             D_o\kappa^2b^4+36(a-1)^2hH_0\equiv0\pmod e .
\]
Hence \(\rho g_1=H_0R_T(b)\), \(\rho g_2=-H_0R_T(b)\), making both \(A_j\) identically zero modulo \(e\). This proves the \(I/e\) division. None of these divisions uses a unit \(R_T(b)\).

For \(F,G\) of \(Y\)-pad at most four put
\[
 \mathcal W(F,G)=\det\nolimits_{1,Y,\dots,Y^4}(E,YE,Y^2E,F,G).
\]
The projected rows are \(N_X=\operatorname{Res}_{2,4;Y}(E,X)/D_{\rm old}\), \(N_I=\operatorname{Res}_{2,3;Y}(E,I)/D_{\rm old}\), \(W_{XI}=\mathcal W(X,I)/D_{\rm old}\), \(W_{XC}=\mathcal W(X,C_\times)/D_{\rm old}\), using the stated normalized rows if \(i=b\). Here \(D_{\rm old}=H_0\) except at \(\tau=b\), where \(D_{\rm old}=H_0e^2\); the extra division is proved below. Each is necessary at the same actual \(T\): the same physical \(Y=y\) nulls its rows. The earlier moving \(C_n\)-ghost \(\omega=-C_n(0)/C_n'\) kills \(E,X,I\bmod H_0\), and the two exact relations \(L_F^h-C'H_F^h=0\bmod H_0\) there also kill \(C_\times\). For the \(R\) relation use the removable old interpolation and \(\widetilde B_R=C\widetilde U_R-(2H_0e/D_o)F_R\), first with free second argument then homogenize. These divisions hold before terminal substitution; \(e\) is coprime to \(H_0\).

The fixed \((Y,T)\) pads of \(E,X,I,C_\times\) are \((2,2),(4,4),(3,5),(4,4)\). For the last, the apparent extra term \(Z-(Y+2)B\) multiplies \(B(F_1G-G_1F)+(YB+Z)(F_2G-G_2F)\), which has degree at most two in \(Y\) since its potential cubic terms cancel. The old caps are \(m,14,18+4\deg_a i,13\), with \(m=9,7,10\) for \(\tau=1,a,b\); subtract three from the \(I,C_\times\) caps only at \(i=b\). The \(T\)-pads of the four projected rows above are \(16,16,15,14\), respectively. Their three padded outer resultants are
\[
 \mathcal R_1=\operatorname{Res}_T(N_X,W_{XC}),\quad
 \mathcal R_2=\operatorname{Res}_T(N_X,W_{XI}),\quad
 \mathcal R_3=\operatorname{Res}_T(N_X,N_I).
\]

### Exact old factors and retention of an extra physical terminal

Use the two old graphs \(K_{\rm base},K_\Omega\) and \(L_\tau,J_m\) from the preceding section. Add
\[
                    K_f=\operatorname{Res}_{2,3;T}(\Omega,f_n^h(-b_0,\ell))/J_m^3
\]
with \(f_n\) padded to three. At each \(J_m\)-root the checked \(q_0\)-unit gives \(q_0b_0+q_1\ell=J_m\); in the local ideal \((t,\ell)\), \(\Omega\) has order at least one and the homogeneous cubic \(f_n^h(-b_0,\ell)\) at least three. This proves the exact division. The small graph caps are \(\deg K_{\rm base}=12,9,9\), \(\deg L_\tau=4,6,6\) for \(\tau=1,a,b\); \(\deg K_\Omega=12,\ \deg K_f=18\) in every case. The exact checks give the declared degrees, squarefreeness, and coprimalities.

We use the padded local resultant bound: if the two forms lie in local powers \(r_j,s_j\) of \((t,T-T_j)\) at distinct residue centres (using reciprocal coordinate at infinity), their resultant has order at least \(\sum r_js_j\), provided the pads are at least \(\sum r_j,\sum s_j\). Indeed primitive binary linear factors at a centre with distances truncated at 1 contribute pairwise at least the product of the two distances. The sum of the truncated distances plus the content valuation is at least the local ideal order by Gauss valuation. The resultant content pays the two resulting losses by the pad inequalities. Distinct centres use disjoint pairs. In particular a further distinct common point adds one to the bound.

At the projective \(K_{\rm base}\)-centre all static minors vanish as before. So \(E,X,I\) have local order at least one, and the orders of \((N_X,N_I,W_{XI},W_{XC})\) are at least \((6,5,5,4)\) by the homogeneous determinant row counts. The outer orders are at least \((24,30,30)\). An actual finite terminal is a different centre because its \(e_2\) is nonzero; it adds a strict surplus above common order \(24\).

Both \(\Omega\)-graph terminals are finite since the leading \(\Omega_2=-J_m\) is a unit. Use \(g=-b_0/\ell\) there, with \(\ell\ne0,\ g\ne\tau\) by the same \(J_m,L_\tau\) guards as above. Here \(Z=gB\), \(\Phi(g)=0\), and the exact static identity gives
\[
  (g-\tau)U_n(g)=K_n(g)J_\tau,\qquad
  \beta_\tau(g-\tau)E(g)=-c_s f_n(g)J_\tau .
\]
At \(K_\Omega\) use \(J_\tau=0\), and at \(K_f\) use \(f_n(g)=0\); either makes \(E(g)=0\) and \(B_{\rm flat}=0\) at the terminal centre. The latter follows from \(\ell\mathcal L_T(E)=e_2\Omega-\operatorname{Res}(E,B)\). At the simple moving \(E\)-root reducing to \(g\), \(B,Z\) vanish to order at least one, so \(X,C_\times\) have order at least two and \(I\) at least one. At \(K_f\) the \(e_2,E'(g)\) units give two finite simple \(E\)-roots; the other root need not pay anything. Thus \(N_X,N_I,W_{XI},W_{XC}\) have orders at least \(2,1,1,2\). At \(K_\Omega\), \(E=C_nU_n/\beta_\tau\) at the centre and \(e_2,C_n(g)\) are units, so its two roots are also finite and distinct. At the other moving root \(X,I\) each have order at least one since \(U_h=0=B_{\rm flat}\) in its residue. Hence the four orders are at least \(3,2,2,2\). The wedge estimates use alternating evaluations in the two roots, with unit conversion from the remainder determinant. \(H_0,e\) are units in these local estimates. The common old orders are at least \(2,6\) on \(K_f,K_\Omega\), respectively. The physical \(\Omega\ne0\) makes its terminal different from either ghost, so an extra physical common root raises these bounds strictly in all the outer determinants.

### The forbidden old e fibres

For \(\tau\ne b,\ i\ne b\) there is a common \(e^4\) factor. Over each \(e\)-root the exact guards give four distinct finite \(T\)-roots of \(\operatorname{Res}_{2,2;Y}(P,E)\). At each choose a finite common \(y\) (\(h\ne0\)); \(C_n(y),K_n(\tau),B(y),Z-yB(y)\) are units. Since \(P(y)=0\), \(f_n(y)=0\); the identity
\[
 (y-\tau)\beta_\tau E(y)=-c_sJ_\tau f_n(y)-K_n(\tau)C_n(y)\Phi(y)
\]
gives \(\Phi(y)=0\). Thus \(z=Z/B\) gives \(\Phi(X)=-M(X-y)(X-z)\). Put \(\eta=M(\tau-y)\). The polynomial divided difference yields \(U_n(z)=\eta K_n(z)\) without dividing by \(z-\tau\); hence \(E(z)=-\eta c_s f_n(z)/\beta_\tau\). Now \(B_{\rm flat}=(\beta_\tau/c_s)B(y)E[y,z]\), \(L_X^h=B(y)P[y,z]\) and \(H_X^h=-3h B(y)(z-b/3)\). The exact \(f_n,K_n\) formulas above make
\[
 (z-y)X=B(y)^2\{P(z)U_n(z)+3h(z-b/3)(\beta_\tau/c_s)E(z)\}=0 .
\]
Thus \(X=0\); also \(I=0\) from \(P(y)=0,\ \widetilde B_R=\rho P,\ e=0\), and \(C_\times=0\) by the earlier proportional models. All four terminal projections vanish at each of those four distinct points, supplying four independent nulls in each outer determinant. This earns \(e^4\) for \(\tau\ne b,\ i\ne b\). It is not used after the \(i=b\) divisions, and needs no physical restoration since \(e\ne0\) in the regular chart.

For \(\tau=b\) use instead the exact old normalization \(K_n(b)=-S_2e\), which gives, modulo \(e\),
\[
 U_n=J_b\kappa(Y-b/3),\qquad
 E=-\frac{c_sJ_b\kappa}{3hS_2}P,\qquad
 B_{\rm flat}=-\frac{J_b\kappa}{3h}\mathcal L_T(P),\qquad
 U_h=J_b\kappa(Z-(b/3)B).
\]
Then \(L_X^h\equiv\mathcal L_T(P)\) and \(H_X^h\equiv-3h(Z-(b/3)B)\bmod P\), so \(P\mid X\). The already proved old-model congruence gives \(P\mid I\) at either literal third, and \(C_\times\equiv0\bmod e\). Modulo each root of the squarefree \(e\), all rows of each padded first-clock determinant are thus multiples of the quadratic \(P\), whose leading coefficient is a unit. This is reduced rank loss at least two over the old residue field with \(T\) still variable, proving coefficientwise divisibility by \(e^2\) in all four inner rows.

Over each \(e\)-root the leading and discriminant tests give two distinct simple finite \(J_b(T)\)-centres. There the raw \(E,X,I\) lie in the local ideal \((t,T-\eta)\); the raw \(C_\times\) does also since it is already in \((e)\). The four raw inner orders are at least \((6,5,5,5)\). The exact \(e^2\)-division lowers total local order by at most two, and \(H_0\) is a unit. The normalized orders \((4,3,3,3)\) at both distinct centres give common outer order \(2\cdot4\cdot3=24\) by the two-centre estimate with the fixed pads. Thus \(e^{24}\) is the forbidden old factor for either literal third at penultimate \(b\), not the \(e^4\) from the other penultimates. No physical terminal at any \(e\)-root must be restored.

### Exact capped certificate

Run [the common paired-row replay](sdirk16-affine-linked-fresh-exact-gcd.py) with \(\texttt{python -B}\). The default is \((\tau,i)=(1,a)\). Use \(\texttt{--third-b}\) for \((1,b)\), \(\texttt{--penultimate-a}\) with or without \(\texttt{--third-b}\) for \((a,b)\) or \((a,1)\), and \(\texttt{--penultimate-b}\) with or without \(\texttt{--third-a}\) for \((b,a)\) or \((b,1)\). Flag \(\texttt{--guards}\) omits the outer interpolation. The same complete simple \(1019\) place of the tracked sealed head and model determinant \(274\) is used in all six. The named small graph and \(e\) tests are exact field polynomial coprimalities, with terminal infinity checked; a characteristic-zero bad point would have integral old coordinate and reducing primitive projective terminal coordinates. They certify the stated centre units, not good reduction of an unknown physical frame. All old polynomial divisions have unit-leading divisors at this place. The modular outer determinants are computed from their coefficient caps by exact interpolation (using a quadratic extension only to cross the characteristic), not by a root grid. The last always has its full old cap and unit leading coefficient.

\[
\begin{array}{c|r|r|r|r}
(\tau,i) & \text{outer caps} & \text{residue degrees} & \text{residue leaders} & \text{gcd degree}\\ \hline
(1,a)&1580,1782,1968&1568,1772,1968&662,625,1&408\\
(1,b)&1532,1734,1872&1520,1724,1872&413,686,345&396\\
(a,1)&1372,1502,1616&1360,1492,1616&403,676,372&336\\
(a,b)&1324,1518,1648&1312,1508,1648&333,454,893&324\\
(b,1)&1504,1640,1760&1492,1630,1760&570,635,29&396\\
(b,a)&1504,1704,1888&1492,1694,1888&570,791,747&396
\end{array}
\]

The exact modular gcd is the monic form of \(K_{\rm base}^{24}K_\Omega^6K_f^2\) times the earned \(e\) factor (power \(24\) at \(\tau=b\), power \(4\) if \(\tau,i\ne b\), and no factor if \(i=b\)). The three quotients have unit gcd. The same factor was earned above in characteristic zero. Conversely a monic common old factor of the actual three determinants divides the full-cap unit-leading last determinant, so is integral and retains its degree on reduction. This proves equality of the characteristic-zero gcd with the stated analytic factor. An actual old coordinate must be one of its roots, but \(e\) is forbidden and each graph root would owe the extra strict common multiplicity just proved. Thus all six literal roles are excluded. No conclusion depends on a bare modular saturation or on a chosen affine remainder.


## Completion of the fixed-head nonzero-mean chart without a short mean kernel

**Exact scope.** There is no real strict SDIRK tableau of ordinary order ten in the specified width-sixteen fixed-head causal physical six-site chart with \(M\mathbf g\ne0\) and trivial mean kernel on the length-three zero-model space. Keep the same fixed protected seven-row head, size-five feed and redirects, protected weighted adjoint and causal identification, three distinct old labels and six distinct live groups with nonzero pooled masses and shares. This is not a classification of arbitrary width-sixteen tableaux: zero grouped defect mean, a paid short mean kernel, and other heads, grouping or chronology hypotheses are not covered. The unrestricted real interval remains **15–17**.

The [two-family reduction](SDIRK16-NONZERO-MEAN-NO-EARLY-KERNEL.md#why-only-two-old-families-need-checking) pays \(g_2\ne0\) and gives complementary \(t=0,\ b=4-a\) or affine \(b=2a-1\). The [complementary inventory](#completion-of-the-complementary-fixed-head-chart) already closes the first family. In the affine family \(a=5/3\) belongs to that same complementary case: its correction vanishes and the actual old strict tap is zero. The established [two-new-start ingress](#consequence-both-initial-live-labels-are-non-old) makes \(y,z\) both non-old without using the endpoints, masks or connecting tap. There are only three non-old live labels. Thus if \(T\) is non-old, it is the third and all of \(i,d,\tau\) are old. The paid old-null mean rank also permits at most one mask: at two masked old labels the two mean coordinates would be constrained by the same scalar kernel coefficient, contrary to the arbitrary old-null means supplied by the paid rank.

The affine old \(D_o,S_2\) are units by the [actual affine old reduction](SDIRK16-AFFINE-OLD-PAIR.md#the-same-paid-clock-model) and the paid \(g_2\ne0\). The [zero-primitive-scale exclusion](#affine-zero-primitive-scale-with-two-non-old-starts) treats \(\gamma=0\) without endpoint, mask or tap restrictions. If \(K(b)=0\), the [old-terminal missing-defect proof](#old-terminal-in-the-affine-missing-old-defect-chart) treats every permitted mask and both taps; at fresh terminal use the two mask prohibitions below first, then the [fresh-terminal missing-defect proof](#fresh-terminal-in-the-affine-missing-old-defect-chart) for zero masks and either tap. This leaves regular affine \(\gamma K(1)K(a)K(b)\ne0,\ a\ne5/3\).

| Actual endpoints | Mask and tap inventory | Closing proof in the regular affine family |
| --- | --- | --- |
| \(T\) old, either type of \(\tau\) | Sole mask at \(T\) | [Terminal-mask proof, old penultimate](SDIRK16-MASKED-ONE-TWO-NEW-STARTS.md#the-regular-terminal-one-sole-mask-role-with-penultimate-a) and [non-old penultimate](SDIRK16-MASKED-ONE-TWO-NEW-STARTS.md#the-remaining-regular-side-terminal-third-1-role-is-empty), with the successive literal roles in each section. The old-terminal zero-tap proof below also allows this mask. |
| \(T,\tau\) old | Sole mask at \(\tau\), either tap | [Old penultimate mask after two non-old starts](SDIRK16-OLD-TERMINAL-OFF-MASK.md#old-penultimate-mask-after-two-non-old-first-labels). |
| \(T\) old, either type of \(\tau\) | Sole mask off both endpoints, either tap | [Old-terminal off-endpoint mask](SDIRK16-OLD-TERMINAL-OFF-MASK.md#old-terminal-with-the-single-mask-off-both-endpoints). |
| \(T\) old, either type of \(\tau\) | Zero masks, zero connecting tap | [Affine old-terminal zero-tap proof](SDIRK16-OLD-TERMINAL-OFF-MASK.md#affine-sdirk10-an-old-terminal-cannot-have-zero-second-strict-coefficient); its actual third is unmasked. |
| \(T\) old | Zero masks, linked tap | All six [old-penultimate roles](SDIRK16-OLD-TERMINAL-OFF-MASK.md#the-remaining-regular-linked-affine-zero-mask-roles-with-old-penultimate) and all six [non-old-penultimate roles](SDIRK16-OLD-TERMINAL-OFF-MASK.md#terminal-1-actual-third-b-non-old-penultimate), continuing through [both terminal-\(b\) orders](SDIRK16-OLD-TERMINAL-OFF-MASK.md#both-terminal-b-orders-with-a-non-old-penultimate). |
| \(T\) non-old, \(\tau\) necessarily old | Sole mask off or at \(\tau\), either tap | [Off-\(\tau\) mask](SDIRK16-OLD-TERMINAL-OFF-MASK.md#non-old-terminal-old-penultimate-mask-off-the-endpoints) and [mask at \(\tau\)](SDIRK16-OLD-TERMINAL-OFF-MASK.md#non-old-terminal-sole-mask-at-the-old-penultimate), both independent of \(\gamma,K(b)\) exceptions. |
| \(T\) non-old, \(\tau\) old | Zero masks, zero connecting tap | [Regular affine fresh-terminal zero-tap proof](SDIRK16-OLD-TERMINAL-OFF-MASK.md#affine-zero-second-tap-with-a-non-old-terminal) and its [zero-tap inventory](SDIRK16-OLD-TERMINAL-OFF-MASK.md#complete-the-fresh-terminal-zero-tap-chart). |
| \(T\) non-old, \(\tau\) old | Zero masks, linked tap | The [six literal coupled-gcd roles](#exact-exclusion-of-the-regular-affine-linked-zero-mask-fresh-terminal-chart) above. |

The last row uses [one replay](sdirk16-affine-linked-fresh-exact-gcd.py): default and \(\texttt{--third-b}\) at \(\tau=1\); \(\texttt{--penultimate-a}\) with/without \(\texttt{--third-b}\) at \(\tau=a\); \(\texttt{--penultimate-b}\) with/without \(\texttt{--third-a}\) at \(\tau=b\). These are the actual six orders of the three old labels in the three remaining slots, not stages permuted after a projection. Together the rows close exactly the stated fixed-head chart in both old families; they do not give an unrestricted width-sixteen exclusion.
