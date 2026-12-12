# A first-three proper debut cannot coalesce with the fourth

Use the normalized real width-twenty DIRK14 seven-pair
chart and repeated-root residue at nineteen of the
[fourth/fifth collision result](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-quadratic-double-fourth-fifth/README.md).
Let one lift of the double residue root be an actual
first-three proper debut \(s\), and let the other be
the actual fourth proper debut \(d\).
**This placement is impossible.** The theorem covers
the two-live and three-live first-three cases, both
types of a completed pair, and all fourth valuations.
It leaves two lifts among the first three, other residues,
and other rank charts outside its scope. No Galois group
condition or unrestricted stage-count conclusion is made.

## 1. Compare the fourth to the matched early row

Put \(\epsilon=d-s\) and \(\zeta=(h_d-h_s)/\epsilon\).
The exact gap is nonzero with positive valuation.
Write \(O(\epsilon^j)\) for \(\epsilon^j\) times the
valuation ring. The first-three Hermite nodes and
the unmatched fifth node \(e\) have unit values
and mutually unit differences. The genuine fifth
equations are those of the parent. In every determinant
involving both \(s,d\), subtract the actual \(s\) row
from \(d\) and divide by \(\epsilon\) before taking
any residue. The fourth head part is therefore
\[
 \zeta(1,d,d^2)
       + h_s\,\frac{(1,d,d^2)-(1,s,s^2)}{\epsilon}.
\tag{1}
\]
Its tail entries reduce to \(v'(s)\) and the derivative
of the appropriate primitive, not its value at \(s\).
For the two scalar probes the derivative is zero.
For the full marks it is \(-h_s,-sh_s\).
In the latter case interpolate on zero, the first three,
and \(e\), then correct at \(d\) by the exact divided
difference as in the parent formula. The reduced
interpolant has derivative \(-\zeta\) at \(s\).
The pair-diagonal and rank equations are inherited
with the same physical fifth role; if the completed
pair precedes the fifth there is still only one true
extra tap. The first-four feedback cofactor also
includes the differenced row (1), so both terms of
its equation are divided by the same \(\epsilon\).
This uses exact column identities, not a change of
the physical stage order.

## 2. Three live first heads: fourth pivots

Normalize the first three heads to have integral values
and at least one unit. Write \(\chi=\psi-d\phi\),
and put
\[
 F_\epsilon=\phi(d)/\epsilon,\quad
 L_\epsilon=\chi(d)/\epsilon,\quad
 I_\epsilon=\mathcal J\chi(d)/\epsilon,\quad
 p_\epsilon=(p_0(d)+h_s)/\epsilon.
\]
These divide actual zeros or known Hermite values.
The scaled fourth equations are
\[
 \delta_d F_\epsilon=(\mathcal J\phi(d)-h_s)/\epsilon-\zeta,\quad
 \delta_dL_\epsilon=I_\epsilon,\quad
 \delta_d(p_\epsilon+\zeta)=\mathcal Jp_0(d)/\epsilon .
\tag{2}
\]
Eliminate \(\delta_d\) from the first and third:
the resulting quadratic in \(\zeta\) is monic up to
sign. All coefficients are integral, so \(\zeta\)
is integral without a premise on \(\delta_d\).
The identities at \(s\) needed here are
\(\phi(s)=\psi(s)=0,\ \mathcal J\phi(s)=h_s,\ 
\mathcal J\psi(s)=s h_s,\ p_0(s)=-h_s,\ \mathcal Jp_0(s)=0\).

Let \(f,l\) be the linear first-head coefficient rows
of \(\phi'(s)\) and \((\psi-s\phi)'(s)\), and let \(j_s\)
select the matched head. If \(L_\epsilon\) is a nonunit
and \(\delta_d\) is integral, (2) gives
\(\bar L_\epsilon=0,\ \bar h_s=0\). The residue head
line is \(\ker(l,j_s)\). The replay finds this line
one-dimensional, \(\bar F_\epsilon\ne0\), and
\(p_1=\bar p_0'(s)\ne0\) there under a fixed unit scaling.
Thus the quadratic gives \(\bar\zeta=0\) or \(-p_1\).
Use the actual integral ratios
\[
 k=\psi(d)/\phi(d),\qquad Y_*=(p_\epsilon+\zeta)/F_\epsilon .
\]
Their residues are \(s,(p_1+\bar\zeta)/\bar F_\epsilon\).

If \(\delta_d\) has negative valuation, its first two
equations give the residue head line \(\ker(f,l)\),
and its third gives \(\bar\zeta=-\bar p_0'(s)\).
Again the line is one-dimensional. The value
\(U=(\mathcal J\phi(d)-h_s)/\epsilon-\zeta\) has a
nonzero residue \(-\bar\zeta\). Use the same ratios
as
\[
 k=\frac{(\mathcal J\psi(d)-s h_s)/\epsilon-h_s-d\zeta}{U},
 \qquad
 Y_*=\frac{\mathcal Jp_0(d)/\epsilon}{U}.
\]
These are integral and do not invert a residue zero
of \(F_\epsilon\). Their residues are \(s+\bar h_s/\bar\zeta\)
and \(\bar h_s/\bar\zeta\). The pivot multipliers for the
fifth are \(x-k,Y_*\), from \(\Xi=\psi-k\phi,\ 
m=p_0-Y_*\phi\). With a completion use the cleared
pair parameters \((1,k)\) and the physical
difference giving diagonal \(Y_*\). The two singular
points and one pole point per role are excluded by the
confluent fifth scalar/mark banks of §1. This is a
unit gcd in the unscaled fifth head, including both
completion types; the linear scalar equations and
polynomial marks suffice even if a fifth diagonal
has a pole.

## 3. Three live first heads: regular fourth

With \(L_\epsilon\) a unit normalize \(L_\epsilon=1\).
Let \(f_i=[\epsilon^i]\phi(s+\epsilon)\),
\(p_i=[\epsilon^i]p_0(s+\epsilon)\), and
\(\rho_i=[\epsilon^i](\psi-s\phi)(s+\epsilon)\),
where coefficients mean the finite Taylor coefficients
at the actual \(s\) (not differentiation of the heads).
The genuine relation \(\chi(d)/\epsilon=1\) and
coefficientwise primitive integration give
\[
 \begin{aligned}
 I_\epsilon&=-h_s+\epsilon/2-\rho_2\epsilon^2/6+O(\epsilon^3),\\
 \zeta&=h_s F_\epsilon+
                  \epsilon^2(\rho_2 f_1-f_2)/6+O(\epsilon^3),\\
 Y_\epsilon&=p_\epsilon+\zeta,\qquad
 I_\epsilon Y_\epsilon=\mathcal Jp_0(d)/\epsilon .
 \end{aligned}
\tag{3}
\]
The Taylor denominators are units at 19.
Use \(\Xi=\phi-F_\epsilon\chi,\ m=p_0-Y_\epsilon\chi\),
with \(w(x)=1-F_\epsilon(x-d)\) and marked correction
\(Y_\epsilon(x-d)\). When a pair completes its cleared
parameters are \(F_\epsilon,dF_\epsilon+1\); multiplying
the mark by the pair-clock difference and taking the
earlier/later physical output difference works exactly
as in the parent.

The last identity of (3) is
\[
               h_s(1-Y_\epsilon)+O(\epsilon h_s)
                                     +O(\epsilon^2)=0 .
\tag{4}
\]
If \(v(h_s)<2v(\epsilon)\), divide by the actual nonzero
\(h_s\) to get \(\overline{Y_\epsilon}=1\). Impose that
equation in the confluent fifth bank, using (1) and
\(\bar\zeta=\bar h_s\,\bar f_1\).
The two homogeneous scalar fifth eliminations exclude it.
In particular no reduction proof simply cancels a
potentially zero \(\bar h_s\) from the leading fourth equation.

Otherwise write \(h_s=\epsilon^2 U\). Both \(U\) and
\(Z_*=\zeta/\epsilon^2\) are integral by (3). Divide the
last identity of (3) by \(\epsilon^2\) before reducing:
\[
 \bar U(1-\bar p_1)+(\bar p_2-\bar\rho_2\bar p_1)/6=0,\qquad
 \bar Z_*=\bar U\bar f_1+(\bar\rho_2\bar f_1-\bar f_2)/6 .
\tag{5}
\]
The scalar, marked, and rank banks have the following
two exhaustive forms in this subcase. Name the other
early heads \(h_a,h_b\), with \(h_a\) a unit after
possible interchange. Both are nonzero in the actual
all-live branch.

### A second head not as small as \(\epsilon^2\)

If \(v(h_b)<2v(\epsilon)\), in the first scalar
determinant the coefficient of the fifth head divided
by \(h_a h_b\) has a unit residue. It is the term
using rows \(a,b,e\) in the head block, with the
tail determinant of \(s\) and the difference row
at \(d\). The replay earns \(v'(s)\mathcal JP(s)\ne0\)
in residue; distinct clock differences are units.
All other terms divided by \(h_a h_b\) have positive
valuation. The constant term divided by \(h_a h_b\)
is in \(O(\epsilon^2)\), as it needs one further
head from \(s,d\). Hence \(h_e/\epsilon^2\) is integral.
This argument does not require \(h_b\) itself a unit.

For each three-column head determinant or first-four
cofactor divide by \(\epsilon^2h_a h_b\). The reduced
head block uses \(a,b\) and one of \(s,d,e\); normalized
heads on \(a,b\) are 1 in that term. Terms missing
\(a\) or \(b\) disappear by the strict inequality
on \(v(h_b)\). The \(\epsilon^2\)-scaled low heads are
\(U,Z_*,h_e/\epsilon^2\), with (1) for the \(d\) row.
For a completion the first-four two-head rank minor,
divided by \(h_a h_b\) rather than by \(\epsilon^2 h_a h_b\),
also gives \((F a-\Gamma)(F b-\Gamma)=0\) in residue,
where \(F=\bar F_\epsilon,\ \Gamma=sF+1\).
The same nonzero tail determinant justifies this.
The first-five scalar equations, normalized first-four
feedback, full marks, and (5) now give the two small
banks in the replay. The leading first scalar
coefficient is a nonzero constant after the indicated
division, so its elimination is legitimate.

### A single head above the \(\epsilon^2\) scale

If \(h_b=\epsilon^2 B\) with \(B\) integral, the only
unit first head is \(h_a\). The normalization fixes its
residue; \(F=1/(a-s)\) is a unit. The replay verifies
\(1-\bar p_1\ne0\), so (5) fixes \(\bar U\) and
\(\bar Z_*\) in this residue case. To show \(h_e/\epsilon^2\)
integral without assuming its size, divide each exact
scalar line's coefficient by \(\epsilon^2 h_a\) and
constant by \(\epsilon^4 h_a\).
The coefficient and constant are integral, by the head
patterns using \(a\) and one or two low rows respectively.
A pole of \(h_e/\epsilon^2\) would force the two
reduced scalar slopes to vanish in the variable \(\bar B\).
Their unit gcd excludes that pole.

The scalar \(\Xi\) is now \(O(\epsilon^2)\) coefficientwise,
including its primitive at \(e\). To see the correct
normalization, write
\(\Xi(x)=\sum_i h_i w(a_i) f^{\rm H}_i(x)\)
in the first-three Hermite basis. Its zero at \(d\),
divided by \(\epsilon\), expresses \(w(a)/\epsilon^2\)
in terms of the two low heads:
\[
 \frac{w(a)}{\epsilon^2}
 =-\frac{U w(s) f^{\rm H}_s(d)/\epsilon
             +B w(b)f^{\rm H}_b(d)/\epsilon}
             {h_a f^{\rm H}_a(d)/\epsilon}.
\tag{6}
\]
The denominator has residue \(F\), a unit.
Use this finite scalar and primitive in the
\(\epsilon^{-2}\)-normalized fifth diagonal equation.
Divide each full-mark determinant and feedback
cofactor by \(\epsilon^4 h_a\); the surviving terms
use the \(a\) row and two low rows. Thus the exact
feedback identity is divided by \(\epsilon^6 h_a\).
For a completion, every weighted head in its true
rank-three bank is now \(O(\epsilon^2)\), including
\(h_a(F_\epsilon a-\Gamma_\epsilon)\) by (6).
Divide each of those two head columns by \(\epsilon^2\)
after differencing the coalescing pair. Both masks
are covered, and the surviving rank minors, the two
marks, scaled scalar equations, and scaled feedback
exclude all finite \(B,h_e/\epsilon^2\).
There is no division by a possibly vanishing residue
of a scalar linear equation; the tests use both slopes.

## 4. One dead first head

Normalize the lower-valuation live head to \(1\)
and the other to \(z\); thus \(z\ne0\) is actual and
integral, but need not be a unit. Keep the parent
early-dead \(D,N,X\) with
\(D h_d=zN,\ D\delta_d=X\).

If \(s\) is one of the live labels, both scalar
polynomials vanish at \(s\). Therefore
\(D_\epsilon=D/\epsilon,\ X_\epsilon=X/\epsilon\)
are integral coefficient polynomials. For the
fourth head difference use
\[
 Z_\epsilon=\frac{zN-Dh_s}{\epsilon^2}.
\]
It is integral since
\(zN-Dh_s=\phi(d)(z\mathcal J\psi(d)-h_s V)
          -\psi(d)(z\mathcal J\phi(d)-h_s U)\)
and both parent primitive differences vanish at \(s\).
The exact fourth residual is
\[
 X_\epsilon(p_\epsilon D_\epsilon+Z_\epsilon)
          -(\mathcal Jp_0(d)/\epsilon)D_\epsilon^2=0 .
\tag{7}
\]
In the fifth scalar equations multiply the \(d\) row
by \(D_\epsilon\), subtract \(D_\epsilon\) times the
\(s\) row and divide by \(\epsilon\). Use \(Z_\epsilon\)
for \(D_\epsilon\zeta\) in (1).
If \(h_s=1\), the constant determinant term carries
\(z\) and the fifth-head term need not; their cross
product can be divided by \(z\).
If \(h_s=z\), the constant term carries \(z^2\) and
the fifth-head term \(z\), so divide by \(z^3\).
These are polynomial factors by head-column
selection, cancelled before reduction using the actual
\(z\ne0\). There is no division by \(D_\epsilon\).
The reduced scalar cross-product and (7) have unit
gcd in every such role.

If \(s\) is the dead label, its true two-live cut says
\(\mathcal J\phi(s)=\mathcal J\psi(s)=0\) in addition
to \(\phi(s)=\psi(s)=0\).
Set \(f_i=[\epsilon^i]\phi(s+\epsilon)\) and
\(g_i=[\epsilon^i]\psi(s+\epsilon)\).
Then \(N/\epsilon^4\) is integral with residue
\(N_4=(f_2g_1-f_1g_2)/6\); the lower terms cancel
by the two primitive zeros. Its residue is a unit
in every tested role. We have
\[
 D_\epsilon\zeta=\epsilon^2 z(N/\epsilon^4).
\tag{8}
\]
As above use the \(D_\epsilon\)-scaled difference
row, whose head is exactly \(\epsilon^2 z
(N/\epsilon^4)(1,d,d^2)\), since \(h_s=0\).
In each scalar determinant the term multiplying
the fifth head carries \(z\), and the constant
has to use the head at \(d\) and both live initial
heads, hence carries \(\epsilon^2 z^2\).
Eliminate that head and cancel the exact common
factor \(\epsilon^2 z^3\) **in characteristic zero**.
The coefficients after this cancellation are
integral even if \(\bar z=0\); no division is
performed in residue. The reduced cross-product
is a unit times \(\overline{D_\epsilon}\).
Indeed its leading head terms use either the two
live rows and the fifth row or the two live rows
and the \(d\) row. The unit factors, apart from
the distinct-label Vandermondes, are
\[
 N_4\,v(s)v'(s)\!
      \left[\mathcal JP(s)\mathcal J(xP)(e)
                       -\mathcal J(xP)(s)\mathcal JP(e)\right],
\]
verified for all the roles. Thus \(\overline{D_\epsilon}=0\).

The reduced \(D_\epsilon\) is a linear polynomial
in \(z\) with unit slope and a nonzero root.
At that root \(U/z\), \(\phi'(s)\), and \(p_0'(s)\)
have nonzero residues. Eliminate the fourth diagonal
between the \(U/z\) scalar equation and the marked
equation after division by \(\epsilon\). The resulting
quadratic in \(\zeta\) has unit leading coefficient,
so \(\zeta\) is integral. It reduces to a unit times
\(\zeta(\zeta+p_0'(s))\).
The genuine fifth scalar cross-product now using
the unscaled \(\zeta\) difference row excludes the
second root \(-p_0'(s)\), so \(\bar\zeta=0\).
The mark implies \(\delta_d=O(\epsilon)\), and the
scalar equation with unit \(U/z\) gives
\(\zeta=O(\epsilon)\). The same mark then gives
\(\delta_d=\epsilon/2+O(\epsilon^2)\) because
\(p_0(s)=\mathcal Jp_0(s)=0\) and \(p_0'(s)\) is a unit.
The scalar cancellation at order \(\epsilon\) now
gives \(\zeta=O(\epsilon^2)\).
Divide (8) by \(\epsilon^2\): its left residue
vanishes, but its right residue is the unit \(zN_4\).
This excludes the matched dead label as well.

## Replay

Choose two other simple first labels from five and
the fifth label from the remaining three. The thirty
choices give thirty regular planes, sixty singular
points, and thirty fourth-pole points; the small-head
branches give thirty planes and sixty dominant cases.
The early-dead loops give 120 live-matched and 60
dead-matched orientations. The standard residue-fibre
and direct Buchberger modes use the same exact
equations; univariate checks also have a separate
explicit remainder loop. This is a written proof
with arithmetic verification, not a Lean-native
or unrestricted stage bound.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
