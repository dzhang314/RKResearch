# The very first nonorigin contrast must leak in the rank-four nine-pool chart

Let an original strictly explicit 25-stage tableau have
ordinary order sixteen over a characteristic-zero field
or over characteristic \(103\). Assume rooted pure ranks
\(f_7=7,\ f_8=10\) (grade is tree size minus one), exactly
seven numerical reflected seed labels, original nonorigin
blind rank four, six numerical true contrasts, nine nonzero
signed \(yb\)-pools, and a true contrast at the original
physical origin. The **first** nonorigin contrast must
have nonzero actual forward leakage. Every blind source
with nonzero coefficient in the leakage functional must
individually precede it, with a nonzero actual tap; at
least three different active seed clock categories with
nonzero tap pools also precede it. In particular this
first nonorigin contrast is at physical stage nine or
later. The remaining nonzero-leakage chart is not
excluded here.

## 1. Exact original reduction to a different scalar system

Use the
[physical leakage proof](../erk16-width25-seven-seeds-rank-four-six-physical-leak/README.md)
for the single quotient functional \(\ell\), its forward
clock \(\lambda\), the actual row coefficients \(\tau_i\),
and the physical compensated read \(\sigma\). Let \(q\)
be the actual degree-at-most-four fit in forward
orientation, with \(u\) the first nonorigin true
contrast. Its first two original primitive reads are
\[
       I_{0,u}(Xq)=\lambda\tau_u\sigma,\qquad
       I_{0,u}(X^2q)=\lambda^2\tau_u\sigma .
\]
The other outer mark \(z\) and the masked earlier
reverse mark \(r\) are the last and previous
original true contrasts. The
[original reverse port](../erk16-paid-physical-weak-ingress/README.md)
pays the two reverse outer reads against \(1-X,(1-X)^2\)
at \(z\) and one earlier read against \((1-X)(z-X)\)
at \(r\). No first forward inner tap is used here.

After removing the original zero contrast label from
the nine-pool hull, the monic degree-eight polynomial
\(F=XB+\mu B+\eta A\) belongs to the true weight-\(X(1-X)\)
beta pencil, where \(A=J_6,B=J_7\) are monic Jacobi
polynomials. Its eight genuine roots are the five
nonorigin true contrasts and the three seed-only
output-pool labels. In particular \(q\) contains the
monic cubic on the latter three. If the first forward
leak \(\lambda\tau_u\sigma\) vanishes, the scalar
data are therefore the two actual outer pairs, **just
the one reverse inner stop**, and **three** missing
roots in the divided hull. This is not an invocation
of a six-port theorem with an unearned forward inner
stop. We prove this scalar system impossible.

Use exactly the normalized polynomial outer and
inner rows \(S_j,U_j\) from the
[seven-contrast specialization proof](../erk16-width25-seven-seeds-seven-contrast-nine-pools-charzero/README.md),
Section 1. They are earned before specializing by
solving the constant/linear coefficients at each
outer mark and dividing the prior masked primitive
by its genuine squared factors. In reverse
orientation the parameters are \(v=1-z,\ 1-r\).
They remain polynomial identities at reduced
endpoints and collisions.

## 2. The finite compact pencil

First work at \(103\) with the full monic degree-eight
pencil; allow marked collisions when the corresponding
linear factors occur with their full multiplicity.
Require that after removing the two marked factors
and the reverse inner factor, the three missing
factors be among the remaining roots, all counted with
multiplicity. The actual reduced fit is required to
contain the full missing cubic.

If the two outer evaluation rows on \((A,B,XB)\)
are independent (using the derivative row for a
marked collision), use their same divided cross
product as in the pinned scalar proof. Its top
coefficient \(\nu\) is nonzero, and after removing
the outer factors its degree-six divided hull is
\(W\). The original four normalized outer rows
give the cofactor fit \(q^\sharp\); if their rank
drops the cofactor vanishes and the following
necessary forms still vanish. Otherwise it is the
true projective fit. Take the first three
coefficients in \(T\) of
\[
                \operatorname{Res}_X(W,q^\sharp+T)
\]
and the resultant of \(W\) with the normalized
right inner read. A missing cubic forces all three
coefficients to vanish, even with multiplicities.
The generic \(T\)-degree is at most six, so seven
interpolation values suffice. Projecting these
four forms in pairs gives gcd degree \(788\).
Keeping actual joint fibres and removing **only**
\(\nu=0\) gives the same seven ordinary pairs as
the earlier scalar proof, plus \((u,v)=(1,1)\).
The 105 ordinary and 15 new geometric pair tests
already exclude even two of the three required
missing roots on these eight fibres. No numerical
endpoint guard was discarded by fiat.

The only dependent evaluation case is two
distinct \(B\)-roots as outer marks. A possible
collision uses the derivative, which is independent
since \(A,B\) are coprime and \(B\) has simple
roots. In the dependent case \(F=B(X)(X-\kappa)\).
Allocate the extra linear factor to a labelled
role, even if it repeats a \(B\)-root on reduction.
If it is not missing, require the three remaining
distinct \(B\)-missing evaluations on the original
outer plane; all 420 ranks are full. If it is
missing, the two other missing and the genuine
reverse inner are distinct remaining \(B\)-roots;
all 1260 such ranks are full. The only inner row
used in these tests is the reverse one.

This covers characteristic \(103\) itself. It also
covers the characteristic-zero specialization when
\(\mu,\eta\) are integral at a place over \(103\):
\(F\) monic makes its roots integral, the normalized
rows reduce, and monic division preserves all
labelled-factor multiplicities. As in the earlier
proof, choose an algebraic solution of the necessary
rational scalar conditions, if any, by the weak
Nullstellensatz and normalize \(q\) projectively
with integral coefficients and a unit entry.

## 3. Nonintegral pencils at that place

Normalize the homogeneous degree-eight pencil and
all its linear factors separately to be primitive
at the place. Reduction of the product counts
nonintegral roots as infinity factors with
multiplicity. If the coefficient pair \((\mu,\eta)\)
is not integral, the reduced finite part has
degree seven or six, as in the pinned specialization
proof. It is \(B+\alpha A\) in the first case and
\(A\) up to a unit in the second. There are exactly
one and two escaping roots, respectively.

One escaping outer mark is impossible if all three
missing roots are finite: the two unmasked
relations at that mark, solved for the top two
coefficients using the reciprocal variable, force
the reduced nonzero \(q\) to have degree at most
two. The three missing factors still divide it
with their full multiplicity. This disposes both
of a single escaping outer mark when there is
only one escape, and of two escaping outer marks.

For a single **nonouter** escape the finite part
is proportional to \(A(u)B-B(u)A\), with
\(A(u)\ne0\) by coprimality. Divide by \(X-u\)
and then \(X-z\); the remainder \(\rho\) of the
second division must vanish, even at a reduced
double outer mark. On the resulting degree-five
quotient take the analogous first three norm
coefficients \(R_0,R_1,R_2\) and right inner norm
\(R\). Write \(C_4\) for the top normalized
cofactor coefficient. Escaping at a missing
factor forces \(q_4=0\) by homogeneous
divisibility. Escaping at the inner factor gives
the same condition from its normalized cubic
row, divided by the cube of its escaping mark.
The gcds of the fixed \(v\)-resultants against
\(\rho\) are respectively
\[
 \begin{array}{c|c|c}
 \text{escape role}&\text{other necessary forms}&\text{monic gcd}\\ \hline
 \text{unmarked}&R_0,R_1,R_2,R&A(u)^{10}\\
 \text{missing}&C_4,R_0,R_1,R&1\\
 \text{reverse inner}&C_4,R_0,R_1,R_2&1 .
 \end{array}
\]
These are impossible since \(A(u)\ne0\). The
fixed determinants still vanish at finite common
roots when specialized degrees drop.

For two escapes with at most one outer escaping,
the finite roles use distinct roots of the
degree-six special polynomial \(A\). Retain all
finite original outer, reverse inner and missing
rows. When the reverse outer escapes but its
inner stays finite, divide the exact masked
primitive by the escaping outer variable and the
square of the inner variable in reverse
orientation; it limits to the unmasked normalized
linear-moment row. Cap the reduced degree at two
for an outer escape, at three for an inner escape,
and at four minus the count of missing escapes,
taking the minimum of the applicable caps.
The replay checks all 14,400 geometric assignments
and every system has full column rank. This completes
the characteristic-zero transfer with all bad
places accounted for, not a direct inference from
the prime-field answer.

## 4. Original consequence

Thus the actual first nonorigin contrast has
\(\lambda\tau_u\sigma\ne0\).
For every \(\ell(h_j)\ne0\) its actual tap is
\(A_{u,j}=\tau_u\ell(h_j)\ne0\), so each such
physical row precedes \(u\). The \(A C^k w\)
moments for \(0\le k\le2\) also force at least
three distinct earlier active seed providers
with nonzero tap pools, by the physical proof.

In the singleton arm the three other literal
axes are earlier than the first nonorigin high
row and hence than \(u\). Counting the origin,
three axes, one leakage site and three
providers gives eight different earlier rows.
In the two-site arm the two original axes are
stages two and three; both leakage sources and
the same three different provider classes are
earlier. This again gives eight earlier rows.
If \(u\) is exactly stage nine, these roles
exhaust its whole prefix: there is no earlier
nonorigin high row and no earlier repeat of one
of the first three active provider labels.
Only the first leakage has been forced; its
nonzero chart remains open.

Run with Python and python-flint, keeping the
direct seven-contrast \(103\) packet as a sibling:

    python3 replay.py
