# A complete real obstruction for the fixed affine signed-family head

Fix the strict first eight physical rows of the
[affine-family construction](../erk12-beta-thirteen-paid-dormant/README.md),
with any common nonzero real scale \(e\).
Their four equal-clock rows are \(L+t(B-L)\) at the
four parameters \(t=0,-1,2,3\); use \(u=(1-t)/(1-3)\),
so the virtual \(u=0\) input is the old fourth-order
output \(B\). Append eleven ordinary scalar rows.
Assume:

* The origin, the one family clock \(e\), and the
  eleven ordinary clocks are distinct; all ordinary
  output weights and the origin output weight are
  nonzero.
* The first three rough output masses (physical
  2, 3, 4) are zero. On the four equal-clock rows
  the first-Beta output may use **arbitrary real
  signed weights** with parameter moments
  \(\mu_0,\mu_1,\mu_2\), subject only to
  \(\mu_0\mu_2-\mu_1^2\ne0\).
* All normalized rooted derivatives through size
  four are pointwise nominal at the origin and the
  ordinary sites. On the early family this already
  follows from the literal fixed head.

Then **no actual first-Beta row through eleven
exists** on the strict 19-stage array.
This theorem imposes no rational error model, no
rank or degree assumptions on higher physical
derivatives, and no specific late clock or sign.
It includes both \(e\) off the nonzero Radau
sites and every \(e\) on them. It does not cover
a degenerate family moment block, a vanishing
ordinary mass, a changed old head, or general
width 20. The early \(\Theta\) really is null
through twelve, but no terminal-live null
assumption is used.

This is compatible with the exact
[signed polynomial](../erk12-beta-signed-family-phase/README.md)
and [genuine pole](../erk12-beta-signed-family-pole/README.md)
positive entrances paying all 572 flats through eleven.
The contradiction here uses actual nonflat adjoints
when needed to exclude pure late units.

## Actual low states and the Christoffel origin

Use normalized \(F_\bullet=\mathbf1\),
\(F_{[t_1,\ldots,t_k]}=\prod_j (|t_j|A F_{t_j})\),
and \(C=\operatorname{diag}(c)\).
Write \(\mathcal V_n\) for the span of actual
rooted stage vectors through size \(n\).
The true first-Beta functional on \(F_t\) is
\(\ell_1 X^{|t|-1}\), where
\(\ell_1 f=\int_0^1(1-X)f(X)\,dX\).
Addition of a root leaf is literal \(C\), not
a polynomial model approximation.

We use the [actual low state Witt reduction](../erk12-beta-signed-family-rank-four/WITT.md).
For convenience its relevant consequences and
premises are as follows.
A size-five primitive error means
\(4 A F_t-C^4\) for a child of size four.
Their active space \(E\) has dimension two:
the fixed old-plus-nominal through-four shape
rank is six with through-three rank four, and
the independent errors at \(e\) and the first new
distinct \(x\) attain the two available shape
functionals. They are pure slopes in \(u\) on the
early family. The effective bilinear space has
fourteen coordinates: the twelve simple physical
values (origin and eleven ordinary) and the
constant/slope family values, with weighted
family block
\[
                \begin{pmatrix}\mu_0&\mu_1\\
                                \mu_1&\mu_2\end{pmatrix}.
\]
The six pure degree-five scalar directions are
strictly positive. Actual one-large-child and
two-large-child flats make \(E+CE\) totally
isotropic and orthogonal to these six. A size-six
primitive error \(D_t=5 A F_t-C^5\) for a child
of size five has an affine family value \(a_t+b_tu\).
It is orthogonal to the same pure space (the
literal size-six linear tests), to \(E+CE\) (the
literal mixed tests), and all such \(D_t\) are
mutually null (paired size-five children).

At least one \(a_t\) is nonzero: for the size-five
bush the unscaled old actual fourth-order output
has primitive error \(B C^4-1/5=1/210\) before
normalization. This exact literal head fact is
independently checked in [check.py](check.py).
Thus the span of \(D_t\) is not contained in
\(E+CE\). As that latter space is not invariant
of dimension two (otherwise it would contain
a live simple-coordinate unit), it must have
dimension three. It has the pencil form
\(E=\langle h,Ch\rangle\), with genuine nonzero
family slope \(h_e u\) and literal origin value zero.
Indeed \(C\) is injective on \(E\) and \(CE\)
intersects \(E\); an eigenvector at a live simple
coordinate contradicts its linear test, while a
pure-slope eigenvector at \(e\) would force both
\(\mu_1=\mu_2=0\), contrary to nondegeneracy.

The combined isotropic space \((E+CE)+D\) is
therefore four-dimensional, with effective
signature \((10,4)\). It vanishes at the literal
origin. By the actual Christoffel-origin argument
in [WITT.md](../erk12-beta-signed-family-rank-four/WITT.md),
its existence forces \(p_0=q_0=\ell_1 J/J(0)\) and
it contains \(J^\sharp\). Here \(J=R_6/X\) is the
five-site nonzero left-Radau nodal:
\[
 J=X^5-\tfrac52X^4+\tfrac{25}{11}X^3
       -\tfrac{10}{11}X^2+\tfrac5{33}X-\tfrac1{132}.
\]
The vector \(J^\sharp\) is \(J(C)\) away from
the origin, and zero at the origin. Subtracting
pure \(J(C)\) and the three actual rough axes
2, 3, 4 yields a pure origin unit in \(\mathcal V_6\).
This uses the real physical family values, not
a projected-only unit.

Write \(\nu=\ell_1-q_0\operatorname{ev}_0\), through
degree ten. Its exact finite representation is
positive at the five roots of \(J\); we use
the same \(\nu\) for evaluation on those roots of
other expressions. The ordinary scalar output
on every polynomial \(g\) through degree ten is
\(\nu(g)-\mu_0 g(e)\). The genuine flat tests
give
\[
\begin{array}{ll}
 p(h C^j)=0\quad (j\le7), &p(h^2 C^j)=0\quad(j\le4),\\
 p(D_t C^j)=0\quad(j\le5),&p(hD_t C^j)=0\quad(j\le2).
\end{array}                                                     \tag{1}
\]
For these mixed and quadratic physical products,
\(h\) acts as \(u h_e\) on the equal-clock family.
The last line uses the actual child sizes four and
five and one permissible extra root leaf; the factor
\(Ch\) in \(E\) supplies the second power.

## An ordinary late gap forces a low-degree quotient

If all eleven pure ordinary units belong to
\(\mathcal V_9\), true \(pA\) at the last live
physical donor forces its clock to one.
At the preceding live donor \(pCA\) equals
\(pA\), since the only later paid receiver is
at clock one. The required difference
\(-p_i(1-c_i)^2/3\) forces a second clock equal
to one, contrary to distinctness.
These are the actual adjoints
\(T_1=(1-X)/2,\ T_2=T_1-(1-X)^2/3\)
obtained from literal unary and leaf extensions.

Consequently the state space of \(\mathcal V_9\)
supported only on the ordinary sites, after
dividing the ordinary values by \(c_i-e\), is a
proper subspace \(\mathcal L\) of \(\mathbb R^{11}\).
It contains
\[
     \mathbb R[X]_{\le7}
          +h\mathbb R[X]_{\le4}
          +h^2\mathbb R[X]_{\le1}.              \tag{2}
\]
For the pure part and the single-error part, use
\((C-e)\) times the indicated polynomials and
actual leaf additions. For the square part, an
actual root with two size-four children at size
nine, subtracting its paid pure and linear terms,
gives the three shapes spanning \(h^2\mathbb R[X]_{\le2}\)
already at size nine. Multiplying their coefficient
polynomial by \(X-e\) means choosing that linear
combination, not adding a root leaf beyond size nine.
These vectors are zero on the entire early family
and any origin and rough companions are removable
by the actual units already established.

Let \(N\) be the ordinary eleven-node nodal.
A nonzero annihilator of \(\mathcal L\), by the
barycentric relation and dimension count, has
weights \(U(c_i)/N'(c_i)\) with \(\deg U\le2\).
Multiplying its values by \(h,h^2\) and using
(2) gives polynomials \(V,W\), of degrees at
most five and eight, respectively, satisfying
\(U h=V,\ U h^2=W\) at the ordinary sites.
Thus \(V^2=U W\) on eleven distinct points
and hence as a polynomial, by degree at most ten.
Also \(V\ne0\): otherwise \(h\) is supported at
at most two ordinary sites and the \(e\)-slope;
its true seven-degree linear moments force every
live simple error to vanish by Vandermonde,
contradicting the actual first-new \(x\) error.

Write \(V/U=P/F\) in lowest terms. The polynomial
identity gives
\[
                 U=F^2K,\quad V=FKP,\quad W=KP^2 .
\]
In particular \(\deg F\le1\).
The following cases exhaust every active profile \(h\)
compatible with a genuine late gap.

## A genuine linear denominator: first the scalar consequences

If \(F\) is linear, \(K\) is constant and nonzero.
An ordinary root of \(F\) would give \(U=0\) but
\(W=KP^2\ne0\) there, impossible. Thus \(h=P/F\)
on **all** ordinary sites and \(\deg P\le4\).

Use the true \(p h\) test with
\(F(X)(X-e)^2 P(X)\), of degree at most seven.
Its family contribution is zero, and on the
ordinary sites the resulting scalar polynomial
is \((X-e)^2P^2\), of degree at most ten.
Thus \(\nu((X-e)^2P^2)=0\).
Positivity on the five Radau sites forces
\(P\) to vanish at every one except possibly
\(e\). Degree at most four now forces \(e\)
itself to be one of the five sites and \(P\)
to be a nonzero multiple of \(J/(X-e)\).
In particular \(P(e)\ne0\).
Let \(q_e>0\) be the positive Radau mass at
that site.

The two tests \(p h F=0,\ p h^2 F^2=0\)
use only scalar degrees through eight and give
\[
 \begin{split}
   (\mu_0-q_e)P(e)&=\mu_1 h_e F(e),\\
   (\mu_0-q_e)P(e)^2&=\mu_2 h_e^2 F(e)^2.
 \end{split}                                                   \tag{3}
\]
This records the genuine family moments without
assuming a phase convention.

## A genuine linear denominator: the forced higher states

Multiplying (2) by \(F^2\) gives
\(F^2\mathbb R[X]_{\le7}+FP\mathbb R[X]_{\le4}
        +P^2\mathbb R[X]_{\le1}=\mathbb R[X]_{\le9}\).
Indeed the first summand is dimension eight
and has zero remainder modulo \(F^2\); \(FP\)
and \(P^2\) give independent remainders by
coprimality. All the displayed degrees are
at most nine. Since \(\mathcal L\) is proper
in dimension eleven, it is exactly this
ten-dimensional rational evaluation space.

For any actual \(D=D_t\), the vector \((C-e)D\)
with the three rough axes removed is supported
on ordinary sites and lies in \(\mathcal V_7\).
It and its first two \(C\)-multiples belong to
\(\mathcal V_9\). It follows that on the eleven
ordinary sites \(D=B_*/F^2\), with \(\deg B_*\le7\):
its numerator has degree at most nine, and
a top degree nine or eight would acquire
degree ten after at most two leaf shifts,
impossible on eleven distinct sites.
No independent degree assumption on \(D\) is made.

Let \(\psi=\nu-q_e\operatorname{ev}_e\), the
positive four-point reference at the roots of
\(P\). The function \(F\) is nonzero at all
of those roots by coprimality.

If \(F(e)\ne0\), put \(v=\mu_0-q_e\) and
\(\delta=P(e)/(h_e F(e))\).
Equation (3) makes the family weights equivalent
on every quadratic in \(u\) to the pair
\(q_e\) at phase \(0\), \(v\) at phase \(\delta\);
\(v\ne0\) by nondegeneracy.
At phase \(\delta\) the error \(h\) has the
ordinary rational value \(P(e)/F(e)\).
Thus the genuine ordinary functional on the
eleven simple sites and that virtual phase,
divided by \(F^2\), agrees through degree
twelve with the reference \(\psi/F^2\).
To see the whole degree range, pure scalar
tests give agreement on \(F^2\mathbb R[X]_{\le10}\),
and linear and quadratic \(h\) give agreement
on \(FP,P^2\). These span all degrees through
twelve by the remainder argument just given.

Write \(a=D(e,0)\) and
\(\Delta=D(e,\delta)-B_*(e)/F(e)^2\).
The true linear \(D X^j\) tests, \(j\le5\),
reduce exactly to the four reference values
of \(B_*/F^2\), and one \(e\) atom with
coefficient \(q_e a+v\Delta\).
They are exact because \(\deg B_*+j\le12\).
Vandermonde gives \(q_e a+v\Delta=0\).
The actual mixed test \(p h D F=0\)
reduces to \(vP(e)\Delta=0\):
its polynomial part is \(P B_*\) in the
same moment budget, and all four reference
roots kill it. Thus \(a=0\).

If \(F(e)=0\), (3) gives \(\mu_0=q_e\).
The genuine tests \(p h^2 F=0\) and \(p h P=0\)
share the ordinary polynomial \(F P^2\) in
\(p_{\mathrm{ord}}/F^2\). The former has zero
family term; the latter contributes
\(\mu_1h_eP(e)\). Thus \(\mu_1=0\),
and \(\mu_2\ne0\).
The ordinary \(p_{\mathrm{ord}}/F^2\) now
agrees through degree twelve with
\[
                \psi/F^2+\lambda\operatorname{ev}_e,
             \qquad \lambda=-\mu_2 h_e^2/P(e)^2\ne0 .
\]
Pure scalar tests, and the same two remainders
\(FP,P^2\), prove this (the \(FP\) test now
has value zero at \(e\)).
Linear true \(D X^j\) gives the \(e\) coefficient
\(q_e a+\lambda B_*(e)=0\).
The mixed \(p h D F=0\) has no family term,
and its ordinary reference is \(\lambda P(e)B_*(e)\).
Again \(a=0\).

Both cases contradict the nonzero actual
intercept for the size-five bush. Neither
the clock of the pole nor any nonflat rank
was fixed in advance.

## Constant denominator: at most two dormant contacts

If \(F\) is constant we have \(h=P\) away
from at most two genuine ordinary exceptions,
the zeros of \(U\). Write \(m\le2\) for
their number. Then \(\deg P\le4\), and
if \(m\ge1\) the bound improves to
\(\deg P\le3\), from \(W=UP^2\) of
degree at most eight.

The true tests \(p h(h-P) f=0\) hold for
\(\deg f\le3\) by (1), with \(P(C)\) pure.
They are supported at the exceptions and at
the family clock. Vandermonde gives \(h=0\)
at each exceptional ordinary site (it is a
genuine correction with live \(p\), so \(P\ne0\)
there) and
\[
                         \mu_2 h_e^2=\mu_1h_e P(e).
                                                               \tag{4}
\]
The linear tests become
\[
   \nu(P f)=\sum_{\text{contacts }s}
        p_s P(s) f(s)+(\mu_0 P(e)-\mu_1 h_e) f(e)
                   \quad(\deg f\le\min(7,10-\deg P)).
                                                               \tag{5}
\]
These moments suffice to compare **all** atoms:
if \(m=0\), the support count is at most six
and the degree budget at least six; if \(m\ge1\),
the count is at most eight and the degree budget
at least seven.
Consequently each ordinary contact is a non-\(e\)
Radau site, its physical weight is exactly its
positive Radau mass, and \(P\) vanishes at
all remaining Radau sites other than \(e\).

If \(e\) is off Radau, the degree bound forces
the only possible case \(m=2,\deg P=3\), and
the combined contact nodal times \(P\) is a
nonzero multiple of \(J\). The \(e\) coefficient
in (5) is then zero. Together with (4) and
\(P(e)\ne0\), this gives
\(\mu_0\mu_2-\mu_1^2=0\), contrary to assumption.

Suppose finally that \(e\) is Radau. For
\(m=0\) the degree is exactly four;
for \(m=1\) it is exactly three;
for \(m=2\) it is two or three.
The \(e\) atom of (5) and equation (4)
give \((\mu_0-q_e)P(e)=\mu_1h_e\) and
\((\mu_0-q_e)P(e)^2=\mu_2h_e^2\).
Neither \(P(e)\) nor \(v=\mu_0-q_e\) is zero,
since either would give a degenerate block.
The family phases therefore resolve into
\(q_e\) at \(0\) and \(v\) at
\(\delta=P(e)/h_e\).
The latter has the ordinary matching \(h\) value
\(P(e)\).

## Constant denominator at a Radau clock: the final mixed test

All \(m\) contact units are genuine \(\mathcal V_6\)
vectors. For \(m=1\) or 2 take actual
\(h k(C)-P(C)k(C)\) for affine \(k\), using
the available two size-five modes and the
degree-four pure space. On ordinary sites it
is supported exactly on the contacts where
\(k\ne0\). Interpolate the desired single site,
multiply by \(C-e\) to kill the family,
then subtract the true origin and rough axes.
The \(m=0\) assertion is empty.

Consider late-only \(\mathcal V_9\) vectors
supported on the \(11-m\) ordinary noncontacts,
again dividing by \(C-e\). The space cannot be
full, since then the pure contact units would
give every ordinary unit and the clock-one
contradiction. It contains \(\mathbb R[X]_{\le7}\).
When \(m=0\), it actually contains
\(\mathbb R[X]_{\le9}\) by (2), since
\(\deg P=4\): the \(P X^4\) and \(P^2 X\)
terms give degrees eight and nine.
Therefore a nonzero barycentric annihilator is
given by a numerator \(U\) of degree zero for
\(m=0,2\), and at most one for \(m=1\).

For any actual size-six error \(D=D_t\), take
\((C-e)D\) in \(\mathcal V_7\), remove its
contact coordinates using the pure units and
subtract the three rough axes.
Its \(C^j\) versions \(j=0,1,2\) lie in
\(\mathcal V_9\), so the actual values
\(U D\) on the \(11-m\) ordinary noncontacts
have a polynomial representative \(B_*\) of
degree at most \(7-m\), by the same
barycentric identity. This holds even at
a physical zero of \(U\).

Let \(\psi\) be the positive remaining Radau
measure, omitting \(e\) and the contacts; its
\(4-m\) sites are roots of \(P\).
The actual noncontact ordinary row plus phase
\(v\) at \(e,\delta\) matches \(\psi\) through
degree ten by the scalar moments and the
exact contact masses. If \(m=0\) it matches
through degree twelve: the genuine quadratic
\(h\) tests on \(P^2 X^j,\ j=3,4\), give the
next two moments consecutively, since
\(\deg P=4\) and \(\psi\) kills \(P^2\).
No other high exactness is assumed.

Put \(\Delta=U(e)D(e,\delta)-B_*(e)\).
The genuine mixed test \(p h D U=0\) becomes
\(v P(e)\Delta=0\):
the polynomial part \(P B_*\) is within the
stated exact degrees and zero on the reference
sites. Thus \(\Delta=0\).
The linear tests \(p D U X^j=0,\ 0\le j\le4\),
now evaluate \(B_* X^j\) on the reference;
they also read the \(m\) physical contacts
and the \(e\) coefficient \(q_e a U(e)\)
where \(a=D(e,0)\).
Every product is within the same exact degrees.
These five distinct sites and five Vandermonde
tests force \(q_e a U(e)=0\).
Some actual \(a\) is nonzero, so \(U(e)=0\).

This is already impossible for \(m=0,2\)
because \(U\) is nonzero constant.
For \(m=1\), it means the linear \(U\) has
its only zero at \(e\), and \(\Delta=0\)
implies \(B_*(e)=0\) for every \(D\).
Thus each actual \(D=B_*/U\) is a polynomial
of degree at most five on the ordinary
noncontacts. Apply the same mixed and linear
argument with \(U=1\) and that genuine
degree-five representative. The degrees
still fit the exact scalar budget, and it
forces \(q_e a=0\), the final contradiction.

The proof covers all real active grades
under the stated fixed physical head and
mass assumptions. The separate exact pole
and phase-split flat fixtures are unmodified.

~~~sh
python3 -B check.py
sha256sum -c MANIFEST.sha256
~~~

The check independently verifies the necessary
rational head intercept, reference moments,
positivity guards and true density formulas.
The case proof above, not a numerical rank
test, proves the obstruction.
