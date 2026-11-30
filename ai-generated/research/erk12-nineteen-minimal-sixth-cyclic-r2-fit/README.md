# Low-degree exits and literal quintic saturation for the cyclic ERK12 two-head case

**Result.** At strict real width nineteen, ordinary rooted order
twelve, \(f_5=5,f_6=6\), and full nonaligned cyclic
\[
          W=L_5=\operatorname{Ann}(E_6)=\ell P_5,\qquad
          \ell=bA-b(I-C)\ne0,
\]
the remaining forward head length \(r=2\) must have an exact
**quintic** head fit. In that quintic case there are exactly
fourteen distinct \(\ell\)-active physical rows, three literal
raw masks, and two literal \(\ell\)-silent mismatch rows.
The raw masks are at original 2,3 and either 4 or 5. All last
six original rows are \(\ell\)-active, at distinct clocks, and
the true backward rooms satisfy \(L_2=\ell P_1,L_3=\ell P_2\).
The real nineteen-stage cyclic \(r=2\) quintic branch is not
excluded here. No unrestricted bound is changed (**19–21**).

Use the actual grade equal to rooted size minus one, \(C\) the
actual diagonal clock, \(P_j=\mathbb R[X]_{\le j}\), and ordinary
primitive \(JF(X)=\int_0^X F\). Write \(E_j,F_j,L_j\) for the
true numerical, pure and backward rooms. The
[literal cyclic core theorem](../erk12-nineteen-minimal-sixth-cyclic-core/README.md)
reduces this branch to three literal internal raw axes in \(U\)
(with individual \(b_i=\ell_i=0\)) and \(f_4=4\). The genuine
forward rooms are
\[
 F_3\subset U,\quad F_4=U+\mathbb R w,\quad
 F_5=U+wP_1,\quad F_6=U+wP_2 .
\]
Indeed the true clock mark of \(F_4\) lies in \(F_5\), so its
head coefficient is constant by the core degree rule, and
the dimensions give equality. Gauge \(w\) to vanish on the
three raw masks. Every nonzero head is \(\ell\)-active, and
\(W\) contains no nonzero localized single-clock row.
As in the core theorem, a literal internal raw \(\ell\)-silent
axis must be in \(U\).

## 1. Fitting the actual head, without an extra marked grade

The true \(w\in F_4\) makes \(\ell\odot w\) annihilate \(E_6\),
by grade \(1+4+6=11\). It therefore equals \(\ell P(c)\) for a
nonzero polynomial \(P\) of degree at most five. We do **not**
give \(\ell\odot Cw\) the same payment: \(Cw\) is grade five
here, unlike in the rank-three branch.

On every active \(\ell\)-label with \(P(c)\ne0\), its active
site is unique: any two such sites have identical \(E_6\)
reads from \(1,w,U\), yielding a forbidden localized contrast.
There is at least one such site. The genuine \(\ell P_{10}\)
scalar moments of \(1\) therefore require at least twelve
different active \(\ell\)-labels; if fewer, Vandermonde would
zero every separate pool, including the singleton just found.
When \(\deg P\le4\), at least eight distinct actual labels
carry nonzero head.

For any literal \(\ell\)-silent off-mask site its axis \(e_i\)
belongs to \(E_6\). Its true scalar model \(F_i\) has degree at
most six; if the site is not the origin it is anchored,
\(F_i(0)=0\). At head labels the actual zero read of \(e_i\)
gives \(F_i=P Q_2\) at their clocks, with a single \(Q_2\in P_2\),
by the genuine \(E_6=P_6(c)+U+wP_2\) representation. This is a
polynomial identity if there are at least eight head labels,
since the compared degrees are at most seven. Moreover all of
the actual \(F_6\) reads are zero on any \(w\)-silent off-mask
site. Its model therefore has \(F_i(c_i)=1\). No assumption
is made on the clocks or liveness of the three raw masks.

## 2. The complete degree-at-most-four exit

Let \(g\) have true scalar model \(P\), with numerical
\(P(c)-w\) cleared on the three literal masks by \(U\subset F_4\).
This is now genuine through grade four. Off the masks its
numerical nonzero reads occur only at \(w\)- and \(\ell\)-silent
sites with \(P(c_i)\ne0\). Every nonorigin such site has
\(b_i\ne0\). Two such sites cannot share a clock, including
with the literal origin when it is a mismatch: two
\(w\)-silent off-mask same-clock reads would give a nonzero
localized row in \(W\).

If \(P(0)=0\), there is a first actual mismatch at nonzero
clock \(x\), since otherwise true \(\int_0^1 P^2=0\) by the
order of \(g\odot P(c)\). Both \(g,Cg\) vanish on all of its
strict predecessors, and their true advances are exact at
this \(F_6\)-silent stage. Thus \(J[P](x)=J[XP](x)=0\).
At its literal axis \(F_x=XQ_x\) as above; true \(P_5\) moments
of the axis give
\[
                \int_0^1 X(X-x) Q_x(X) q(X)\,dX=0
                    \quad(q\in P_4).
\]
Its parent \((X-x)Q_x\) is the fixed \(J_5\) or degree-six
\(J_6+\tau J_5\) pencil for \(X\,dX\), up to nonzero scale.
The true factor \(P/X\mid Q_x\) has degree at most three,
and \(x\) is an omitted root. The
[fixed and variable two-primitive gate](../erk12-eighteen-tight-reverse-all-live/README.md#two-paid-primitives-of-an-actual-factor-of-the-origin-model)
excludes degrees two and three. For degrees zero and one
the same two primitives give
\(\int_0^x X(P(X)/X)^2\,dX=0\) by a linear combination;
rescaling \(X=xt\) shows strict positivity for nonzero real
\(x,P\). This closes \(P(0)=0\) in the stated degree range.

If \(P(0)\ne0\), the actual origin \(e_1\) is \(\ell\)-silent
and has true model \(p_0(0)=1\). By the same factor identity
\(p_0=P Q_2\). Its literal moments show \(p_0\) is orthogonal
to \(P_4\) under \(X\,dX\), hence has degree at least five and
lies in the \(J_5,J_6\) pencil. Consequently \(\deg P\ge3\).
For cubic \(P\), its parent \(p_0\) has degree at most five and
is fixed \(J_5\). There is a first nonorigin mismatch \(x\ne0\),
else numerical \(Cg=0\) gives the impossible
\(\int_0^1 XP^2=0\). It is an omitted root of \(p_0\), by its
through-six honesty and the zero read of \(e_1\) there. The
genuine \(A(Cg)\) then gives \(J[XP](x)=0\). Modulo 2267 the
five simple nonzero roots of \(J_5\) are
\(412,790,1234,1300,1419\). For every omitted root and every
choice of three roots from the other four, the product of
the twenty true once-marked primitives is \(809\bmod2267\).
Leading coefficient and all denominators are units. Thus
the product in the split root algebra is nonzero in
characteristic zero; no factor choice gives the zero
primitive. This applies even at an individually zero-weight
physical origin.

Finally at quartic \(P\), there are at most two nonorigin
mismatches, from the distinct omitted roots of \(p_0/P\).
If there were at most one with root hull \(S\), then actual
\(Cg\) times \(P(c)S(c)^2\) costs at most \(5+6=11\) and gives
the impossible \(\int_0^1 X P^2 S^2=0\). For the two mismatch
clocks \(x,y\) in original physical order, strictness at the
first and the mixed actual \(b(g\odot Ae_{i_y})\) at the last
give precisely
\[
                         J[XP](x)=0,\qquad \int_y^1 P=0 .
\]
The latter costs \(4+7=11\) with the literal grade-six axis
\(e_{i_y}\); the upper primitive tests its authentic ordinary
\(P_5\) moments and \(b_{i_y}\ne0\). This is exactly the
[two-ended mismatch certificate](../erk12-nineteen-minimal-sixth-cyclic-r3-complete/README.md#3-exact-pencil-and-degree-preserving-certificate).
Its elimination does not depend on the raw-mask count and
includes \(x=1\) or \(y=1\).

## 3. Quintic fit: exact number of active and silent sites

Let \(\deg P=5\). The genuine tests
\(\ell(w^2 c^j)=0\), \(j=0,1,2\), cost at most
\(1+8+2=11\). The fit gives \(\ell(P(c)^2c^j)=0\).
Using the previous genuine \(\ell P_{10}\) moments and the
nonzero leading coefficient of \(P^2\), the tests at \(j=1,2\)
successively extend vanishing through \(P_{12}\).
Vandermonde and the active singleton argument now force
fourteen distinct active \(\ell\)-labels at least, and at
least nine true nonzero head labels. In particular every
literal off-mask, \(\ell\)-silent mismatch model \(F_i\)
is a true multiple of \(P\) by a degree-at-most-one
polynomial. At the mismatch sites the full \(F_6\) room
vanishes, so these literal-axis models are linearly
independent: a dependence would give a pure column
supported only where all through-six pure reads vanish.
At most two such mismatch sites exist.

The cleared contrast \(g=P(c)-w\) now has **grade five**,
model \(P\), and support only on these sites. There must be
two. If \(g=0\), the genuine product with the scalar bush
polynomial \(P\) would give \(\int P^2=0\). If its support
were a single nonorigin site, strictness would give
\(b(g\odot Ag)=0\) and hence \((\int_0^1 P)^2/2=0\).
But the ordinary read of \(g\) there is its individual
\(b_iP(c_i)\ne0\). If its lone support were physical origin,
then \(Cg=0\) genuinely through grade six, and testing
against \(P(c)\) would give \(\int_0^1 XP^2=0\).
These arguments only use grades \(5+5\), \(5+6\), and
\(6+5\), respectively.

Together the three raw and two mismatch sites leave room
for exactly fourteen physical \(\ell\)-active sites. Their
clocks are all distinct. Distinctness here is asserted only
for these fourteen: raw clocks and a mismatch clock can
repeat an active numerical clock without being identified.
The two mismatches themselves have distinct clocks, by the
localized-row argument from §2. If \(P(0)=0\), both are
nonzero and the literal origin is active. Otherwise one is
the literal origin (whose \(b_1\) might be zero). The
other is a nonzero-clock living site.

Write \(M\) for the coordinate span of the five silent sites,
and \(\Omega\) for the fourteen active sites. The genuine
grade-seven zero numerical model
\[
                         P(X)(X-x)(X-y)
\]
is obtained from \(C^2g-(x+y)Cg+xyg\), where \(x,y\) are the
two support clocks (one of which may be zero). The polynomial
is divisible by \(X\), so its quotient is the exact degree-six
\(X\,dX\) Jacobi pencil by the true ordinary \(P_4\)-moments.
This is a true model alias, not a lower grading of \(C^2g\).

For \(j\le12\), the kernel on \(\Omega\) of the row space
\(\ell P_j\) is exactly the evaluation room \(P_{12-j}\):
inclusion follows from the genuine extended moments, and
both dimensions are \(13-j\). The fourteen distinct clocks
are enough for each degree comparison. With the notation
\(M+P_k(c)|_\Omega\) denoting all free reads on \(M\) and a
polynomial of degree at most \(k\) on \(\Omega\), this yields
\[
 \begin{array}{c|ccccc}
  \text{actual room}&E_6&E_7&E_8&E_9&E_{10}\\ \hline
  \text{restriction on }\Omega&
     P_7&P_8\ \text{or}\ P_9 &P_{10}&P_{11}&P_{12}.
 \end{array}
\]
All five axes of \(M\) are actually through \(E_6\), so
their reads can be cleared at every grade in the table.
For \(E_6\) use the scalar bushes through six and \(C^2w\)
through grade six, whose active degree is seven; the exact
\(W=\ell P_5\) is paid at that grade. For \(E_7\), \(C^3w\)
supplies degree eight while the true \(\ell P_3\) gives
the degree-nine cap. For \(E_8\), \(C^4w\) additionally
supplies degree nine and \(w^2\) supplies degree ten;
the true \(\ell P_2\) gives the matching cap. Ordinary clock
marks and the true lower \(\ell\)-marks give the next
two entries. In particular the genuine \(L_3\) contains
\(\ell P_2\) and can have no larger rank by the actual
\(E_8\) result, so \(L_3=\ell P_2\) and \(L_2=\ell P_1\).
No admission of \(\ell P_3\) to grade three is made.

## 4. Literal early masks and distinct active last six

The argument in this paragraph applies to any fitted head
with the many distinct active labels above. If a raw mask
occurs after at least two different genuine head rows,
its own \(Ae_g\in F_5\) has off-mask form \(wR_1(c)\).
Strictness gives both distinct roots of \(R_1\), hence no
outgoing tap to an offmask row. The span of **all** such
late masks is \(A\)-invariant too: any remaining tap on
\(Ae_g\) is to a later raw mask, still after the same two
heads. It is a coordinate ideal (hence allows pointwise
products and transports the constant), invariant under
\(C\) and annihilated by the actual ordinary \(b\). Deleting
this whole ideal would give a genuinely strict smaller
ordinary tableau with all original weighted tree reads
unchanged, contrary to the real width-eighteen floor. Thus
no raw mask occurs after the second head.

The two first raw masks are physically 2 and 3. Indeed
\(c_2\ne0\) by the literally duplicate origin at any
zero-clock physical 2, and \(d_2=-c_2^2/2\ne0\)
with \(d\in F_3\subset U\). If stage 3 were offmask,
\(d_3=0\) would give \(A_{32} c_2=c_3^2/2\);
\(c_3=0\) gives another literal origin duplicate. Otherwise
\((Ad)_3=A_{32}d_2\ne0\) contradicts \(Ad\in F_3\subset U\).
No distinctness of **raw clocks** was used.

There is no nonorigin w-silent off-mask row before the
first three head rows. For the first such candidate its
raw taps are zero by the genuine \(AU\subset F_5\). If its
clock \(a\ne0\), its through-six ordinary stage moments
would integrate \(X\) times the square of the hull of
the at most two preceding nonzero head labels exactly
from 0 to \(a\), giving zero from these actual donors.
That scalar integral is strictly positive by rescaling;
the degree is at most five. If \(a=0\), the two genuine
pure advances \(Aw,A(Cw)\in F_6\) vanish there. They kill
the taps from the at most two preceding head rows
by distinct actual clocks, including a potential
zero-clock head. The row sum then kills the origin tap
as well, giving literal duplicate origin. Therefore
the first head is physically 4 or 5, the other being
the last raw, and the second and third heads are at 6,7.
This allows a zero first head when \(P(0)\ne0\).

In the quintic case the only remaining non-active
rows are the two literal mismatches. The origin, if
one of them, is obviously not in the last six.
A nonorigin mismatch in that suffix is a genuine
grade-six literal axis with nonzero \(b_i\). If it
is not at unit, its true paid ordinary \(bA^5,bA^4\)
taps are both nonzero, contradicting the
[budget-five penultimate test](../../lower-bounds/paid-beta/08-ORDER-ELEVEN-THRESHOLD.md#the-penultimate-tap-already-vanishes-at-budget-five).
If it is at unit, its actual model is the fixed \(XD\)
from the [direct delayed-marker condition](../erk12-nineteen-minimal-sixth-invariant-adjoint/README.md#1-broad-ingress-noninvariance-and-the-true-forward-marker):
it is anchored and its five \(YP_4\) moments vanish.
The original prefix has at least thirteen physical
rows, and on each numerical fibre its \(E_6\) read is
surjective since \(W\) has no localized row. Removing at
most three literal \(U\) dimensions and one origin anchor
leaves at least nine genuine effective reveals, above
the required \(6+r=8\). The same direct forward condition
excludes unit. Thus all actual last six rows are active
with distinct clocks. Living weights at those rows,
apart from the known literal terminal, are **not**
asserted nonzero.

This reduces the remaining full-cyclic branch to an actual
quintic fit with paid ranks and physical support as above.
In particular the upper mixed quartic payment in §2 cannot
be reused with this grade-five \(g\) and a literal
grade-six late axis: that would cost twelve, not eleven.

Run \(\texttt{python3 replay.py}\) for the new fixed cubic
check. [TwoHeadFit.lean](TwoHeadFit.lean) checks the finite
root arithmetic and the grade/reveal budgets using stock
Lean. The tableau and real sign deductions are written.
