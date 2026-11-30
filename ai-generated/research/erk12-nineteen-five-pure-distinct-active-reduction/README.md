# The cyclic \((5,7)\) ERK12 chart with distinct active physical clocks

**Result.** Suppose a real strict width-nineteen ordinary rooted
order-twelve ERK tableau has \(f_5=5,f_6=7\), nonzero
\(\ell=bA-b(I-C)\), exact cyclic \(W=\operatorname{Ann}(E_6)=
\ell P_4\), and individually distinct clocks on the physical
\(\ell\)-active sites. Then there must be exactly fourteen
active sites and \(f_4=3,f_3=2\).
The five quiet sites consist of four literal raw nonorigin
axes and one late living unit. The raw axes are physical
2, 3, 4 and either 5 or 6. All four lie in genuine \(F_5\),
and the active \(F_5\) projection has rank one. In particular
\(F_5+CF_5\) has rank six: only a **one-spill** chart survives,
with no genuine localized grade-six spill.
The unique quiet living stage is in physical 14–19 and its
actual outgoing column is zero.
No sign of an individual weight, condition on raw clocks,
or one-spill/two-growth hypothesis is required.
A separate useful consequence is that a literal coordinate
three-plane \(F_4\) is impossible in any real width-nineteen
ordinary order-twelve candidate.
This narrows cyclic \((5,7)\), not the unrestricted **19–21**
stage interval.

Use grade equal to rooted size minus one, \(C=\operatorname{diag}(c)\)
and \(P_j\) for ordinary scalar polynomials through degree \(j\).
A site is called active if its physical \(\ell\)-read is nonzero,
and quiet otherwise. A site is living if \(b_i\ne0\), raw otherwise.
Write \(I\) for all active sites and \(m=|I|\).
The \(\ell P_{10}{\boldsymbol1}=0\) test is genuine from
\(\ell\in L_1\), and every active pool is individually
nonzero by the distinctness premise. Thus \(m\ge12\).

## 1. All true quartics are literally quiet and raw

The true adjoint ranks are minimum:
\(L_j=\ell P_{j-1}\) through \(j=5\) by exact \(W\),
the independent true marks and strict backward growth.
The
[minimum fifth-word quiet-tail theorem](../erk12-nineteen-minimal-fifth-repeat-quiet/README.md)
implies that all quiet living sites have clock one.
There is at least one: if none, all ordinary weight is
supported on the individually distinct active clocks
and the
[exact four-cost reverse-word fold](../erk12-nineteen-minimal-sixth-two-escape-folded-reverse/README.md)
excludes the tableau. Its assumptions here are exactly
minimum \(L_1,\ldots,L_4\), the nonzero actual
terminal weight, support of \(b\) on the active sites
and at least seven distinct singleton active labels.
The terminal weight is nonzero by the real width-eighteen
exclusion; no integer or sign assumption on \(b_i\)
is made. This use of the fold is a paid linear comparison,
not ordinary reversal.

There is no nonzero scalar model on a quiet-supported
genuine vector through grade five. For such a vector of
model \(p\in P_5\), the true grade at most eleven
test against \((1-C)p(c)\) is zero numerically,
while its scalar integral is
\(\int_0^1(1-X)p(X)^2\,dX>0\) if \(p\ne0\).
This uses only the quiet living unit property.

The actual
[cyclic high numerical flag](../erk12-nineteen-high-pure-rank/README.md#1-adjoints-and-exact-degree-caps)
has \(\operatorname{Ann}(E_{10-j})=\ell P_j\)
for \(0\le j\le4\).
In particular for a true \(u\in F_4\),
\(\ell\odot u\) lies in \(\ell P_4\) by \(1+4+6=11\).
Its active values match a polynomial \(p\in P_4\).
Then \(p(c)-u\) is genuine grade four and supported
quiet, so the preceding moment says \(p=0\).
Thus \(F_4\) is pointwise zero on all active sites.
Also \(b\odot u\in W\) by \(4+6\le11\),
so \(F_4\) is zero on every quiet living site
as well. Since pure vectors are anchored
at physical origin, \(F_4\) is supported
only on raw quiet nonorigin coordinates.

For later use, the true quiet pure space
\(K=F_6\cap\mathbb R^{I^c}\) is precisely
the quiet subspace with zero origin read and
zero \(b\)-read. Indeed every quiet coordinate
axis is in actual \(E_6=\ker(\ell P_4)\).
For a quiet column with those two zero reads,
its scalar model \(p\in P_6\) vanishes at zero
and pairs to zero against \(P_5\): all
ordinary pools on quiet living sites are at
one. Write \(p=Xq\) and test with \(q\in P_5\)
to get \(p=0\) by real positivity.
Conversely a true pure has both zero reads.
The resulting \(K\) is invariant under the
physical clock \(C\). In particular it contains
all quiet raw nonorigin coordinate axes.

## 2. Exact active rational interpolation and the quartic rank

Let \(H(X)=\prod_{i\in I}(X-c_i)\).
Write the actual \(\ell\) entries on the active sites as
\(\ell_i=R(c_i)/H'(c_i)\).
Such an \(R\) can initially be interpolated with
degree at most \(m-1\); the true \(\ell P_{10}\)
moments remove its top eleven coefficients,
one at a time by multiplying by \(1,X,\ldots,X^{10}\)
and taking the top Lagrange functional.
Thus \(\deg R\le m-12\), and no \(R(c_i)\) is zero.
Similarly the active restriction of \(E_6\)
consists exactly of \(P_{m-6}/R\) evaluations:
the genuine \(\ell P_4\) marks remove the top
five numerator coefficients. This is purely a
numerical restriction on the active sites.
For a true \(u\in F_5\), its \(C\)-mark is also
true \(E_6\). The numerator comparisons therefore
give \(\deg(Ru|_I)\le m-7\). Indeed \(XP\) for
a numerator \(P\in P_{m-6}\) still has degree
below \(m\), so a further degree drop is necessary.

The projection of \(F_5\) to \(I\) meets \(P_5(c)|_I\)
trivially: otherwise \(p(c)-u\) gives the prohibited
quiet scalar model of grade five.
Since \(R P_5\subset P_{m-7}\) has rank six,
it follows
\[
           \dim(F_5|_I)\le m-12,\qquad
           \dim(F_5\cap\mathbb R^{I^c})\ge17-m.
\]
In fact \(\dim(F_5|_I)>0\), because otherwise
\(F_5\subset K\subset F_6\) would be a true
invariant intermediate, disallowed by the
[forward outgoing Hermite gain](../erk12-eighteen-two-ghost-f6seven-k2-complete/README.md#1-the-small-clock-spread-would-contain-an-invariant-forward-intermediate):
the grade-six gain is two but must be at least
three. This excludes \(m=12\).

The true low pure floor \(f_3\ge2\) follows, for
example, as in the
[quadratic-defect argument](../erk12-nineteen-minimal-sixth-r2-one-escape-fourth-rational/README.md#3-a-zero-residue-the-only-leftover-pole-shape).
The ranks \(f_4,f_5\) must strictly exceed the
previous ones: equality would make the previous
space invariant by the genuine clock mark,
contradicting the same Hermite intermediate
test (at \(n=4,5\)). Hence \(3\le f_4\le4\).
At least \(f_4\) raw quiet nonorigin slots and
one quiet living slot are required, so \(m\le15\).

If \(f_4=4\), then \(m\le14\).
For \(m=14\) there are at most four usable
raw quiet positions. Thus \(F_4\) is their
literal coordinate span, an invariant space.
For \(m=13\), the actual nonzero active
\(F_5\) rank is exactly one, so the quiet
portion of \(F_5\) has rank four and
equals \(F_4\). The true \(CF_4\subset F_5\)
stays quiet, making \(F_4\) invariant
again. Either would violate the gain
\(f_5-f_4=1<\lfloor5/2\rfloor\).
Thus \(f_4=3\), and strict pure growth
and the low floor give \(f_3=2\).

## 3. A literal quartic coordinate three-plane is impossible

The following argument also works without
a backward or active-chart hypothesis.
Suppose the actual \(F_4\) is the literal
span of three coordinate axes. These are
raw because their ordinary model is zero,
and are nonorigin by anchoring.
The real width-eighteen floor excludes an
actual literal duplicate (merge it causally
into its earlier identical row), or a raw
row whose outgoing column is zero.
Every row outside the three axes is honest
through grade four. Such a row in physical
positions at most four must have clock zero:
the true fourth chain \(A^4\mathbf1\) is zero
there, and its model is \(c^4/24\).

The three raw axes must therefore be
physical 2, 3, 4. If physical 2 were
honest its zero-clock row would be an
origin duplicate. In particular \(c_2\ne0\)
and \(d_2=-c_2^2/2\ne0\) for the actual
\(d=Ac-c^2/2\in F_2\).
If physical 3 were honest its zero clock
and quadratic exactness would force
\(A_{32}=0\), then \(A_{31}=0\); again
a duplicate. If physical 4 were honest
its zero-clock row would annihilate
the original \(E_3\) restriction on the
first three physical sites.
If \(A_{32}\ne0\), the true \(1,d,Ad\)
are independent there, since
\((Ad)_3=A_{32}d_2\ne0\).
If \(A_{32}=0\), the three actual
clocks \(0,c_2,c_3\) are distinct
(otherwise stage 3 literally repeats
1 or 2), so \(1,c,c^2\) suffice.
In either case the honest fourth row
would be zero.

On any honest row, its taps into the
three raw axes annihilate \(F_3\) because
\(A F_3\subset F_4\) truly. This is a
fixed one-dimensional line since \(f_3=2\).
Write the taps as \(s_i u\) for one
fixed vector \(u\) on those axes.
Some honest row has a nonzero clock
(the genuine \(b c=1/2\) and the
three raw weights force it).
At the first such row, all earlier
honest clocks are zero.
Its exact \(Ac=c^2/2\) forces the
first raw moment \(\mu_1=\sum u_jc_j\)
nonzero. Thus if physical 5 were
zero, its same exact first moment
would force \(s_5=0\), then its
only other source is original
origin and its zero row sum makes
a duplicate. Therefore
\(a=c_5\ne0\).

Now physical 6 has only one
preceding nonzero honest clock \(a\)
and the same raw tap line.
Put \(t=c_6/a\), \(p=A_{65}/a\),
and \(q=s_6/s_5\) (with \(s_5\ne0\)
by the first moment).
For \(j=1,2,3\), the true degree-four
scalar primitives at stage 5 calibrate
\(s_5\sum u_i c_i^j=a^{j+1}/(j+1)\).
At stage 6 the same primitives give
\[
    p+q/2=t^2/2,\qquad p+q/3=t^3/3,\qquad
    p+q/4=t^4/4 .
\]
Subtracting consecutive equations
gives \(3t^2(t-1)^2=0\).
At \(t=0\) one has \(p=q=0\)
and the row is a literal origin copy;
at \(t=1\) one has \(p=0,q=1\)
and the row literally copies physical 5
(the remaining origin tap agrees by row sum).
Thus this coordinate three-plane is impossible.

In the cyclic chart, if only three
usable raw quiet nonorigin slots exist,
they span \(F_4\), just excluded.
Consequently at least four are needed.
With at least one quiet living site
this further rules out \(m=15\).
At \(m=14\), the five quiet slots
are precisely four raw nonorigin and
one living unit; no quiet origin is
possible. At \(m=13\) either four
or five such raw slots are possible.
If the origin is quiet, it is raw
and not counted: then there are exactly
four usable raw slots and one quiet
living unit. These are necessary
counts only.

## 4. Physical placement with exactly four usable raw slots

When there are four usable raw quiet
nonorigin slots and \(f_4=3\),
\(F_4\) has nonzero read somewhere
on each of the four: otherwise it
would be the forbidden coordinate
three-plane. Its complement in
physical rows is honest through grade
four. The proof at physical 2, 3, 4
in §3 therefore puts those three
among these four raw slots.

Let \(j\) be the fourth raw slot.
If \(e_j\in F_3\), then \(A e_j\)
lies in actual \(F_4\) and has
zero read on all honest positions.
If \(j>6\), it is already the latest
raw slot, so strictness forces its
whole column to vanish. Its \(b\)
read is zero; deletion contradicts
the explicit width-eighteen floor.

Otherwise \(e_j\notin F_3\).
The row annihilator of \(F_3\)
among the four raw coordinates
has rank two. The constraint that
its \(j\)-tap vanish cuts that
rank by one (otherwise \(e_j\)
would lie in \(F_3\)). If \(j>6\),
both physical 5,6 are honest and
can only use this same one-dimensional
raw tap line with \(j\)-coordinate
zero. They cannot both have clock
zero: each is either \(\ell\)-active,
with distinct active clocks, or a
quiet living unit, since all usable
raw nonorigin slots are accounted
for. Hence their first nonzero
clock calibrates a nonzero first raw
moment, because there are no
nonzero prior honest clocks.
If \(c_5=0\), this would force a
literal origin duplicate at row 5.
If \(c_5\ne0\), the same three
exact scalar equations of §3 force
row 6 to duplicate 1 or 5.
Either way \(j>6\) is impossible.
Thus \(j=5\) or \(6\), as asserted.

## 5. Paid squares remove thirteen sites and leave only one active head

For a true \(u\in F_5\) write its active reads as \(P_u/R\),
with numerator in \(P_{m-7}\) as in §2.
The true products \(uv\) have grade ten and thus belong
to \(E_{10}=\ker\ell\). On the active projections this is
exactly the numerical evaluation room \(P_{m-2}/R\),
by the single top Lagrange functional.
Consequently for each \(u,v\in F_5\),
\[
         P_u P_v=R Q_{uv}+\lambda_{uv}H,
                   \qquad Q_{uv}\in P_{m-2}.                 \tag{1}
\]
Here \(P_uP_v\) and \(R Q_{uv}\) both have degree at
most \(2m-14\). For \(m=13\) the degree is strictly
less than \(m\), so the multiple of \(H\) is zero.
For \(m=14\) the degree is exactly bounded by \(m\),
so it is a scalar multiple. This is a true grade-ten
product comparison, not a promotion of \(F_5\) into
a lower-grade observer.

For \(m=13\), \(\deg R\le1\). If it is affine,
the square identity implies \(R\mid P_u^2\), hence
\(R\mid P_u\) since it is a nonconstant linear
polynomial. The resulting degree at most five
fitted pure \(P_u/R\) is prohibited unless it is
zero. If \(R\) is constant, then a nonzero \(u\)
active fit has degree exactly six by §2. Its
square has degree exactly twelve and nonzero
top Lagrange read on the thirteen sites, contrary
to its true \(\ell\)-annihilation. In both cases
the active \(F_5\) projection would be zero,
already contradicted in §2. Thus \(m\ne13\).

At \(m=14\) this active rank is at most two by §2.
It cannot equal two:
* If \(R\) is constant, the projection has a
  basis of degrees six and seven, since it
  meets \(P_5\) trivially. Their product has
  degree thirteen and nonzero top barycentric
  \(\ell\)-read, impossible by the true product.
* If \(\deg R=1\), rank two would allow a
  nonzero numerator \(P_u\) of degree at most
  six. On its square in (1) both terms have
  degree less than fourteen, so \(\lambda=0\).
  As before \(R\mid P_u\) would give the
  prohibited grade-five polynomial fit.
* If \(\deg R=2\), projection of the active
  numerator space into \(\mathbb R[X]/(R)\)
  is injective: divisibility by \(R\) would
  again give a polynomial fit of degree at
  most five. If that space has rank two it
  surjects onto this two-dimensional quotient,
  including when \(R\) is inseparable or has
  a nonreal pair. But by (1) every product of
  two residues belongs to the **one** line
  spanned by the residue of \(H\). Taking a
  representative of \(1\) times each of \(1,X\)
  contradicts that one-dimensional bound.
  No ordering or squarefreeness of \(R\) is used.

Thus the real active \(F_5\) rank is exactly one.
Its quiet kernel has dimension four and is
supported on the true four literal raw axes:
\(b\odot F_5\in W\) by \(5+6=11\), so its
quiet living read is zero. Call this actual
grade-five coordinate space \(U\).
There is a genuine \(h\in F_5\) with
\(F_5=U+\mathbb R h\), and \(h\) has nonzero
active values on at least seven different
clocks because its numerator degree is at
most seven. Thus \(h,Ch\) have independent
active projections and
\[
             F_5+CF_5=U+hP_1,\quad \dim=6 .
\]
There is only the one-spill branch. Its entire
invariant \(F_6\) core is already \(U\):
a single-clock \(F_6\) vector has active numerator
degree at most eight, so vanishing at all but
at most one of fourteen distinct sites would make
its active projection zero. Its quiet pure part
is then in \(U\) since there is just one quiet
living site, with nonzero \(b\), and active origin.
Thus an extra localized pure, even an early one,
cannot be substituted for the remaining spill.

## 6. The actual quiet unit is late and inert

Let \(j\) be the unique quiet living unit, a literal
\(E_6\) axis. All raw quiet axes are already among
physical 2–6. If \(j<14\), the actual final six
positions would all be active at distinct clocks,
forbidden by the
[paid cyclic six-tail proof](../erk12-nineteen-six-pure-cyclic-tail/README.md#2-six-distinct-active-tail-clocks-are-impossible-including-raw-rows).
Its terminal is nonunit in that case since the
terminal is living and active. That proof uses
only the true \(L_1,\ldots,L_5,W\), not \(f_5=6\).

If there are at most four successors of \(j\),
the true \(\ell P_3 A e_j=0\) and their distinct
active clocks give \(A e_j=0\).
If \(j=14\), the only possible nonzero advance
is a multiple of the five-site \(\ell\)-barycentric
column on 15–19. The four leading reverse pivots
of the same source are all paid by the final five
active sites (the \(k\)-th uses only the first
\(k+1\) reverse rows, \(1\le k\le4\)).
They make each subsequent Newton advance on that
five-site column nonzero, ending at the nonzero
ordinary terminal. This would give \(bA^5e_j\ne0\),
whereas the true five-cost read at the unit
\(E_6\) axis gives \(bA^5e_j=b_j(1-c_j)^5/5!=0\).
Thus \(A e_j=0\) also in that case.
This does not license deleting the living \(j\).

Its genuine grade-six model is a nonzero multiple
of fixed \(F=XD\) by the original unit moment test.
In particular the original identities
\((C-I)e_j=0\) and \(A e_j=0\) give two
different scalar aliases through grade seven,
with models \((X-1)F(X)\) and \(JF(X)\) after
common normalization. The latter has nonzero
read at one (\(b_j\) up to nonzero scale);
the former has zero. Thus the two-dimensional
anchored \(P_7\) alias budget is exhausted.
Since the true \(E_7\) has rank fifteen, this
also gives \(f_7=15-8+2=9\). The late unit
restriction does not assert a complete
one-spill exclusion.

[DistinctActiveBudget.lean](DistinctActiveBudget.lean)
checks rank/occupancy arithmetic, product degrees and an integer
certificate for the opening's eliminated polynomial on stock Lean.
The true graded projections and causal proof are written.
