# Real eighteen-stage ERK12 with minimal backward rank must have a zero output weight

**Scope.** Let the actual tableau be strict, real, of rooted order
at least twelve, and have eighteen physical stages. In the notation
of the [paid order-twelve proof](../../lower-bounds/paid-beta/05-PAID-ORDER-TWELVE.md),
if the genuine backward space \(L_5\) has dimension four, not
all output weights can be nonzero. Arbitrary clock coincidences
are covered, including a noninitial clock zero and repeated clock
one at the physical terminal. This does not settle the rank-five
backward branch, or any zero-weight case.

Use grade = rooted tree size minus one, \(C=\operatorname{diag}(c)\),
\(Y=I-C\), \(B=\operatorname{diag}(b)\), and \(d=Ac-c^2/2\).
Write \(P_j\) for polynomials of degree at most \(j\).
All polynomial integrals are formal primitives. Pure/clock budgets
are those of genuine order twelve, i.e. through grade eleven.

## Exact rank and the invariant core

Assume every output weight is nonzero. By the
[all-live pure rank argument](../erk12-eighteen-no-core/README.md),
\[
 f_5=5,\qquad f_6=6,\qquad F_6=F_5+CF_5,\qquad
 \operatorname{Ann}(E_6)=BF_5.
\]
In particular, if its maximal clock-invariant core is zero, the
same reference closes the tableau. In the genuine rank-one growth
write
\[
 F_5=U+wP_{r-1}(c),\qquad F_6=U+wP_r(c),\quad r=5-\dim U ,
\]
with the physical invariant core \(U\) and a head gauged to an
arbitrary clock-invariant complement. The quotient has at least
\(r+1\) **effective** labels, by the \(F_6/U\) rank. Effective
means that the head is nonzero modulo \(U\) on that clock fibre;
it does not refer to a pooled ordinary weight.

If \(\dim L_5=4\), strict dual growth gives \(bA=bY\) and
\(\dim L_j=j-1\) for \(j\le5\). Since \(b_{18}\ne0\),
strictness gives \(c_{18}=1\). Put \(h=2bYA-bY^2\).
The [reverse rank-one lemma](../../lower-bounds/proof-dependencies/pass0045_q6_odd.md)
at the end of its first complete chronology calculation excludes
clock invariance of \(L_2=\langle h\rangle\) with exactly these
ranks. Its hypotheses are the displayed exact true reverse ranks,
\(bA=bY\), and ordinary scalar moments through degree eight,
not seventeen-stage width or absence of zero weights. The
strong Hermite gain likewise prevents invariance at \(L_3,L_4,L_5\):
for \(L_j\) use its outgoing paid primitives through input
degree \(j\) when \(j=3,4\), or the incoming gain into \(L_5\)
from \(L_4\) using degree four. At least two failed nonzero
marks for the bound follow from the fixed scalar moments:
if all but possibly one matched the base, spectral masks would
put the nonzero weighted scalar polynomial \(y(y-a)b\) (or
\(yb\)) in the pure dual, contradicting the fixed degree-two
Hilbert Gram. Thus \(h\) has at least five active labels, and
\(L_5=hP_3(c)\).

Project these four shifted rows into \(BF_5/BU\).
Successively comparing a one-clock shift lowers the degree bound
each time: one compares degrees at most \(r\) on at least \(r+1\)
effective labels. A nonzero projection of \(h\) must therefore
have degree at most \(r-4\). If its projection is zero then
\(h\in BU\), impossible since an invariant space of dimension
at most four can supply at most four distinct components for
any one of its members, by diagonal interpolation.
Hence \(r\ge4\). The \(r=5\) case was excluded above.
Therefore \(U=K u\) is one eigenline at a single clock \(\theta\),
\(r=4\), and
\[
             h=\kappa B w+\mu B u,\qquad \kappa\ne0.
\]
The only eigenrows in \(\operatorname{Ann}(E_6)\) lie in \(BU\):
a nonzero head polynomial of degree at most three cannot isolate
one of at least five effective labels. In particular, any
physical same-clock contrast supported there is subject to this
one-dimensional bound. From \(d,Cd,C^2d,C^3d\in F_5\) by
the same successive degree comparisons, \(d\) either is in
\(U\) or is itself a valid head. Physical \(d_2\ne0\) by
the width floor and literal first-row duplication.

## 1. The original quadratic defect is itself a head

Use \(w=d\) in this subcase. From \(d^2,Cd^2\in F_5\),
\[
                  d^2=\alpha u+G(c)d,\qquad \deg G\le2 .
\]
There are effective head marks outside \(\theta\), so \(G\ne0\).
There exists a nonzero-clock physical site outside the supports
of both \(u,d\): otherwise, subtracting the true \(bd\)-moments
from the ordinary rule for \(G\) would leave it supported only at
\(0,\theta\). Test \(X(X-\theta)X^j\) for \(0\le j\le3\);
the nonsingular rational \(X\)-Gram would force \((X-\theta)G=0\).
The paid degrees suffice. At such an actual nonzero stage all
\(F_6=U+dP_4\) are zero. Use the same test argument if additional
dormant stages carry \(G(c)=0\); these do not impair the cut.

If \(f_4=3\), then \(F_4=dP_2\), \(\alpha=0\), and the
[no-core three-moment exit](../erk12-eighteen-no-core/README.md#the-remaining-real-clock-pole-two-actual-causal-ends)
applies literally. Namely \(G(c)-d\) vanishes at all
\(d\)-active rows. Before the first true nonzero stage outside
both supports, its only possible nonzero-clock discrepancy is on
the core label, where \(d=0\) is already exact through grade
four. If any such discrepancy occurs earlier, the earlier
\(J[XG](\theta)=0\) and the later two tests after masking
\(X-\theta\) give the same positive quartic determinant.
If there is no such earlier discrepancy, the straightforward
three primitive tests suffice. No individual core amplitude is
assumed equal.

Suppose \(f_4=4\). Then \(F_4=U+dP_2\) by one-clock comparison
and dimension. There are at least six effective marks: at exactly
five, \(F_6=U+dP_4\) would be invariant and the Hermite gain
would give \(f_7\ge9\), against \(\dim E_7\le14\). As in the
[previous rank proof](../erk12-eighteen-no-core/README.md),
\(P_6(c)\cap F_7\) has dimension at most one by the true
anchor and five fixed moments, so \(9+7-1=15>14\).
It follows that the supported product \(ud\in F_6\) lies in
\(U\): on the quotient, its degree-four head may not isolate
one of at least six effective labels. Thus \(d\) is uniform
on the nonzero support of \(u\).

* If \(\alpha\ne0\), the displayed quadratic equation makes
  \(u\) **constant on its nonzero support**. In fact that
  support has exactly two rows: \(bu=0\) requires at least
  two, and on it \(1,u,d\) are constant, so a third row
  would give two independent localized relations in
  \(\operatorname{Ann}(E_6)\), whereas only \(BU\) is available.
  Its genuine grade-four indicator lets us clear
  \(C^k(G(c)-d)\) on those two rows as a numerical vector with
  unchanged model, for \(k=1,2,3\). This true grade-five
  cut gives the usual three independent primitive tests.
* If \(\alpha=0\), every \(d\)-active stage matches \(G\).
  If \(u\) is constant on its support the same indicator
  argument applies. If \(d\) is nonzero there, or
  \(G(\theta)=0\), every possible core predecessor already
  matches and no correction is needed. Thus the remaining
  case has **varying** nonzero \(u\), \(d=0\) on its
  support, and \(G(\theta)\ne0\).

In this last case there is a genuine endpoint model. If
\(u_{18}=0\), then \(h_{18}=0\) implies \(d_{18}=0\);
thus \(e_{18}\in E_6\) by the full annihilator. Its model,
normalized to be 1 at \(X=1\), is
\[
 H_6(X)=X D_5(X)\ \,/D_5(1),\qquad
 D_5\propto -42+840X-5040X^2+12600X^3-13860X^4+5544X^5 .
\]
This is just the fixed endpoint moment vector: for a model at
1 subtract consecutive clock moments, and factor \(X\) to
obtain the degree-five orthogonal line for \(X(1-X)\,dX\).
Also the terminal trace evaluated on two different \(u\)
readings at \(\theta\) forces \(H_6(\theta)=0\).

If instead \(u_{18}\ne0\), then \(\theta=1\). Because
\(u\) varies on its support and all weights there are nonzero,
take a genuine numerical vector \(k\) supported there with
\(Bu\cdot k=0\) but \(b\cdot k\ne0\). It is in \(E_6\):
\(BdP_3\) sees nothing there and \(BU\) was cleared. Its
model has all the same endpoint moments up to a nonzero common
scalar, so is a nonzero multiple of the same \(H_6\).
This does **not** make \(e_{18}\) an available marker.

In either case on the physically unaffected rows the true
trace is \(H_6(c)=T(c)d\), \(\deg T\le4\).
All \(d\)-active labels are actual singletons of that activity:
at a common such mark their \(d=G(c)\), \(u=0\), and their
difference would be an eigenrow independent of \(BU\).
The ten true vanishing moments of \(bd\) give at least
eleven such labels. Thus \(H_6=TG\) as polynomials,
so \(G\) is a quadratic factor of \(H_6\) with simple roots.

At the first nonzero stage outside both supports, of clock
\(x\), either all earlier discrepancies already vanish after
multiplication by \(X\) (regular three-moment exit), or the
single nonzero \(\theta\) has been seen. Mask \(X-\theta\)
and use the two actual tests with models
\(X(X-\theta)G\), \(X^2(X-\theta)G\).
Their advances vanish and are pure-error free at this row,
so both corresponding primitives at \(x\) must vanish.
Here \(\theta\) is a nonzero root of \(D_5\) or is 1,
\(G(\theta)\ne0\), and \(x\) is a nonzero root of \(D_5\)
or is the exceptional endpoint 1 itself. This includes
\(x=\theta\) if permitted by the physical reads.
The complete split at 43 has \(D_5\) roots \(2,9,22,35,42\).
All 390 required sums of the two squared primitive residues
are nonzero (unscaled total product 5), as checked by the
exact replay. The denominator 42 and all primitive denominators
are units at 43. The complete product is symmetric in the
fixed split roots, hence its nonzero reduction proves the
required characteristic-zero nonvanishing. This closes the
varying-core case without making an endpoint coordinate
unsupported or a ghost tap vanish.

## 2. The original quadratic defect lies on the invariant core

Since \(d^2\in F_4\) is supported on \(\theta=c_2\ne0\),
the degree-three head cannot isolate that fibre (at least
five effective labels). Thus \(d^2\) is proportional to \(d\)
and we can normalize \(d=d_2 s\), a literal indicator.
In this case no endpoint marker at numerical one is needed.

The paid row \(Bd\) lies in \(\operatorname{Ann}(E_9)\)
and is independent of the multiclock \(h\) and its first
three products by \(C\). Independence at every prefix of
these rows follows because a degree-at-most-three multiplier
of \(h\) cannot isolate one label out of at least five.
The exact upper bounds for \(\dim E_7,E_8,E_9\) are
therefore \(14,15,16\), respectively. They are attained:
\(E_6=13\) and the numerical space does not plateau there.
Indeed if \(E_6=E_7\), both \(A,C\) preserve it; the
actual \(h\) is in its annihilator and the nilpotent
quotient argument for \(h=2bYA-bY^2\) would put \(bY\)
in that annihilator, contrary to its read on 1.
For the other two steps, the exact annihilators
\(\langle Bs,h,Ch,C^2h\rangle\) of \(E_7\) and
\(\langle Bs,h,Ch\rangle\) of \(E_8\)
are noninvariant by their next shift.
Likewise \(\operatorname{Ann}(E_6)=Bs+BwP_3\)
has one clock increment, hence is noninvariant.
Thus in each of the three steps the \(C\) advance alone
fills the available numerical room, giving the actual spans
\[
              E_j=P_j(c)+K s+wP_{j-2}(c),\qquad 6\le j\le9 .
\]
No polynomial separation beyond grade six is asserted.

The paid row \(h\circ s\) kills \(E_7\): multiply a
grade-seven test by the actual pure grade-two \(s\).
It is supported on \(\theta\). As the only eigenrow there is
\(Bs\) up to scale, this makes \(w\) uniform on the actual
dirty support, from \(h=\kappa Bw+\mu Bs\).
Subtract its common value times \(s\) to get \(w=0\) on the
dirty support. Then their \(E_6\) values all match, so
at most two such sites are possible by the one-dimensional
eigenrow bound; \(bs=0\) requires exactly two.
In particular this is a literal pair but **either** member
can be at the actual terminal. No terminal purity is assumed.

Let \(v=As\). It is a genuine cubic pure, and from
\(C^2v\in F_5\) it has head degree at most one:
\(v=a s+wQ_1(c)\), \(\deg Q_1\le1\).
At physical 2, strictness and \(w_2=0\) give \(a=0\).
The vector \(v\ne0\): if zero, the one-dimensional
\(\langle s\rangle\) would be invariant under \(A,C\)
and contain \(d\); the standard diagonal-partial-inverse
argument would put \(c\) in it, impossible as \(bs=0\)
but \(bc=1/2\).

### Unique physical origin marker and the leakage comparison

The **literal origin axis** \(e_1\) belongs to \(E_6\):
every element of \(BF_5\) vanishes at physical origin
by original zero-model anchoring. Write its actual pair as
\[
                e_1=P_*(c)+a_*s-w Q_4(c),\qquad \deg Q_4\le4 .
\]
The model has \(P_*(0)=1\) and
\(\int X^j P_*=0\) for \(1\le j\le5\).
For monic Jacobi polynomials \(J_j\) orthogonal under
the weight \(X\,dX\),
\(P_*\) is proportional to \(J_5\) or to
\(J_6+\tau J_5\). Let \(R=XP_*\). Because \(Ce_1=0\),
\(R(c)\) equals a pure combination of \(s\) and
\(wP_5(c)\), with head coefficient \(XQ_4\).
The formal kernels of the displayed spanning maps for
\(E_7,E_8,E_9\) have dimensions 1,2,3 respectively:
subtract their true ranks from \(8+1+6\),
\(9+1+7\), \(10+1+8\).
They are exactly generated by this relation and the
permitted formal shifts \(R,XR,X^2R\) (head parts shifted
alongside; the \(s\) shift uses \(Cs=\theta s\)).
The known relations are independent because their scalar
polynomial parts have distinct leading degrees. In particular
the head has at least eight effective labels.

For each \(k=0,1,2,3\), the actual \(v w C^k\) is pure
of grade at most eight (\(w C^k\) was genuinely grade
five). In its \(E_8\) representation adjusted by the
two known relations, write the scalar part \(Xg_k\).
It has the literal anchor and four moment tests
\(\int X g_k X^j=0\), \(0\le j\le3\):
head and core terms in the chosen \(E_8\) bank really have
grade at most eight, so these tests are paid. The consecutive
actual equality between the products in \(E_9\) gives
\(g_{k+1}\equiv Xg_k\pmod{P_*}\).

* If \(\deg P_*=6\), use the degree-eight and degree-seven
  relations \(XR,R\) to remove those two scalar degrees,
  so \(g_k\in\langle J_4,J_5\rangle\) by its four
  moments. Modulo \(J_6+\tau J_5\), multiplication of
  \(J_4\) by \(X\) has a nonzero \(J_3\) coefficient,
  whereas multiplication of \(J_5\) stays in the two-plane
  and has nonzero \(J_4\) coefficient. Thus staying in the
  plane for two successive shifts forces a zero remainder.
* If \(\deg P_*=5\), the head coefficient of \(R\) has
  genuine degree five (else the degree-six \(R\) would be
  an impossible polynomial in \(F_6\)). Only the degree
  seven and six **scalar** terms can be eliminated without
  leaving the paid head room. Thus \(g_k=A_k X^7+P_4\).
  On dividing it by \(J_5\), the remainder is in
  \(\langle J_3,J_4\rangle\) since the quotient has
  degree at most two and the first three moments remain
  zero. The same three-term recurrence gives zero
  remainder after the two-shift test. If \(g_k\) itself
  is divisible by \(J_5\), its fourth moment kills the
  quadratic coefficient of that quotient (the fixed
  fifth monic norm is nonzero); the result would have
  degree at most six and hence at most four in the chosen
  scalar gauge. It is therefore zero.

Both recurrence subdiagonal coefficients are the ratios of
nonzero fixed rational Jacobi norms. Apply the comparisons to
\((g_0,g_1,g_2)\); the congruence then also kills \(g_3\).
The chosen scalar representative is zero in every case, so
each product is \(w\) times a polynomial of degree at most
six (its \(s\) coefficient is zero at physical 2).
Comparing three successive shifts on the eight effective
marks shows
\[
                      v_i=P_3(c_i)\quad\text{on all }w_i\ne0,
                       \qquad\deg P_3\le3 .
\]
Here \(P_3\) denotes a nonzero *particular polynomial*,
not a polynomial space.

### Two paid primitives of an actual factor of the origin model

On the head, \(P_*(c)=w Q_4(c)\) by the true origin model.
Together with \(v=wQ_1(c)=P_3(c)\) this implies the exact
polynomial identity \(P_* Q_1=P_3 Q_4\) (degree at most seven,
at least eight different labels; no division at a zero).
If \(Q_1\) is constant or does not divide \(P_3\),
then \(P_3\mid P_*\), and take the actual head read \(v\).
If \(Q_1\mid P_3\) and its root also roots \(Q_4\),
again \(P_3\mid P_*\). Otherwise put
\(W=P_3/Q_1\), of degree at most two. Then \(W\mid P_*\)
and \(w=W(c)\) on every head stage, **including** the root
of \(Q_1\), because the actual \(P_*=wQ_4\) has
\(Q_4\ne0\) there. Take the actual head read \(w\).
Thus we have in either case an actual pure vector \(f\),
zero on the mask and off the head, matching a nonzero
polynomial factor \(P\mid P_*\) of degree at most three
at every head stage. Both \(Cf,C^2f\) are paid in \(F_5\)
(using grade three for \(v\), or literal head shifts for \(w\)).

Take \(C(P(c)-f)\) with its mask value cleared by the true
\(s\in F_2\). It cannot vanish identically: its nonzero
model \(XP\) would contradict grade-five separation.
At its first nonzero read of clock \(x\ne0\), off mask
and head, \(P(x)\ne0\) and \(P_*(x)=0\) by the real
origin model. Both this cleared input and its once-more
clock-multiplied version vanish on all predecessors, and
their advances are exact at this site through grade six.
Hence \(J[XP](x)=J[X^2P](x)=0\).

For \(\deg P\le1\) these two tests themselves contradict
the anchored two-by-two Gram. For \(\deg P=2,3\):
* If \(P_*\) has degree five, the full fixed \(J_5\)
  split modulo 2267 has roots \(412,790,1234,1300,1419\).
  All 50 ordered omitted-root / selected-factor tests are
  nonzero as sums of squared primitive residues.
* If \(P_*\) has degree six, adjacent Jacobi coprimality
  gives \(J_5(x)\ne0\). The selected factor divides the
  exact quintic
  \[
   [J_5(x)J_6(X)-J_6(x)J_5(X)]/(X-x).
  \]
  After rescaling \(X=xZ\), the two primitive moments
  force the monic quadratic
  \(Z^2-6Z/5+3/10\), or the monic cubic
  \(Z^3+A Z^2-(6A+6)Z/5+3A/10+2/5\).
  Primitive polynomial division gives, for the quadratic,
  remainder equations of degrees 9 and 10 in \(x\) after
  removing only powers of the nonzero \(x\); their exact
  gcd is 1. For the cubic the three pairwise resultants
  eliminating \(A\) have degrees 51,54,57 in \(x\) and
  exact common gcd proportional to \(x^9 J_5(x)^3\).
  These are not available roots. No assertion of a sufficient
  projection equation or any sign of a clock is made.

All finite arithmetic is reproduced by `python3 replay.py`
(using SymPy for exact rational resultants, tested with
python-flint). The stock Lean file separately checks both
full split-prime inventories. These do not formalize the
graded tableau argument. The real ordering is needed only
for the prior no-core exit and the rank-three-quartic
boundary determinant in §1; the new fixed/pencil certificates
are algebraic over characteristic-zero fields.
