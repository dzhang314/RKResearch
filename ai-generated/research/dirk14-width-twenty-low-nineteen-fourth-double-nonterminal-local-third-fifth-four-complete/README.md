# Complete the nonterminal local-third case at fifth pure rank four

**Theorem (exact real chart).** There is no original real
ordinary lower triangular twenty-stage method of order
fourteen with genuine ranks
\[
 (e_6,e_7,e_8,e_9,e_{10},e_{11},e_{12})=(12,14,15,16,18,19,20),
\]
fifth pure rank \(f_5=4\), non-clock-one literal terminal
\(c_s\ne1\), three-dimensional invariant adjoint core
\(U\subset M_4\), and \(K=M_3\) supported on just one
clock. Grade is rooted size minus one and
\(M_j=\operatorname{Ann}E_{13-j}\).
This is not the remaining \(f_5=3\), the original
clock-one branch, a nonlocal \(K\), or an unrestricted
rise of the real 20–21 stage interval.

The [terminal-core fold](../dirk14-width-twenty-low-nineteen-fourth-double-terminal-core-fold/README.md)
already excludes the case where the extra local \(U/K\)
line is at a different clock. In the remaining case the
whole \(U\) is at \(a_*=c_s\), of reflected clock
\(\alpha=1-a_*\ne0\). Its sixth trace equals its
fifth trace, and the same fold forces the genuine
\(q\odot g\notin K\), where \(q=D_2\) spans \(M_2\)
and \(g=Ac^{\odot2}-c^{\odot3}/3\).
We will first locate a separate weighted clock-one axis,
then turn that stage into the actual terminal by an
order-preserving change. This pays the established
forward fixed-band tests on a real full-order tableau.

## 1. A weighted reflected origin and its actual tap

Temporarily use original reflected chronology (last
physical forward row first), lower triangular reversed
transpose \(N\), clock \(Y=1-c\), raw weights \(v\).
The original \(D_1=0\) and \(D_j=N(Y^{j-1}v)-Y^jv/j
\in M_j\) are paid. The literal first reflected
\(v_s\ne0\) (otherwise trim directly), \(q_s=v_s
\alpha^2/2\ne0\), and \(r=Nq-\alpha q\in K\) has
\(r_s=0\). Put \(\lambda=v_s/q_s=2/\alpha^2\);
then the shifted weights \(\widehat v=v-\lambda q\)
have true defects \(\widehat D_1=-\lambda r\) and
\(\widehat D_2=-\lambda\alpha r\).

**Why \(r\ne0\).** At \(f_5=4\), the actual local trace
\(W_5=W_6=W_7=W_8=W_9\) is paid by the terminal-core
fold, §1. Every grade-twelve nonunary product is killed
by \(q\), independently of the unpaid \(q\odot g\)
test. A maximal factor of grade eleven leaves a
scalar linear complement, and grade ten leaves a
scalar quadratic complement by \(C(2)\). Otherwise
group the factors into two of grades at most nine;
the two traces lift to \(E_5\) and their product has
grade at most ten. If \(r=0\), then
\(q^{\mathsf T}A=\alpha q^{\mathsf T}\) in forward
indexing, so \(q\) also kills every grade-twelve unary
extension of an \(E_{11}\) input. This would put
\(q\ne0\) in \(\operatorname{Ann}E_{12}=0\).
Consequently \(K=\operatorname{span}(q,r)\).
This argument is not unconditional when \(f_5=3\).

Let \(\pi\) be the causal quotient by \(U\), \(h=\pi\xi\)
its unique moving head up to scale, and \(a,b\) the
first two distinct proper scalar-live quotient
witnesses as in the [buried-weight proof](../dirk14-width-twenty-low-nineteen-fourth-double-rank-three-buried-weight/README.md).
Both heads there are nonzero. The intermediate
\(K\)-quotient \(\pi_K\) has its one extra removable
\(U/K\) pivot strictly between \(a,b\). Every retained
row at the core clock through \(b\) is scalar- and
head-silent after the full projection. Therefore,
through the intermediate row at \(a\), there are
no earlier nonzero proper scalar entries: the only
extra intermediate line is at \(\alpha\) and starts
after \(a\). In fact the chosen \(\pi_K\) leaves
the \(a\)-row weight itself unchanged.

If \(NK\subset U\), the intermediate scalar
primitive errors for \(x,x^2\) are localized at
\(\alpha\). Their true original errors project from
\(D_2,D_3\in K\), hence vanish; each omitted-input
correction \(-\pi_K N Q_K(vY^j)\) is localized because
\(Q_K\) has image \(K\), where \(Q_K\) denotes the
projection onto its deleted pivot subspace. At \(a\)
these errors vanish. Both actual inputs have zero
strict prefix (weighted origins are killed by \(x\)),
so their two diagonal reads are respectively
\(a/2\) and \(a/3\), a contradiction. Hence \(NK\)
has nonzero moving part. Since \(N M_2\subset K\),
\(\pi Nq=0\), and \(Nr\in M_4=U+\mathbb R\xi\)
has nonzero constant head multiplier. The kernel of
\(\pi N|_K\) is exactly \(M_2\).
The first actual nonzero position \(t\) of \(r\) is
strictly before \(a\) in reversed chronology:
otherwise \((\pi Nr)_a=0\) by causality, contrary
to its constant nonzero multiplier and \(h_a\ne0\).
The position \(t\) is the second \(K\) pivot, since
the first is the literal terminal \(s\) on \(q\).

Before \(a\), no nonzero proper raw weights occur
off \(\alpha\), as the only deleted clock is \(\alpha\).
If there were no weighted reflected-zero row before
\(t\), then \(N(Yv)=\alpha Nv\) on the prefix through
\(t\), and on its \(\alpha\)-rows \(D_1=0\) would
give \(q_i=\alpha^2v_i/2\). Thus \(\widehat v\)
would vanish on that full prefix, contrary to
\(\widehat D_1(t)=-\lambda r_t\ne0\).
There is an actual weighted origin \(o\) strictly
before \(t\), and it is retained and head-dead.
No synthetic zero is used.

**Uniqueness and interpolation.** At any such
weighted reflected-zero row through \(b\) the head
is dead (buried-weight proof, §2), and its clock is
not in \(U\), so its raw coordinate axis belongs
to \(E_7=\operatorname{Ann} M_6\). For any weighted
axis \(e_i\in E_7\), the actual grade-\(6+7\)
pairing forces \(F_6(i)=0\), hence \(F_7(i)=0\)
by \(F_7=F_6+CF_6\). Write the actual axis \(e_o\)
as \(G(c)+f,\ f\in F_7\) in the direct scalar split.
At the literal forward zero and at \(o\) one has
\(G(0)=0,\ G(1)=1\). The original \(b(1-c)x^j\)
tests, \(j=0,\ldots,5\), give orthogonality of \(G/x\)
to degree five for \(x(1-x)\,dx\). Thus
\(G=x L_7'/56\), with \(L_7\) shifted Legendre,
normalized by \(L_7(1)=1\). Integration by parts
gives exactly these six orthogonalities for the
displayed derivative, and positivity of the
\(x(1-x)\) Gram gives uniqueness. At another
weighted zero row through \(b\) both its own
\(F_7\)-value and the actual \(e_o\)-value would
vanish, contrary to \(G(1)=1\). Hence \(o\) is
the only weighted origin through \(b\); nothing
about origins after \(b\) is inferred.

At every \(\alpha\)-row strictly before \(a\), the
only preceding shifted weighted labels are \(0,\alpha\).
The actual identity
\[
 \widehat D_3-\alpha\widehat D_2
       =D_3-\tfrac23\lambda\alpha^3q
\]
there equals \(\alpha^3\widehat v/6\), by cancelling
the identical prefix inputs \(Y^2\widehat v\) and
\(\alpha Y\widehat v\). The global right hand
combination of \(D_3,q\) is in \(K\) and is zero
at \(s\), so it is a multiple of \(r\).
Thus on this prefix's \(\alpha\)-rows
\(\widehat v=\gamma r\). If \(\gamma=0\) the
second shifted defect at \(t\) is zero (only
possible shifted weights are at zero), contradicting
\(\widehat D_2(t)=-\lambda\alpha r_t\).
In particular \(t\) is the first actual shifted
proper live row. Its first two shifted defects give
\[
       0=(\widehat D_2-\alpha\widehat D_1)_t
         =\tfrac12\alpha^2\widehat v_t-\alpha v_o N_{to}.
\]
Therefore \(N_{to}=\alpha\widehat v_t/(2v_o)\ne0\):
a genuine forward tap **into** the row \(o\).
This does not say that a later forward row taps
the column \(o\).

## 2. The actual complete old-terminal fibre algebra

At the old-terminal clock \(a_*\), let
\(W=E_5|_{a_*}=E_6|_{a_*}=\cdots=E_9|_{a_*}\)
on the **whole** fibre. It contains constants.
The pointwise multiplication by the actual \(g\)
preserves \(W\) by \(E_3 E_6\subset E_9\).
The space \(W^2\) here means the span of all
products of two members of \(W\), including
their products with \(1\). Thus
\[
             W\subset W^2\subset E_{10}|_{a_*}.
\]
There is exactly one additional local dimension
in \(E_{10}|_{a_*}\), since the local annihilators
of \(E_9,E_{10}\) are respectively \(U,K\).
If \(W^2\ne W\), it equals \(E_{10}|_{a_*}\).
Multiplication by \(g\) would then preserve
\(E_{10}|_{a_*}\), by multiplying one factor of
each spanning product. Its transpose is the
same diagonal multiplication, so it would
preserve the annihilating \(K\) on this fibre.
That contradicts \(q\odot g\notin K\).
Consequently \(W\) is a unital pointwise algebra.

Two fibre coordinates are in the same class
when they agree on every \(W\)-profile. A real
linear combination of a basis of \(W\) separates
the finitely many distinct classes (avoid the
finite union of their equality hyperplanes).
Its polynomial interpolation using the unit
gives each class indicator in \(W\). Thus \(W\)
is exactly the class-constant space, and \(U\)
is the direct sum of within-class zero-sum rows.
The actual excess count is
\(\sum_{\rm classes}(|I|-1)=\dim U=3\);
singleton classes cost no excess and contribute
no coordinate to any \(q\)-support. Since \(qg\notin K\),
\(q\) is present at at least two different cubic
class values (a single value would give
\(qg\) a scalar multiple of \(q\)). In particular
there are at least two nonsingleton classes.
Their multiplicities are one triple plus one
pair, or three pairs, with arbitrary singleton
classes allowed. The one new local grade-ten
direction is unary: any grade-ten nonunary
root can be grouped into two factors of grades
at most nine; both restrictions belong to \(W\),
whose product remains in \(W\).

## 3. Make the actual clock-one axis terminal

Return to forward physical indexing. First
\(e_o\notin E_6\): any weighted \(E_6\) axis
\(e_i=P(c)+f\) would give \((x-c_i)P\) as a
pure scalar profile at grade seven after
applying \(C-c_i I\). The direct split forces
\(P=0\); a weighted pure axis is impossible.
The one-dimensional extra space in \(M_7\)
therefore disappears on demanding zero at \(o\):
\[
             M_7^o:=M_7\cap\{z_o=0\}
                        = U+\xi\mathcal P_3(Y).
\tag{1}
\]
Indeed \(\dim M_7=8,\ \dim M_7^o=7\) and the
right side has rank seven by the true clock
advance and noninvariance of \(M_6\).

The actual column \(w_o=Ae_o\) belongs to \(E_7\).
To prove this without treating \(o\) as first
in the reflected array, use its actual prefix:
every raw \(\xi\)-entry outside \(\alpha\) through
\(o\) is zero. There is no retained head prior
to the first proper witness \(a\), and projection
changes only the \(\alpha\)-fibre. Thus through
\(o\) the raw input \(Y^2\xi\) agrees with
\(\alpha^2\xi\). Causality gives
\((N(Y^2\xi))_o=\alpha^2(N\xi)_o=0\) by
\(N\xi\in M_5\) and \(e_o\in E_7\). The other
generators of \(M_6\), namely \(U,\xi,Y\xi\),
already advance to \(M_5\) or \(M_6\), which
kill \(e_o\). Thus \(N M_6\subset M_7^o\), as
needed for \(w_o\in E_7\).

The actual earlier proper weighted inputs at
\(o\) have only clock \(\alpha\), and \(o\) is
the first weighted zero. From \(D_2(o)=0\)
(K lives at \(\alpha\)), the pooled input
\(\sum_{j<o,\ Y_j=\alpha}N_{oj}v_j\) is zero.
The original \(D_1(o)=0\) then gives
\(N_{oo}=A_{oo}=0\), since \(v_o\ne0\).
The same exact pooled input and zero diagonal
give \(D_j(o)=0\) for all true \(j\) used here.
In particular all scalar moments of \(w_o\)
against \(b p(c)\) through \(\deg p=6\) are zero,
by transposing the corresponding raw
\(N(Y^jv)\) equations. Its actual scalar
model of degree at most seven is anchored at
zero (the literal first forward row is zero).
If this model is \(xQ\), test against \(Q\)
of degree at most six: the pure part vanishes
and \(\int_0^1 xQ^2=0\). It follows that
\(w_o\in F_7\), supported strictly **after** \(o\)
in forward order.

Every raw after \(o\) off the old-terminal
fibre has both \(b_i=0,\xi_i=0\) from the same
actual reflected prefix. Thus \(e_i\in E_7\).
The same zero-weight anchored moment argument
puts each such axis in \(F_7\).
It is itself clock invariant and therefore
in \(F_6\) by the paid forward unit clock
exit. Subtract those singleton components
from \(w_o\); the remainder is on one clock
and also in \(F_7\), hence in \(F_6\).
All these local components are in fact in
\(F_5\): at \(f_5=4\) the noninvariant \(F_5\)
has a unit clock step to noninvariant \(F_6\);
its invariant core is shared by the two
spaces. To see this last fact, use the
one-exit head powers up to \(F_6\):
a new invariant local line would need a
head polynomial vanishing on every other
effective label. Noninvariance of \(F_6\)
gives at least two more head labels than
its highest head degree, making this
impossible. In particular \(w_o\in F_5\)
and the later off-fibre axes are in \(F_5\).

Evaluation at \(o\) on the actual \(E_5\)
is dependent on its earlier forward rows.
If a member of \(E_5\) vanishes on all those
rows, subtract its later off-fibre components
using the pure axes just earned. Multiply
the remaining vector by \(C-a_*I\); it
gives \((1-a_*)\) times its \(o\)-value
times \(e_o\) in \(E_6\). As \(e_o\notin
E_6\) and \(1-a_*\ne0\), the \(o\)-value is
zero, proving the dependence. Take an
actual row relation \(z^{\mathsf T}E_5=0\)
with \(z_o=1\), supported at or before \(o\).
Replace
\[
                        A'=A-w_o z^{\mathsf T}.
\tag{2}
\]
The affected rows are exactly among the
later rows with an original nonzero tap in
column \(o\); no earlier row or row \(o\)
changes. This is a causal lower triangular
update, preserves clocks, and makes that
column zero, including its diagonal.

**Full rooted covariance.** Every rooted
stage vector through grade six is unchanged,
since each changed unary application would
use a true input in \(E_5\). For each grade
\(j=7,\ldots,13\) the new vector minus its
old vector lies in the original \(F_{j-2}\).
For unary recursion apply the original \(A\)
to the lower-grade pure difference and add
a multiple of \(w_o\in F_5\); both are in
\(F_{j-2}\). A nonunary root can see at most
one changed planted factor, since two changes
would cost grade at least fourteen. Multiply
its pure \(F_{i-2}\) difference by the unchanged
other factors of total grade \(j-i\); the
error lies in the same \(F_{j-2}\). This
induction proves exact ordinary output
preservation at every grade through thirteen.
By induction on grade, adding a vector
in the already unchanged lower pure space
preserves both numerical and pure spans;
the exact scalar models are unchanged as
the clocks are unchanged. All true ranks,
\(K,U\), the old-terminal fibre algebra and
the genuine auxiliary axis \(e_o\) persist.
The rows of \(D_1,D_2\) also stay exactly
the same under (2), by the true \(b\) and
\(Yb\) moments of \(w_o\).

Permute the true sink \(o\) to the last
position, keeping all other relative order.
Its original retained antecedents still
precede it and no other row uses it.
Thus the permutation is lower triangular
and preserves every order condition and the
clock and rank data up to the coordinate
relabeling. Its terminal has \(c=1\),
nonzero ordinary weight, full zero column
and \(e_{\rm last}\in E_7\setminus E_6\).
The actual row tap from §1 is allowed.
This is a **true** order-fourteen tableau,
not a compact quotient.

For uniformity apply the known
[terminal-one \(D_2\) correction, §1](../dirk14-width-twenty-terminal-one-cubic-normalization/README.md).
Explicitly, at the largest earlier
\(p\) with \(b_pY_p\ne0\), its donor vector
is \(-e_p/(b_pY_p)+e_{\rm last}/(b_{\rm last}Y_p)\),
multiplying \(D_2^{\mathsf T}\).
The true support of \(D_2\) ends by \(p\),
so the correction is causal. Its two
moments against \(b,Yb\) are \(0,-1\).
It preserves clocks, all stage data
through grade twelve (the source kills
\(E_{11}\)), and the grade-thirteen output
(only a unary term changes, by the
zero-\(b\)-moment donor). The zero last
column stays zero. Both \(D_1,D_2\) now
vanish, with all relevant ranks and \(W\)
unchanged. The symbol \(q\) in §2 was the
original line generator, not this now-zero
defect.

## 4. Exact interface to the forward terminal-one tests

Use the established **sections**, not the
main deficient-plateau theorem, of the
[original-width lifted M4 proof, §§2–3](../dirk14-width-twenty-deficient-twelfth-plateau-m4-complete/README.md).
Its effective \(k=2\) branch uses a
three-dimensional original reverse core
and a rank-seventeen \(D_\infty\) on the true
twenty-row array. Here are its relevant
premises on the repaired tableau:

| Input of the borrowed tests | Original or post-sink payment here |
| --- | --- |
| Real full rooted order, \(C(2)\), and literal endpoints | Full order fourteen and actual \(C(2)\) are preserved by (2), permutation and \(D_2\) correction; the first forward row remains truly zero. The terminal is a genuine \(c=1\) weighted sink with its axis in \(E_7\setminus E_6\), with \(F_6,F_7\) zero there. |
| Reverse bands \(M_3\subset U,\ M_4=U+\mathbb R\xi,\ M_5=U+\xi\mathcal P_1,\ M_6=U+\xi\mathcal P_2,\ M_7^0=U+\xi\mathcal P_3\) | Buried-weight bands and (1) for the actual axis, carried to the terminal. The head is orthogonal to \(U\) on every clock; \(M_7^0\) has rank seven and no terminal entry. \(N M_6\subset M_7^0\) now also follows directly from the zero last column. |
| Enough head support, and original cubic hiding (§§2–4 of the width-nineteen calculation) | \(M_7^0\) is not invariant: if it were, its causal quotient keeps exact moments and the degree-six three-detector bank with one cut that the deleted input belong to \(M_6\) (codimension one) has two independent inputs and cannot have all three primitive values vanish. The true primitive errors and omitted advances lie in \(M_7^0\). Thus \(\xi\) spans at least five effective clocks. The actual \(vg\in M_3\) and \(gM_4\subset M_7^0\) follow from grades \(3+10\) and \(3+6\) and terminal zero. The exact cubic hiding calculation now gives \(\xi g=0\) and the true pure local cubic indicators, with quotient corrections in \(\pi M_5,\pi M_6\) through their stated grades. |
| Forward bands, true scalar terminal profile, joint trace up to rank seventeen | The original low incoming-rank tests give both pure unit steps through \(F_7\), the one-exit forward core \(Z\) with \(1\le\dim Z=z\le3\) after hiding, bands \(F_6=Z+w\mathcal P_{4-z}, F_7=Z+w\mathcal P_{5-z}\), and \(F_5=Z+w\mathcal P_{3-z}\). The actual terminal representative remains \(e_{\rm last}=G(c)+u_s+wS(c)\), \(u_s\in Z,\ \deg S\le5-z\). Multiplication by \(C-1\) gives the reduction of the scalar degree-eight polynomial \((x-1)G\) into the next head band. |
| True \(E_8,E_9,B_{10}\) strips, not a replacement of \(E_{10}\) | The two clock kernels in \(M_6,M_5\) give \(E_8=E_7+CE_7,\ E_9=E_8+CE_8\). The kernel in \(M_4\) is \(U\), so \(B_{10}=E_9+CE_9=\operatorname{Ann}U\) has rank seventeen and is clock invariant. With the scalar reduction just paid, the strips are \(\mathcal P_7(c)\oplus Z\oplus w\mathcal P_{6-z},\ \mathcal P_7(c)\oplus Z\oplus w\mathcal P_{7-z},\ \mathcal P_7(c)\oplus Z\oplus w\mathcal P_{8-z}\), respectively, by their exact ranks. Actual \(e_{10}=18\) is not identified with \(B_{10}\). |
| Ordinary and marked budgets | Full true order has been preserved; no compact order claim is used. Products and weighted pairings through total grade thirteen are the actual ones. Both endpoint zeros, true scalar Gram and \(B_{10}\) division give the same \(F_8,F_9\) scalar leakage bounds. \(NU\subset M_5\) pays the affine reverse omission correction, and \(N^2U,YNU\subset M_6\) pay its two-step correction. |
| Adequate physical chronological states for fixed-head tests | The terminal is now literally last, with actual zero column. Use the exact two-mask principal bank and its earlier-copy compression, not a physical bound on raw amplitude repetitions. For the repeated-fifth test the separately stronger third-amplitude exclusion below pays its extra hypothesis. |

In the cubic hiding row, the quoted calculation is
[§§2–4](../dirk14-m4-cubic-hiding/README.md#2-forward-cubic-and-the-joint-reverse-projection).
For clarity its projected \(\xi\)-multiplier has degree
at most three. The joint clock/cubic projection is
causal, preserves scalar moments and sees the
contrast only at head-zero coordinates. The actual
two proper departures and degree-six primitive /
degree-five commutator tests are valid through
\(M_7^0\); the exact cubic \(3+2\) contradiction
makes that multiplier zero. The resulting nonzero
cubic clock-class indicators are genuinely in
\(F_6\) by the anchored \(x(1-x)\) Gram and terminal
value, not an assertion about a new compact product.

The shared interfaces thus repay the
[forward fourth-rank](../dirk14-m4-forces-quartic-rank-two/README.md)
and [core-cap](../dirk14-m4-forward-core-at-most-two/README.md)
tests, so \(f_4=2,\ z\in\{1,2\}\).
The [rank-four fifth no-escape test, §§1–4](../dirk14-m4-fifth-rank-four-no-escape/README.md)
gives \(F_4=Z\). Its grade-nine refund uses the
true \(B_{10}\) just paid. The
[two invariant mask donors and linear bank, §§1–2](../dirk14-m4-invariant-fourth-five-head/README.md)
then give the actual two masks, \(w=0\) on them,
and the same timed six-degree primitive and
commutator/head tests on the mask complement.
Neither the deficient \(E_{12}\) nor missing-row
hypothesis used to derive these interfaces in the
older lifted proof is assumed here.

## 5. Exhaust the fixed-head bank

If the signed numerical \(\xi\) pools are all
zero, use [the exact Lobatto exclusion, §§3–4](../dirk14-m4-zero-pooled-reverse-head/README.md).
It uses the actual \(E_9,B_{10}\) traces and
rank-seventeen dimension (the effective \(k=2\)
line), the nodewise orthogonality of \(\xi\) to \(U\),
the same F4 masks, and the literal terminal.
These were paid above. Its exact signed pool
argument makes the ordinary Lobatto masses
positive only after pooling and its fixed
first-five tests exhaust that case.

If the signed pools are not all zero, the
[dormant-fifth](../dirk14-m4-dormant-fifth-gaussian-exclusion/README.md)
and [fresh active-fifth](../dirk14-m4-all-active-seventh-exclusion/README.md)
fixed tests apply to the same compressed physical
bank and terminal profile. For the
[repeated fifth](../dirk14-m4-repeated-fifth-seventh-exclusion/README.md)
pay its third-amplitude guard directly.
Three distinct \(w\)-amplitudes at the same
unmasked clock produce the nonzero three-point
row annihilating \(1,w\); on the physical
unmasked rows it also kills both masks, hence
the entire local \(E_9\) trace. It is in \(M_4\)
and, being local, belongs to \(U\). Off the
old-terminal clock that is impossible because
\(U\) has no fibre there. At that clock the
actual \(W\)-algebra of §2 still holds.
The row kills \(W\), including
\(w^{\odot2}|_{a_*}\), since \(w\in F_5\).
The three distinct amplitudes give a nonzero
Vandermonde pairing with that square, contradiction.
Thus a third different amplitude is impossible
at any such clock, and in particular at the
specific sixth or seventh retained state
where the repeated-fifth proof needs the guard.

All three live-pool endings and the zero-pool
ending have now been excluded. This closes the
same-clock case, and with the initial separated
terminal-core fold proves the stated theorem.
The source-only package pins the exact written
proofs and their existing arithmetic; it adds
no numerical or Lean execution.
