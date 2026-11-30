# One clock escape from a noncyclic sixth-grade ERK12 annihilator

**Result.** At strict real width nineteen and ordinary rooted order
twelve with \(f_5=5,f_6=6\), put \(W=\operatorname{Ann}(E_6)\) and
\(\ell=bA-b(I-C)\ne0\). Assume at least seven distinct
\(\ell\)-active numerical labels and \(W\ne\ell P_5\).
Then:
* \(W+WC\) either has rank eight, or has rank seven and an
  explicit one-accessory normal form: a localized row plus
  \(\ell P_4\), or \(W=\sigma P_5\) with
  \((C-\eta I)\sigma=\lambda\ell,\ \lambda\ne0\).
  The rank-seven alternative is forced if an extra true
  backward direction appears at any grade at most four.
* In either rank-seven normal form, a one-dimensional
  forward core with a **whole normalized head genuine
  through grade three** is impossible. This covers
  \(f_3=3\), and \(f_3=2\) where the true \(Ad\) has a
  nonzero constant head coefficient. A nonconstant affine
  \(Ad\) coefficient at \(f_3=2\) is not excluded here.

This is a scoped real result, not a width-nineteen exclusion.
The unrestricted real interval stays **19–21**.

Use grades (rooted size minus one). The
[general minimal-sixth ingress](../erk12-nineteen-minimal-sixth-invariant-adjoint/README.md)
gives actual \(\dim W=6\), \(W\) noninvariant, and
\(F_5=U+wP_{r-1},F_6=U+wP_r\) with \(U\)
the true invariant forward core, and at least \(r+2\)
effective head labels. Here \(P_j\) is the scalar
polynomial room; row applications \(WC\) are right
applications. All labels below are actual numerical
values, not required to occur at one physical row.

## 1. The accessory normal form and true grade guard

There are always the true consecutive clock marks
\(\ell P_{j-1}\subseteq L_j\), \(1\le j\le5\).
If \(\ell\) has at least six active labels and
\(W\ne\ell P_5\), then
\[
                         L_j\cap\ell P_4=\ell P_{j-1}
                                 \quad(1\le j\le5).          \tag{1}
\]
In fact an \(\ell Q\) in the intersection with
\(k=\deg Q\ge j\) would have its **single** actual
mark by \(C^{5-k}\) in \(L_{j+5-k}\subseteq L_5\),
and would give a degree-exactly-five sixth independent
member of \(W\) along with \(\ell P_4\). This would
make \(W=\ell P_5\), contrary to the premise.
No marks past their actual grade are used.

Choose any \(\sigma_0\in W\setminus\ell P_4\).
Then \(W+WC=\ell P_5+\langle\sigma_0,\sigma_0 C\rangle\).
The first seven directions are independent. If
\(\sigma_0 C\) is in their span, the resulting
relation is
\((C-\eta I)\sigma_0=\ell R_5(c)\).
Divide \(R_5\) by \(X-\eta\) and subtract \(\ell\)
times the quotient from \(\sigma_0\).
The adjusted \(\sigma\notin\ell P_4\) now satisfies
\[
                 (C-\eta I)\sigma=\lambda\ell .
\]
If \(\lambda=0\), \(\sigma\) is a localized nonzero
row on the actual fibre \(\eta\).
If \(\lambda\ne0\), then \(\ell\) is zero at every
physical peer at \(\eta\) and
\(W=\sigma P_5\); the five polynomials
\((X-\eta)P_4\) together with 1 give precisely that
room. No \(\sigma\)-read at the pole is assumed
nonzero. If \(\sigma_0 C\) was not in that span,
the rank is eight and the two normal forms are
not asserted.

The true-grade assertion follows separately:
if \(\dim L_d>d\) for \(d\le4\), (1) allows
choosing \(\sigma_0\in L_d\setminus\ell P_4\).
Then \(\sigma_0 C\in W\) by grade \(d+1\),
so it is the rank-seven case. In this situation
choose \(R\) in degree at most \(d\), by applying
(1) to \(\sigma_0(C-\eta I)\in L_{d+1}\).
The gauge subtracts only \(\ell P_{d-1}\), and
the normalized \(\sigma\) is still genuine
at grade \(d\). For a rank-seven case with no
such early surplus, the numerical normal form
does not promote \(\sigma\) to grade four.

For context, the missing six-label case is
impossible for any such \((5,6)\) candidate.
If \(\ell\) has six labels, its true moments
through \(P_{10}\) kill all separate scalar pools.
The true \(\ell(wc^j)\), \(0\le j\le5\) (use actual
\(w\in F_5\) and costs \(1+5+j\le11\)), likewise
kill all six head pools. Localization of \(U\)
within its invariant space shows each separate
\(\ell\)-row also kills \(U\). Thus the six local
rows annihilate \(P_6(c)+U+wP_r=E_6\), so they
span invariant \(W\), impossible.
More generally if \(\ell\) has at most eleven
labels then every active label requires at least
two nonzero physical reads by its zero scalar
pool. Thus ten and eleven labels are impossible
at width nineteen. In the one-pole case
\(\lambda\ne0\), the numerical moment extension
\(\sigma P_{11}\mathbf1=0\) holds even without a
higher genuine grade for \(\sigma\): start from
\(\sigma\mathbf1=0\) and use the displayed
one-pole relation and the true \(\ell P_{10}\)
moments. In particular if \(\ell\) has twelve
labels then \(\sigma\) must be active at the pole
to reach at least thirteen; twelve zero pools
would require at least twenty-four physical
reads.

## 2. A genuine grade-seven scalar relation for both forms

The local annihilators behave precisely as follows.
For \(W=\sigma P_5\), at least seven active
\(\sigma\)-labels imply no nonzero localized
row in \(W\). For \(W=\ell P_4+\mathbb R\sigma\)
with \(\sigma\) localized at \(\eta\), a localized
row away from \(\eta\) would require its degree-four
coefficient zero at the at least five other active
\(\ell\)-labels also away from \(\eta\).
It is therefore zero; all localized rows in \(W\)
are multiples of \(\sigma\).
These counts retain an active \(\ell\)-peer at
\(\eta\) in the localized alternative.

For either form
\[
           \dim\{h\in W:hC\in W\}=5,\qquad
                       \dim(E_6+CE_6)=14.                  \tag{2}
\]
For the rational form, consecutively compare on at
least seven distinct \(\sigma\)-labels to get
\(\{h\in W:hC\in W\}=\sigma P_4\).
For the localized form, compare at the at least six
\(\ell\)-labels away from \(\eta\) to get
\(\ell P_3+\mathbb R\sigma\). The second equality
follows by annihilating the actual sum \(E_6+CE_6\).
This does **not** assume the actual \(E_7\)
equals this smaller comparison room.

Now suppose \(\dim U=1\) and use the
[true rank-one core reduction](../erk12-nineteen-minimal-sixth-rank-one-core/README.md).
It gives \(U=\mathbb R d\) a uniform mask and allows
a genuinely grade-three head \(w\) gauged zero on
that mask under precisely the conditions here.
Write \(w_i=P(c_i)\) on its nonzero reads, with
nonzero \(P\in P_4\) by the true square.
Since \(r=4\), the measured sum in (2) is exactly
\(P_7(c)+U+wP_5\), and \(wP_5\) is genuine
through grade seven by one actual clock mark of
\(wP_4\subset F_6\). The formal dimension of
this displayed sum is \(8+1+6=15\), whereas its
numerical rank is fourteen. A nonzero relation
has nonzero scalar part, because \(U+wP_5\) is
independent on the cleared mask and at least six
different head labels. So there is a true
polynomial \(F\ne0\) of degree at most seven with
\[
                   F(c)=u_0+w Q_5(c),\qquad Q_5\in P_5 .
\]
The actual origin anchor gives \(F=XF_*\), and
the actual ordinary moments against \(P_4\)
give \(F_*\perp P_4\) for \(X\,dX\).
Thus \(F_*\) is a nonzero multiple of fixed \(J_5\)
or of the degree-six pencil \(J_6+\tau J_5\).
No grade-seven global scalar separation is
needed: the displayed identity itself is a
genuine grade-seven pure equality.

## 3. The real whole-head cubic exit, with legal clocks

Every nonzero head row away from \(\eta\) is
\(\ell\)-active. Indeed if not, its coordinate
axis is in actual \(E_6\) since all of \(W\) is
zero there. The model of the true pure \(w\)
is zero, so its genuine pairing with the axis
gives \(b_i w_i=0\). If \(w_i\ne0\) at the
hypothetical axis, \(b_i=0\); the axis is also
anchored since \(w_1=0\). Its grade-six model
is zero by the six marked ordinary moments
and anchor. It is therefore a localized pure
in \(U\), contradicting the cleared mask.
The same argument in the rational form says
every head site is \(\sigma\)-active, even
at a numerical \(\eta\).

The genuinely paid \(\ell\odot w,\ell\odot Cw\)
are in \(W\) by \(1+3+6\le11\) and \(1+4+6=11\).
In the rational form their polynomial comparison
on at least seven active \(\sigma\)-labels makes
\(\ell\odot w=\sigma T_4(c)\) with \(T_4\in P_4\).
On the actual head, \(T_4=(X-\eta)P/\lambda\)
at its clocks (invert the fixed nonzero \(\lambda\)).
Six actual distinct head clocks and degree at most
five give an identity, so \(\deg P\le3\).
In the localized form, compare the same two rows
off \(\eta\); at least six such active \(\ell\)-labels
give a degree-at-most-three fitted coefficient
\(T_3\) for \(\ell\odot w\) there. At least five
head labels are off \(\eta\) and \(\ell\)-active,
so comparison with \(P\in P_4\) there gives
the same \(\deg P\le3\).
The formulas have no division by an observed
pole: in the rational form the equality on the
head follows from the row relation even at \(\eta\).

Each head label away from \(\eta\) has only one
actual head row. Otherwise the two equal nonzero
fitted \(w\)-reads would agree on \(E_6\) (the
mask is disjoint), creating an impossible localized
row away from \(\eta\). Thus at such a head label
\(\ell\odot w\) has a nonzero scalar pool.
There is at least one. The true \(\ell(w c^j)\)
for \(0\le j\le7\) are zero (cost \(1+3+j\le11\)).
Vandermonde then requires at least nine distinct
head labels. There may be several actual head
peers at the exceptional fibre in the localized
case, and their pool need not be nonzero.

At those nine labels \(F=P Q_5\) by the actual
relation and cleared mask. The compared degrees
are at most eight, so this is a polynomial
identity. Clear \(P(c)-w\) on the uniform core
mask by actual \(d\), obtaining \(g\) with
grade at most three and model \(P\).
If \(P(0)=0\), start with \(g\), otherwise with
\(Cg\). Its nonzero model gives a first actual
nonzero numerical read, at a nonzero clock \(x\)
off-mask and off-head, with \(P(x)\ne0\).
The same input and its \(C\)-mark are through
grade five and vanish on the strict predecessors.
At \(x\) their true advances are exact because
\(F_6=U+wP_4\) is entirely silent there.
The displayed comparison relation also gives
\(F(x)=0\). In the first case \(P/X\) is a proper
factor of \(F_*\) with degree at most two; in
the second \(P\) is one with degree at most
three. At the omitted nonzero root \(x\) the
two actual primitive tests just obtained contradict
the
[exact fixed/variable two-primitive gate](../erk12-eighteen-tight-reverse-all-live/README.md#two-paid-primitives-of-an-actual-factor-of-the-origin-model).
For factor degree zero or one the corresponding
two moments directly give the positive
\(X\,dX\) square after rescaling. This concludes
the stated whole-head branch.

[OneEscapeBudget.lean](OneEscapeBudget.lean) checks
the actual clock-mark, finite degree, and scalar
relation budgets on stock Lean. The true tableau
and rational normal-form arguments are written.
