# Three measured backward scores, not just two, and a quartic test

**Theorem.** In the remaining real nineteen-stage two-layer
late-surplus \((2,3)\) ERK12 chart suppose the actual marker \(Q\)
has no root shared with \(F=XD_5\). The first measured backward
half \(u\), its double \(v=2u-1\), and the first two new measured
scores at forward clocks \(a,b\) all have **nonzero** forward clocks.
At the three positions with numerical clocks \(u,a,b\) there is
one common nonzero constant \(\kappa\) such that
\[
 (1-j)^2(v-j)T_*(j)Q_*(j)=\kappa F(j)
                              \qquad(j=u,a,b).                 \tag{1}
\]
Here \(T_*,Q_*\) are any consistent Cauchy normalizations. The
claim is homogeneous and includes a possible fixed root where
both sides vanish. Earlier comparisons only guaranteed agreement
at two of these three distinct labels. We recover the third *as
a pooled statement in the sole exceptional case*, not by assuming
that every measured row obeys the individual coupling formula.

Consequently if \(F(u)\ne0\), put
\[
 N(Y)=(1-Y)^2(v-Y)T_*(Y)Q_*(Y),\qquad
 P_u(Y)=\frac{F(u)N(Y)-N(u)F(Y)}{Y(Y-u)} .
\]
For the monic eleven-label nonterminal clean hull \(H_c\),
\[
             \deg\gcd\!\left(P_u(Y),
                    \frac{H_c(Y)}{Y(Y-u)(Y-v)}\right)\ \ge 2 .   \tag{2}
\]
The two arguments have degrees at most four and exactly eight.
If the first polynomial is zero the conclusion still has its
ordinary interpretation \(\gcd(0,J)=J\). If \(u\) itself is a
nonzero fixed root use the homogeneous (1); division by \(F(u)\)
would be invalid. The result is a sharper necessary condition,
not a full nineteen-stage exclusion.

## 1. The two available extra physical rows locate both exceptions

Use the [nonzero raw8 result](../erk12-late-surplus-two-layer-q-first-zero-eight-complete/README.md).
The four physical \(v_f\)-block clocks \(1,2,z,r\) are nonzero
in normalized units. The separate \(d_f\)-clock \(c_2\ne0\) since
otherwise the second row duplicates the origin. In particular
**every** forward zero stage is clean. The
[clean-residue theorem](../erk12-late-surplus-two-layer-clean-poles-and-repeats/README.md)
gives exactly eleven *distinct* nonterminal clean labels and a
constant head on each matched status and clock, since \(Q,F\)
are coprime. Among the eighteen nonterminal stages one thus
needs at least eleven clean representatives and the five
distinct dirty-status representatives. There are precisely
**two** remaining positions beyond that ledger.

Write \(h\) for the original first reverse defect, \(\eta\) its
support clock and \(Z\) for the second invariant row supported
on \(v\). Thus \(K=\langle h,Z\rangle\), \(h_{18}\ne0\), while the
compensated ordinary score \(B\) and the first advance \(g\) have
\(B_{18}=g_{18}=0\). The first equality is its actual normalization;
the second holds by strictness at the first nonzero \(h\)-read.
These rows in \(\operatorname{Ann}E_6\) vanish at physical 19
(the pinned \(e_{19}\) belongs to \(E_6\)). At one fixed clock,
such a localized row sums to zero on *each* dirty block, by the
actual five indicator vectors in \(E_6\). Killing the constant
therefore forces its sum over the clean representatives there
to be zero as well. A nonzero localized row consequently needs
a pair with the same status at its clock. Conversely a pair with
the same status and clock gives a coordinate difference in \(K\):
the scalar, indicator and two marked head readings agree, and the
localized difference lies in the maximal invariant part of
\(\operatorname{Ann}E_6\).

Suppose \(v=0\). The first measured reverse double and the first
exceptional doubled repeat at which the two measured score pairs
are independent are two distinct clean zeros. Neither is the
literal forward origin: still further backward scores must be
measured. With physical 1 they give two independent differences
in \(K\) at zero, forcing all of \(K\), in particular \(h\),
to be supported there. Physical 18 would now be a **fourth**
clean zero. It is different from both measured doubles since it
precedes the first measured \(g\) in reverse order, and the
exceptional double comes later still. Four clean copies at one
label use three extras, impossible. Thus \(v\ne0\).

None of the three nonzero-\(B\) measurements \(u,a,b\) can be
forward zero either. Each precedes still more reverse scores,
so it cannot be literal physical 1. A second clean origin gives
a coordinate difference there in \(K\). Since \(v\ne0\), the
other support clock \(\eta\) must be zero. Physical 18 is then a
third clean zero, distinct from this measured row (\(B_{18}=0\)).
Their two independent differences would exhaust \(K\) at zero
despite \(Z\ne0\) at \(v\). This also rules out \(u=0\).

## 2. Recover the measurement at the first defect's own clock

The [original reverse measurements](../erk12-nineteen-late-surplus-three-adjoint-inlet/README.md)
give, on the particular three physical rows, all with \(B_j\ne0\),
\[
  g_j/B_j=Y_j^2(Y_j-2)/4,\qquad
  Y_j=(1-j)/(1-u),\qquad j=u,a,b .
\]
The three labels are distinct, different from \(v\), and different
from forward 1 (\(Y_j\ne0\)). They are clean: by the [two-layer carrier
alternative](../erk12-nineteen-late-surplus-two-three-clean-carrier/README.md)
\(B\) is clean away from the double. The true couplings are
\(b\odot w-gT\in K\), \(F(j)=Q(j)w_j\) on a nonterminal clean,
and \(B=b+\alpha h\) with the original fixed normalization \(\alpha\).
Off \(\eta,v\), they immediately give
\(B_jw_j=g_jT(j)\). If \(\eta=v\), this covers all three.

Otherwise the two distinct support clocks \(\eta,v\) require at
least one extra at each. The stage budget leaves **one and only
one duplicate status** at \(\eta\), with precisely two members.
The localized row \(h\) is supported exactly on that pair, with
opposite entries. One member is physical 18. If its duplicate
status is dirty, then \(h\) vanishes on the measured clean and
so does \(Z\), giving the individual identity there as well.

If its duplicate status is clean, the second member must be
the measured \(j\) whenever one of the three measurements has
label \(\eta\). These are the only two clean rows on that clock;
there is no terminal contribution since \(j\ne1\). Also \(b\)
is zero on all dirty blocks: by the carrier result its pointwise
product with any dirty indicator is a multiple of \(h\), impossible
on a disjoint dirty support. The true \(g\) has zero sum on each
dirty block since \(g\in\operatorname{Ann}E_8\). Sum the actual
identity \(b\odot w-gT\in K\) over the whole clock \(j\); every
member of \(K\) has zero sum there. Both clean copies have the same
\(w\), their \(h\)-pool is zero, and \(B_{18}=g_{18}=0\). Hence
\[
           w_j(b_{18}+b_j)=w_jB_j=g_jT(j).
\]
In particular we have recovered the needed equality without
asserting \(b_j=B_j\) at that exceptional row. Substitution
of the three measured \(g_j/B_j\) yields (1), with the same
nonzero rescaling of \(T_*,Q_*\) at all three labels.

Finally \(T_*(0)=0\) from the Cauchy congruence at the clean origin
and \(Q_*(0)\ne0\). The numerator defining \(P_u\) therefore
vanishes at zero and, tautologically, at \(u\), so \(P_u\) is a
polynomial of degree at most four. Both \(a,b\) annihilate it
by (1). They are different from each other and from \(0,u,v\);
they are roots of the quotient of \(H_c\) in (2), proving (2).
This counts those two roots even if one is a nonzero fixed label.

## 3. An inexpensive independent arithmetic check

The [finite-inlet proof](../erk12-late-surplus-two-three-finite-inlet/README.md)
obtained its generic-point obstruction by splitting a quartic on
all twenty candidate grids and comparing nine individual ratios
on each. On its same smooth place over 1009, (2) does not need
to split the quartic at all. The two zero half/double choices are
excluded by §1. On each of the other **eighteen** admissible
half/double choices \(F(u)\ne0\) and the two explicit polynomials
in (2) have gcd of degree **zero**. For the six unknown/unknown
half roots it suffices to adjoin the half alone, of degree at
most six. This verifies the generic-point obstruction again
and supplies two small subresultants for work on the remaining
finite exceptional set. No native Lean or global bound is claimed.
