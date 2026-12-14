# The last weighted clock and the two terminal rows

In the normalized ordinary real triangular order-fourteen width-20 chart
with \(C(2)\), \(b_{20}\ne0\), \(c_{20}=1\), the last nonzero entry
\(t\) of \(w=(I-C)b\) satisfies \(t\ge18\). If \(t=18\), then
\[
 r_6=12,\qquad r_7=13,\qquad f_6=5,\qquad f_7=6,\qquad
 \dim E_7=14,\qquad \nu_6\ge4.
\]
The final two stages differ on a rooted column of grade at most six.
This is a written necessary condition, not a width-20 exclusion.
The [local-cubic result](DIRK14-LAST-WEIGHTED-LOCAL-CUBIC.md) further
restricts the cubic defect to at most two abscissae.

Use the [terminal-one normalization](dirk14-width-twenty-terminal-one-cubic-normalization/README.md#1-the-terminal-one-tableau-admits-two-corrections-preserving-original-low-data)
and [eighth-grade notation](DIRK14-STRICT-EIGHTH-RANK.md). In particular
\(A^{\mathsf T}b=w,\ A^{\mathsf T}w=(I-C)w/2\); both corrections preserve
order fourteen and all actual rooted columns through grade twelve.
Write \(P=1{:}t,\ f_j^P=\dim F_j^P\). The padded reverse cubic bound
in [§3 of the eighth-grade proof](DIRK14-STRICT-EIGHTH-RANK.md#3-the-fourth-grade-kernel-on-every-leading-crop)
gives \(t-r_7\ge5\).

## The forward cubic on the prefix

We claim \(f_6^P\ge5\). The prefix evaluates through grade twelve
against \((1-x)\,dx\) with output \(w^P\). Thus at least seven distinct
clocks have nonzero pooled weight: otherwise the squared hull has
degree at most twelve and positive integral but zero numerical value.
At least six of these labels are nonzero. The first row is zero;
at the first nonzero clock \(a\), \(C(2)\) gives diagonal \(a/2\)
and the cubic \(h=Ac^2-c^3/3\) has entry \(a^3/6\). As in the
[cropped cubic argument](DIRK14-TERMINAL-ONE-NULLITY.md#1-conventions-and-elementary-ranks),
the pure spaces grow strictly from grade three through seven: a
plateau is \(A,C\)-invariant and contains \(h\), hence \(c\), against
the positive first weighted moment. Here and below all operators in
this paragraph are restricted to \(P\).

For \(4\le j\le6\), clock invariance of \(F_j^P\) costs at least
two dimensions in \(F_{j+1}^P/F_j^P\). Indeed each nonzero pooled
label detects the constant modulo the corresponding clock block of
\(F_j^P\), since \(w^P\) kills that space. Take the first two distinct
nonzero labels \(a,b_*\) where the constant leaves the restricted
block as rows are revealed. On the prefix through the second detection
match \(p(c)\), \(p=x(x-a)(x-b_*)q,\ \deg q\le1\), by a member of
\(F_j^P\): use zero at the three roots and the available constant
on every as yet undetected block. Apply \(A\) to the difference.
Triangularity and the primitive discrepancy give in \(F_{j+1}^P\)
the profile of \(Jp\) on that prefix, where \(Jp(x)=\int_0^x p(u)\,du\).
The two evaluations at the detected blocks are independent modulo
\(F_j^P\): simultaneous zeros give three double roots in degree at most
five. Only scalar inputs through degree four and outputs through five
are used, plus \(AF_j^P\subset F_{j+1}^P\).

If \(f_6^P\le4\), the ranks from grade three are \(1,2,3,4\).
Apply the [localized cubic split](DIRK14-TERMINAL-ONE-NULLITY.md#3-a-localized-reverse-cubic-bound)
in forward chronology with \((N,Y,v,d,U_j)=(A,C,\mathbf1,h,F_j^P)\).
Two or three support labels of \(h\) give a forbidden invariant
\(F_4^P\) or \(F_5^P\). One label gives \(F_j^P=\mathbb Rh+
\tau\mathcal P_{j-4}(C)\) for \(4\le j\le6\) by noninvariance.
Project off the first pivot of \(h\) as in the
[weighted four-knot lemma](../lower-bounds/proof-dependencies/dirk_multigrade_confluent_cut_rank_and_weighted_reflection_20261123.md).
The primitive correction lies in the projected \(Ah\) line and the
commutator corrections in the projected span of \(Ah,CAh,A^2h\),
paid by grades four and five. Its pre-quadrature conclusion allows
at most three nonzero scalar labels; at least five survive, since
the projection changes just one label. With four or more support
labels, \(F_j^P=h\mathcal P_{j-3}(C)\) for \(3\le j\le6\).
These give exactly the scalar primitive discrepancies through input
degree five and \(A(hq)\) for \(\deg q\le2\) of the
[general-functional chronology](dirk13-real-forward-grade-six-four-impossible/README.md#functional-and-normalization-audit-of-the-signed-chronology).
Its local alternatives use the functional only to demand seven
scalar labels and rule out \(h=\gamma c^i\) or \(Ch=\gamma c^{i+1}\)
for \(1\le i\le3,\ \gamma\ne0\). The weighted moments do both:
\(w^P\) kills \(h,Ch\) but every indicated monomial has positive
weighted integral. No ordinary unweighted order on \(P\) is assumed.

Consequently \(r_7\ge7+f_7^P\ge13\): the origin and testing \(xq\)
against \(q\) for \(\deg q\le5\) separate the seven scalar directions
through degree six modulo \(F_7^P\). Hence \(t\ge18\).
At equality \(r_7=13,\ f_6^P=5,\ f_7^P=6\), and \(r_6=12\)
by testing against the degree-six model itself. The detector argument
now gives \(F_7^P=F_6^P+CF_6^P\).

## The two terminal rows

Suppose \(t=18\). Then \(b_{19}\ne0\): otherwise the nineteenth
coordinate of \(A^{\mathsf T}b=w\) gives \(a_{20,19}=0\), so stage
nineteen can be deleted, contradicting the
[width-19 exclusion](dirk14-width-nineteen-original-complete-audit/README.md).
Thus both terminal clocks equal one.

Since \(r_7-f_7^P=7\), some nonzero \(g\in\mathcal P_7\) has
\(g(c)^P\in F_7^P\). Lift this relation as
\[
             z=g(c)-u-Cv,\qquad u,v\in F_6,
\]
so \(z\) is supported on the final pair. The origin gives \(g(0)=0\).
For every \(q\in\mathcal P_6\) we have
\[
 \int_0^1 gq=q(1)b^{\mathsf T}z=q(1)\int_0^1 g.
\]
In particular \(b^{\mathsf T}z\ne0\), by testing \(q=g/x\).

If all grade-six-or-lower columns agreed on the pair, so would \(z\).
Thus \(B=b_{19}+b_{20}\ne0\). Replace the pair by a single stage
of weight \(B\) with row \((b_{19}A_{19,:}+b_{20}A_{20,:})/B\)
on the first eighteen coordinates and zero diagonal. The two omitted
entries of that mean row are zero by \(A^{\mathsf T}b=w\).
The new stage takes the weighted mean on every rooted column through
grade thirteen: for primitives this follows from the row, and in a
product of two positive grades at least one factor has grade at most
six and agrees on the pair. Induction gives all order-fourteen weights
at width nineteen, impossible. Thus the pair is distinguished.
In particular no cancellation of arbitrary primitive values for
\(B=0\) has been assumed.

Restriction is injective on \(F_7\): a pure column supported on
the pair has weighted sum zero, and its product with any distinguishing
grade-six column also has weighted sum zero. Both weights are nonzero,
so the column vanishes. Hence \(f_6=5,\ f_7=6\); the full anchored
grade-seven split gives \(\dim E_7=14\). Finally \(r_8\le15\)
since the padded reverse flag grows strictly from its nonzero cubic
through \(M_5\), and the [strict eighth-grade cut](DIRK14-STRICT-EIGHTH-RANK.md)
then gives \(\nu_6\ge4\).

