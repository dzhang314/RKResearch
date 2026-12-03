# A real 19-stage order-nine tableau with two independent rough mirrors

This records a strict **19-stage real method of exactly order nine**,
with two actual old/raw matched-clock pairs, at distinct rough old
times. The two mirror differences first appear at size seven and have
true rank two there. The pairing is ordinary output cancellation of
low profiles, not a physical fold. This is a nonvacuity control, not
an ERK11 or ERK12 bound.

Use the original nine old rows and exact decoder from the
[single rough mirror](../erk12-f9-paid-rough-mirror-nine). This time
use eight clean raw rows and two final, nontransmitting mirrors.
The original rough rows mirrored are physical old rows three and
four, at clocks \(r=0.429404825\ldots\) and \(s=0.858809650\ldots\).
Each original weight is \(+1\) and its matched mirror weight is
\(-1\), apart from the retained scalar quadrature weights at the
three literal old contacts. Write \(z_u=Eh_u+e_u\) for the clean
source as in the single-mirror proof. The two final old attachments
are the corresponding actual old row plus \(\nu_i E D_9\), and
the raw taps are \(-\nu_i\). Thus for a child \(u\) the two mirror
primitive differences are exactly \(-\nu_i z_u\).

Use seven rational clean nodes as listed in \(\texttt{construct2.py}\).
With \(P_7\) their nodal polynomial and \(K_3\) the product of the
three old contacts, the eighth clean clock is
\[
               x_8=\frac{\int_0^1 XK_3P_7\,dX}{\int_0^1 K_3P_7\,dX}.
\]
The denominator is exact and nonzero. All clean clocks are
distinct and off the old rows. The eleven effective scalar sites
have their cardinal weights, and the displayed nodal identity
pays the one additional degree needed for exact degree eleven.

Through order nine an output root can have at most one child
of size six or more. Its other children total at most two, so
their old incoming primitives at both rough rows are exactly
nominal. The true first covectors are therefore
\[
                V_j=\lambda^{\mathsf T}C^j B+r^j\nu_1+s^j\nu_2 .
\]
The 21 word equations of the single-mirror proof suffice without
change, now with these actual combined \(V_j\). The old-source
recursion along the unique large-child path is the same, with
continuous \(B\) replaced by integration \(J\); its contact-zero
brackets telescope and give the ordinary order-nine equalities.

The first five clean rows of \(B\) are zero. The last three clean
rows have a strict block \(S\); let \(w_0\) be the prescribed
\(V_0\) suffix \((1,2,3)\). On each literal \(H_6\) input, solve
the three \(V_0,V_1,V_2\) outer rows and the two \(V_0B,V_0CB\)
rows for the three actual clean receiver actions and two actual
mirror actions. The two remaining conditions prescribe the
\(V_1\) suffix on those two receiver-action columns and then
\(w_0 S\) there. These are independent two-row linear solves
with original live minors. The two mirror suffixes are then
recovered from
\[
 \nu_{1,\mathrm{tail}}+\nu_{2,\mathrm{tail}}
                 =w_0-\lambda_{\mathrm{tail}}^{\mathsf T}S,\qquad
 r\nu_{1,\mathrm{tail}}+s\nu_{2,\mathrm{tail}}
                 =w_1-\lambda_{\mathrm{tail}}^{\mathsf T}CS .
\]
Distinct \(r,s\) ensure exact solvability. Complete the source
basis and solve on the five actual early donors, subtracting
the fixed suffix contributions. All resulting taps are causal.
The two physical mirrors have independent size-seven actions.

The literal original cubic bush and chain primitive discrepancies
on these two rough rows have rank one: the bush is exact on both,
and the chain differences \((\delta_r,\delta_s)\) are both
nonzero. Appending a leaf to this same-degree comparison gives
\((r\delta_r,s\delta_s)\), independent of the original row because
\(r\ne s\). The original determinant with \((1-r,1-s)\) is live
as well. These arithmetic facts are checked exactly; they are
higher comparison gates, not extra order-ten equalities.

The independent original root-multiset and normalized leaf-graft
recursions each evaluate all **486** weights through size nine
in the exact sextic field. They verify equality of both old/mirror
pairs through six, and rank two of the two true differences at
seven. The size-ten tree with three leaves and a size-six bush
has positive ordinary elementary-weight defect in
\((9.48888739,9.48888741)\cdot10^{-7}\).
Thus the ordinary order is exactly nine.

With Python 3 and python-flint:

    sha256sum -c MANIFEST.sha256
    python3 -B construct2.py | cmp - construct2.log
    python3 -B trees2.py | cmp - trees2.log

Use RK_RESEARCH_DIR for the canonical research directory when
replaying elsewhere. No Lean verification is claimed.
