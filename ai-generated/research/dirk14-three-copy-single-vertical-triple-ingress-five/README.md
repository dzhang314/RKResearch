# Exact second exterior in a single-support, intended triple chart

In the real off-old restored three-copy geometry, this is a
**local five-row reverse fixture**, with one proper numerical
\(G=D_2\) support label, its first nonflat return, and two
distinct exterior labels. Both genuine higher actions on the
actual \(S=AG\) are checked. The intended eventual **third**
physical copy and the required zero numerical \(G\) pool are
explicitly unpaid. This is not a scalar attachment, a complete
ordinary DIRK method, or an upper-bound change.

## Actual higher direction before the algebra

For the targeted twelve-new completion with only the \(G\)
support label repeated (as a triple), the first live proper
label is that support, normalized to \(1\). At a first live
different proper \(x\), the earlier \(G\) input agrees on all
available prior copies with the first trapezoid height times
the weighted indicator of \(1\). True scalar precision through
degree two at \(x\) gives the **nonzero** total \(1\) tap
\(x^3/[6(x-1)]\). Thus \(S_x/w_x=x^3/[36(x-1)]\) on this
actual exterior, which is a singleton under this targeted
multiplicity. Its \(S\) pool is nonzero independently of any
future requirement that the \(G\) pool vanish.

By the [arbitrary multiplicity rank theorem](../dirk14-three-copy-arbitrary-multiplicity-rank/README.md),
\(W_{10}\) has rank two and contains \(G,S\), hence is their
span. The true order conditions put \(S\perp BP_6\), so a
nonzero pool forces at least eight numerical \(S\) supports.
Clock padding and the exact grades give
\(W_9=\mathbb RG+SP_1,\ W_8=\mathbb RG+SP_2\).
These are physical spans. Such a completion must give original
scalar reads
\[
 A(w f)=wJ f+G K(f)+S L(f)(Y),\quad f\in P_5,
\]
where \(K(f)\) is constant, \(L(P_2)=0\),
\(K(1)=K(Y)=0,K(Y^2)=1\), and
\(\deg L(Y^j)\le j-3,\ j=3,4,5\).
It must also give
\[
 AG=S,\quad A(YG)=S,\quad
 AS=a_0G+S m_0(Y),\quad A(YS)=a_1G+S m_1(Y)
\]
with \(\deg m_0\le1,\deg m_1\le2\).
This earned rank shape is tested **locally** below; it is
not taken as proof of a full tableau.

## Five literal rows

Use physical labels \(Y=(0,1,3,1,6)\) in reverse chronology,
signed weights \(w=(1,1,1,-1/4,1)\), and the following
literal lower triangular rows \(\widehat A\), with the
physical weighted transpose \(A=\operatorname{diag}(w)
\widehat A\operatorname{diag}(w)^{-1}\):
\[
 \widehat A=\begin{pmatrix}
 0&0&0&0&0\\
 1/2&1/2&0&0&0\\
 0&9/4&3/4&0&0\\
 5/9&-7/12&1/36&1&0\\
 6&72&9&-81&0
 \end{pmatrix}.
\]
All five weights are individually live. Define \(G\) from
the actual quadratic defect and \(S=AG\) from the literal
matrix. Their two normalized vectors are exactly
\[
         G/w=(0,1/6,0,1/3,0),\qquad
         S/w=(0,1/12,3/8,17/72,-15).
\]
The two physical copies of \(1\) have independent
\((w,G)\) and \((G,S)\) measurements. The current \(G\)
pool is \(1/12\), not zero. Both measured exterior \(S\)
entries are nonzero. The four physical columns \(G,S,YS,Y^2S\)
are independent already on this prefix.

The exact replay derives \(K,L,m_0,m_1,a_0,a_1\)
from their actual row values and checks every original
scalar and marked equation on the five rows. In particular
\(L(Y^3)=6\), \(L(Y^4)=(144Y+528)/25\), and
\(m_0(Y)=37/20-Y/5\). None of the higher reads is assigned
to an unavailable donor.

## Second exterior, original pole and unpaid third return

For the actual first four rows, a new live exterior at \(z\)
has \(G_z=0\). The blind scalar hull
\(F=Y(Y-1)(Y-3)(Y-z)\) in its real row forces the
normalized height \(s_z=S_z/w_z\) by
\[
     0=JF(z)+s_z L(F)(z), \qquad L(F)(z)=-6(z+12)/25 .
\]
The scalar pole \(z=-12\) is not a lost branch:
\(JF(-12)\ne0\) in the original pure quartic, so it cannot
support a live exterior. An erased exterior cannot evade this
in an actual rank-four completion: its only earlier weighted
labels are \(0,1,3\), so the blind cubic
\(Y(Y-1)(Y-3)\) forces \(6S_z=0\) if \(w_z=G_z=0\).
This would be a forbidden joint erasure in \([wP_6,G,SP_2]\)
on the preanchor rows. The replay verifies the blind
coefficient and original pole directly.

For a separated live \(z\) with nonzero pivot, the first
four scalar tests determine the numeric totals. The actual
\(AG=S\) splits the two taps into the physical copies of \(1\)
using their independent heights \(1/6,1/3\). The original
\(AS\) condition has exact residual
\[
                 \frac{z^3(z-6)^2(z-3)(z-1)}
                      {6(z+12)^2} .
\]
Thus the actual fifth row above is attained at \(z=6\)
with nonzero pivot and true \(S\), not simply by a cleared
determinant zero. At that row the remaining original scalar
and higher marked polynomial values are checked as well.

An immediate third copy of \(1\) still cannot complete the
pool. The blind quartic \(Y(Y-1)(Y-3)(Y-6)\) applies to all
three actual copies if the third follows immediately, and
its primitive at \(1\) is nonzero. Their three feature
vectors \((w,G,S)\) would then satisfy one common nontrivial
linear equation, contradicting the required preanchor
independence on this same-clock fibre. Thus the third return
must wait at least one more exterior. It and every global
scalar or order constraint are outside this prefix claim.

## Exact replay

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
