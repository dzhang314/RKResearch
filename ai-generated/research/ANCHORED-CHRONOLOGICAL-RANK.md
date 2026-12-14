# A sharper triangular rank estimate from one more coefficient

At a rank jump \(j\to j+1\), compress only the first \(N\le j+1\)
divided powers, keeping the next power available for the residuals.
This gives one extra relation at the top of the square band. It lets
every row already counted reduce the cost of the later blocks.

**Local lemma.** Over a field let \(h_0,\ldots,h_{N-1}\) be a basis,
\(X\) diagonal, \(B\) lower triangular, and \(\dim W\le g\). Assume
\[
 h_{i+1}-Bh_i,\ (i+1)h_{i+1}-Xh_i\in W\qquad(0\le i<N)
\]
for some additional vector \(h_N\), not required to be independent,
and suppose every vector in \(W\) has zero first entry.
Use \(\epsilon=0\) for arbitrary lower triangular \(B\), or \(\epsilon=1\)
if strictly lower triangular. Then for \(k\ge1\),
\[
 N\ \ge\ 3k^2-(1+2\epsilon)k+2 \quad\Longrightarrow\quad g\ge k .
\]
No restriction on the diagonal of a weak \(B\) or on the characteristic
is needed. Only \(N Bh_{N-1}-Xh_{N-1}\in W\) is used at the last index.
This is a written proof. It uses one increasing family of row spaces
for strict and weak triangularity and works over the base field.

**One space pays for displacement and all cuts.** Define \(Th_0=0\),
\(Th_i=h_{i-1}\) for \(1\le i<N\), and set
\[
 S=W+\langle h_0\rangle,\quad H=\{u:Bu\in S\},\quad
 G=I-BT,\quad D=I+XT-TX .
\]
We have \({\rm im}\,G\subseteq S\) and \({\rm im}\,D\subseteq W+H\).
Indeed \(Gh_i\) is a primitive error for \(1\le i<N\); also
\[
 Dh_i=(XTh_i-i h_i)+((i+1)h_i-TXh_i).
\]
The first term belongs to \(W\) (zero for \(i=0\)). Applying \(B\)
to the second gives \((i+1)Bh_i-Xh_i+GXh_i\in S\).

Number coordinates from zero. Put \(P_a=[0,a)\), \(Q_a=[a,N)\),
and use \(H|_P\) for coordinate projection. For \(\epsilon\le a\le N\),
\[
 \dim\bigl({\rm im}\,T[P_{a-\epsilon},Q_a]+H|_{P_{a-\epsilon}}\bigr)
 \ \le\ \dim(S|_{P_a})-\epsilon .                           \tag{A}
\]
Indeed \(B[P_a,P_{a-\epsilon}]\) followed by reduction modulo
\(S|_{P_a}\) is onto: \(BTu=u-Gu\), and the first \(a\) outputs
of \(B\) use only the first \(a-\epsilon\) inputs. Its kernel
contains the indicated sum: use \(BTu=u-Gu\) for \(u\) supported
on \(Q_a\), and \(Bu\in S\) for \(u\in H\). Rank-nullity gives
(A). This is the only use of triangularity. The
[Lean cut lemma](../lean/RKCert/ReviewedNative/Chronological/AugmentedCut.lean)
proves equality in (A), even for rectangular readouts. If the
observed part of \(Bu\) lies in the projection of \(S\), choose
\(s\in S\) with the same observed part. Then \(u=T(Bu-s)+[u-T(Bu-s)]\).
The first summand comes from a vector vanishing on the output prefix,
and \(B\) sends the second to \(s+G(Bu-s)\in S\). This proves the reverse
kernel inclusion. The [two-version audit](anchored-chronological-rank/REPLAY.md)
checks the local equality and, from the same compressed tableau,
both residual images and the last seed. The row-space argument below
has not been formalized in Lean.

**One row flag.** Suppose \(g<k\), put \(r=k-\epsilon\), and write
\(h(a)=\dim(H|_{P_{a-\epsilon}})\). By (A), for
\(\epsilon\le a\le N\),
\[
 \dim(\operatorname{im}T[P_{a-\epsilon},Q_a]+H|_{P_{a-\epsilon}})\le r .
\]
Let \(L_a\) consist of the rows \(\lambda\) supported on \(P_{a-\epsilon}\)
for which \(\lambda T\) is supported on \(P_a\). Set
\[
 \rho(a)\coloneqq\operatorname{rank}T[P_{a-\epsilon},Q_a],\qquad
 \phi(a)\coloneqq a+\rho(a),\qquad f(a)\coloneqq\dim(L_aD).
\]
The spaces \(L_a\) increase, so \(f\) is nondecreasing. Since
\(\operatorname{im}D\subseteq W+H\),
\[
 f(a)\le \operatorname{rank}D[P_{a-\epsilon},:]\le g+h(a)
 \le 2k-1-\epsilon=:M.
\]
At any strict increase \(f(c+1)>f(c)\), the dimension
\(\dim L_c=c-\epsilon-\rho(c)\) must increase. Thus
\(\phi(c+1)-\phi(c)\le1\), even if \(f\) skips a value.

**Equal ranks force an inclusion.** Suppose \(a\le c\) and
\(f(a)=f(c)\). Every \(\lambda\in L_c\) can be changed by an element of
\(L_a\) so that \(\lambda D=0\). For such a representative,
\[
                  (\lambda X)T=(\lambda T)X-\lambda,
                  \qquad \lambda X\in L_c.                  \tag{B}
\]
Consider two row spaces
\[
 U= L_c|_{Q_{a-\epsilon}},\qquad
 V=\{(\lambda T)|_{Q_a}:\lambda\in L_c,
                            \lambda|_{Q_{a-\epsilon}}=0\}.
\]
Both are invariant under the respective clock diagonals. Indeed the
change of representative affects neither displayed restriction.
For \(U\) use \(\lambda X\in L_c\); for \(V\) use (B) and the fact
that \(\lambda\) vanishes on \(Q_a\).

Any space invariant under a diagonal matrix is closed under projection
onto each clock value \(t\): multiply successively by
\((X-zI)/(t-z)\) for the other distinct clock values \(z\). We claim
\[
                         U|_{Q_a}\subseteq V.               \tag{C}
\]
By projection it suffices to consider \(u\in U\) supported on a
single clock \(t\). Take its representative \(\lambda\in L_c\)
with \(\lambda D=0\). Then \(\mu=\lambda(X-tI)\) belongs to
\(L_c\) and vanishes on \(Q_{a-\epsilon}\), including the skipped
coordinate in the strict case. Thus
\[
 (\mu T)|_{Q_a}=((\lambda T)(X-tI))|_{Q_a}-u|_{Q_a}\in V.
\]
Projecting onto the same clock gives \(-u|_{Q_a}\in V\).
This proves (C) over the base field, including repeated clocks.

**Cost of a constant rank.** Put
\(m=\operatorname{rank}T[P_{a-\epsilon},Q_c]\).
The rows defining \(V\) use \(P_{a-\epsilon}\) and kill \(Q_c\)
after multiplication by \(T\), so \(\dim V=\rho(a)-m\) by
rank-nullity. The kernel of restriction \(L_c\to L_c|_{Q_a}\)
is supported on \(P_a\) and subject to at least \(m\) independent
constraints there. Its dimension is at most \(a-m\). Consequently
\[
 c-\epsilon-\rho(c)-a+m\le\dim(L_c|_{Q_a})\le\rho(a)-m.
\]
Also \(\rho(c)-m\) is the dimension lost when projecting
\(\operatorname{im}T[P_{c-\epsilon},Q_c]\) onto \(P_{a-\epsilon}\).
Enlarging the domain by \(H|_{P_{c-\epsilon}}\) can only increase
this loss, to at most \(r-h(a)\). Hence
\[
       \phi(c)-\phi(a)\le2(\rho(c)-m)+\epsilon
                          \le2(r-h(a))+\epsilon.            \tag{D}
\]

**Sum the ranks.** If \(N<\epsilon\) there is nothing to prove.
Otherwise \(f(\epsilon)=0\). Whenever \(f(c)=0\), all rows in \(L_c\)
satisfy (B), so \(L_c\) is clock-invariant. It is zero: if not, it
contains a nonzero row supported on one clock, and \(\lambda D\)
agrees with \(\lambda\) on that clock. Thus \(c=\epsilon+\rho(c)\)
and \(\phi(c)\le2r+\epsilon\).

At every positive level \(f(a)=i\), the prefix \(P_{a-\epsilon}\)
is nonempty. Since \(D_{00}=1\) and \(W\) vanishes at row zero,
\(H\) has a nonzero first coordinate. Hence
\(h(a)\ge t_i:=\max(1,i-k+1)\). Apply (D) to the first and last cuts
of each positive level, count at most \(M\) strict increases, and
include skipped levels at their nonnegative upper costs. This gives
\[
 N=\phi(N)\le2r+\epsilon+M+
       \sum_{i=1}^{M}\bigl(2(r-t_i)+\epsilon\bigr)
   =3k^2-(1+2\epsilon)k+1 .
\]
Indeed \(\sum_{i=1}^M t_i=k-1+r(r+1)/2\); the strict case \(k=1\)
has \(M=0\) and gives \(N\le1\) directly. This contradicts the
claimed width. No scalar extension or block construction is needed.

The [earlier block-packing proof](https://github.com/dzhang314/RKResearch/blob/1e056b1edf6fbaab7ba41be5d2c6aedd5af9881a/ai-generated/research/ANCHORED-CHRONOLOGICAL-RANK.md#ordered-pairs)
proves the same threshold by a different argument.

[Application to Runge–Kutta stage bounds](DIRK-LINEAR-WORD-BOUND.md#count-the-same-residual-layers-from-both-ends).
