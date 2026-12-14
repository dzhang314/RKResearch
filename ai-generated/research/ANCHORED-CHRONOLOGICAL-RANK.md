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
This is a written proof; it extends the existing Lean rank argument.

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
both residual images and the last seed. The block packing below
remains a written proof.

**Ordered pairs.** Suppose \(g<k\), and put \(r=k-\epsilon\).
By (A) every augmented cut has dimension at most \(r\); in particular
\({\rm rank}\,D[P_{N-\epsilon},:]\le g+r\). We seek \(2k-\epsilon\)
successive blocks \(I_i=[a_i,b_i)\) inside this prefix, starting at
\(a_0=0\), with \(a_{i+1}=b_i+\epsilon\). For each block choose a row
\(\lambda_i\) on the **whole prefix** \(P_{b_i}\) and a column
\(\nu_i\) on the **whole suffix** \(Q_{a_i}\), extended by zero, with
\[
 \lambda_i\nu_i\ne0,\qquad
 (\lambda_iT)|_{Q_{b_i+\epsilon}}=0,\qquad
 (T\nu_i)|_{P_{a_i-\epsilon}}=0.
\]
Omit the column constraint for the first block; a row constraint at
an empty suffix is vacuous. For \(i<j\) the supports of \(\lambda_i\)
and \(\nu_j\) are disjoint, \(\lambda_iT\) vanishes on the support
of \(\nu_j\), and \(T\nu_j\) vanishes on that of \(\lambda_i\).

Each initial set of \(i\) such pairs forces rank at least \(i\) for
\(D\) restricted to any row prefix containing their rows. Indeed with
\(R=(zI-X)^{-1}\) the matrix of pairings through
\(RDR=R^2+RT-TR\) is lower triangular over the rational function
field. The double-pole coefficients of each diagonal entry sum to
\(\lambda_j\nu_j\ne0\): only \(R^2\) has double poles, and equal
clocks are grouped. The rows \(\lambda_j R\) stay in that prefix;
rank is unchanged under field extension. This is the
[grouped-pair test](../lean/RKCert/ReviewedNative/Chronological/GroupedDisplacementRank.lean)
with row support recorded. In particular at \(a=a_i\), after \(i>0\)
pairs, \({\rm im}\,D\subseteq W+H\) forces
\[
 \dim(H|_{P_{a-\epsilon}})\ge i-(k-1).
\]
In addition \(D_{00}=1\), so \({\rm im}\,D\subseteq W+H\) and
the first-entry assumption give a nonzero first coordinate in \(H\).
Thus after \(i>0\) blocks,
\begin{equation}
 t_i\coloneqq \max(1,i-k+1)
 \ \le\ \dim(H|_{P_{a-\epsilon}}).                         \tag{B}
\end{equation}

**Cost of a block.** Write
\[
 \rho(a)={\rm rank}\,T[P_{a-\epsilon},Q_a]\le r,\qquad
 \phi(a)=a+\rho(a).
\]
Here \(\epsilon\le a\le N\) and \(\phi(N)=N\).
For a block \([a,b)\) with \(a\ge\epsilon\), set \(c=b+\epsilon\)
and \(m={\rm rank}\,T[P_{a-\epsilon},Q_c]\).
The allowed row and column spaces projected to the block lose at most
\[
 \alpha=\rho(c)-m,\qquad\beta=\rho(a)-m
\]
dimensions respectively. For rows subtract the dimension of the
allowed rows supported on \(P_a\) from \(b-\rho(c)\); the exact loss
is \(\rho(c)-{\rm rank}\,T[P_a,Q_c]\). For columns the same
subtraction, removing those supported on \(Q_b\), gives
\(\rho(a)-{\rm rank}\,T[P_{a-\epsilon},Q_b]\). Both ranks subtracted
are at least \(m\).

Now \(\alpha\) is the kernel dimension for projection of
\({\rm im}\,T[P_b,Q_c]\) onto \(P_{a-\epsilon}\). Augment its domain
by \(H|_{P_b}\). By (A) at \(c\) this larger domain has dimension
at most \(r\), and by (B) its projection has dimension at least \(t_i\).
Thus \(\alpha\le r-t_i\). Whenever \(b-a>\alpha+\beta\), the two projected dimensions sum to
more than the block length, so their pairing is nonzero. Lift a pair
with nonzero dot product to the allowed rows and columns. Their
supports overlap only on the block.

**Fit the blocks.** Take first width \(r+1\). Its allowed column
is unconstrained, and the row space loses at most \(r\) dimensions
on the block. The first gap and transition cost at most \(2r+1+\epsilon\)
in \(\phi\).

For each intermediate block, freeze the rows of the old cut as its
columns move. With \(a\) fixed and \(a\le c\le N\), set
\begin{equation}
 \chi(c)\coloneqq c+\operatorname{rank}T[P_{a-\epsilon},Q_c].
\end{equation}
Then \(\chi(a)=\phi(a)\), \(\chi(N)=N\), and each step in \(c\)
raises \(\chi\) by zero or one, since one column is removed.
Put \(u=r-t_i\ge0\). The budget below lets us hit
\(\chi(c)=\phi(a)+u+1+\epsilon\) exactly. For \(b=c-\epsilon\)
this gives \(b-a=u+1+\beta>\alpha+\beta\), since \(\alpha\le u\).
Thus the block is nonempty and pays for a pair. Its cost in \(\phi\)
is at most \(2u+1+\epsilon\), because \(\phi(c)=\chi(c)+\alpha\).

In the weak case reserve one unit for a final block. The total
budget is
\[
 2r+1+\epsilon+
  \sum_{i=1}^{2k-2}\bigl(2(r-t_i)+1+\epsilon\bigr)+1-\epsilon
   =3k^2-(1+2\epsilon)k+2.
\]
Since \(\phi(N)=N\) covers the budget, every required cut exists.
In the weak case \(N-\phi(a_{2k-1})\ge1\) pays for the final
block ending at \(N\): there is no row loss and the column loss
is at most \(\rho(a_{2k-1})\). In the strict case the rows of
the \(2k-1\) constructed pairs all stop in \(P_{N-1}\). This
includes \(k=1\), with only the first block (and the weak final
block). In either case \(2k-\epsilon\) pairs contradict the
prefix rank bound \(g+r\le2k-\epsilon-1\).

[Application to Runge–Kutta stage bounds](DIRK-LINEAR-WORD-BOUND.md#count-the-same-residual-layers-from-both-ends).
