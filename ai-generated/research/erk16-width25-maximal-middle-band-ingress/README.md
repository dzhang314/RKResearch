# Width 25 at the two maximal middle pure ranks: earning the actual quadratic band

Let a strictly explicit original width-25 tableau have ordinary
order sixteen over a field \(K\) with \(16!\ne0\).
Here \(E_j,F_j\) are its original numerical and pure rooted spaces
at grade \(j\) (rooted size minus one), \(f_j=\dim F_j\).
Assume the **two** middle pure ranks \(f_8=10,\ f_7=9\).
These are hypotheses, not conclusions of the proof.

Write \(o,t\) for the original first and last physical rows,
\(c=A\mathbf1,\ y=1-c,\ N=A^T,\ d=2N(yb)-y^2b\),
and \(S=\{y_i:d_i\ne0\}\). We earn all of
\[
 b_t\ne0,\quad c_t=1,\quad d_t=0,\quad |S|\ge7,\quad
 E_8^\perp=d\,K[X]_{\le5}(y),\quad \dim E_8=\dim E_7+2 .
\]
If \(|S|=7\), we also earn \(f_6=6\) and \(f_5=5\).
This is a width- and rank-conditional original ingress, not
a new stage floor or an exclusion of either seed case. Every
step is valid in every paid characteristic.

## 1. Crop and actual terminal recovery

If \(b_t=0\), the original physical prefix of width 24
with the retained weights has the same ordinary rooted
order: each earlier stage's true tree column is unchanged
by strictness, and the deleted contribution to the output
is zero. This contradicts the published
[order-sixteen width-25 lower bound](../erk16-arbitrary-ring-floor25/README.md),
used here only to exclude width 24. Hence \(b_t\ne0\).

The original paid midpoint rank formula at grade eight
and coefficient separation at grade seven give
\[
                          \dim E_8=19,\qquad \dim E_7=17.
\]
Let \(B_n,L_n\) denote the true two-seed and monomial
reflected flags, respectively, with \(B_n\subseteq L_n\)
and \(L_n\subseteq E_j^\perp\) at payment \(j+n+2\le16\).
At \(j=8,n=6\) the whole annihilator has dimension six.
Strict reverse growth gives \(\dim B_6\ge6+\dim B_0\).
Therefore the first actual reflected seed is zero and
\[
                        B_6=L_6=E_8^\perp .
\]
For \(0\le n\le6\), strict forward growth of these reverse
flags to index six gives \(\dim L_n\le n\); since
\(\dim B_n\ge n\), we have exact equality \(\dim L_n=n\)
and \(B_n=L_n\) through this range.

The zero first seed at the original nonzero terminal
gives \(y_t=0\) by strictness, hence \(c_t=1\).
The actual transpose at \(t\) and every reflected
primitive row are zero there, so \(d_t=0\) and every
\(L_n\) is terminal-zero. In particular \(e_t\in E_8\)
by the full annihilator. The paid endpoint result
(\(\texttt{endpoint\_coordinate\_out}\)) gives \(e_t\notin E_7\);
hence it is also outside \(E_6\). Thus the terminal-zero
part of either \(E_7^\perp\) or \(E_6^\perp\) has
**one less** dimension than that full annihilator. These
steps use the original coordinates, not a normalized
terminal-deleted flag.

## 2. The actual seed-label minimum and the equality case

The original quadratic seed belongs to \(L_1\), so its
powers through degree \(n-1\) give
\(dK[X]_{\le n-1}(y)\subseteq L_n\).
This is the actual clock advance, not a substitution of
pooled rows. For \(u=|S|\), the completed band at \(n=u\)
has dimension \(u\) and is invariant under the actual
clock multiplier. Interpolation takes place only on
the distinct labels of physical nonzero \(d\).

The [paid one-seed-site proof](../erk16-paid-physical-weak-ingress/README.md)
applies: the first seed is zero, ranks through four are
one per measured step, and the actual monomial flag
equals the two-seed flag at these grades. The clock
escapes at indices two and three follow from the paid
outgoing gains charged against the one-step ranks.
Thus \(u\ge2\), with no characteristic-zero transfer.

If \(2\le u\le5\), the completed band equals \(L_u\)
by dimension. Its invariance charges at least two for
\(L_u\to L_{u+1}\) by the paid outgoing reflected Hermite
gain, contrary to the exact one-step ranks. If \(u=6\),
the same gain charges four and gives \(\dim L_7\ge10\).
But \(L_7\) annihilates \(E_7\) at original size \(7+7+2=16\),
and is zero at \(t\). The earned terminal debit bounds its
rank by \(25-17-1=7\), again impossible. Hence \(u\ge7\).
Already \(dK[X]_{\le5}(y)\subseteq L_6\) has dimension six
when \(u\ge7\), proving the full original band equality.

If \(u=7\), the complete invariant band of dimension seven
lies in \(L_7\). The same terminal debit gives
\(\dim L_7\le7\), so \(L_7\) is exactly that band. Its
outgoing gain charges four at \(7\to8\), thus
\[
                 11\le\dim L_8\le25-\dim E_6-1 .
\]
The right-hand bound is paid at \(6+8+2=16\) and uses
the actual terminal debit from \(E_6\). Therefore
\(\dim E_6\le13\). On the other hand the actual fifth-grade
rank is at least five (order at least ten), hence \(f_6\ge6\)
by strict pure growth, and paid degree-six separation gives
\(\dim E_6=f_6+7\ge13\). Equality forces \(f_6=6,\ f_5=5\).

This leaves two disjoint downstream cases:
\(|S|=7\) with the earned minimal grades five and six,
or \(|S|\ge8\) with the original full band and a
two-dimensional numerical increment. Nothing here
asserts these two maximal middle ranks for arbitrary
width-25 tableaux.
