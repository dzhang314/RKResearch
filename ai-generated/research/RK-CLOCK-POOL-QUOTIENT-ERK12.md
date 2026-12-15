# Clock pools charge a quotient of the adjoint space

Let \(C=\operatorname{diag}(\mathbf c)\) on finitely many physical stages over a
field, and let \(K\subseteq W\) be row spaces. Assume \(KC\subseteq K\)
and that \(K\) annihilates \(\mathbf1\). For a row \(r\), write
\(\operatorname{pool}_t(r)=\sum_{i:c_i=t}r_i\), where \(t\) ranges over
the distinct physical clocks. Every row in \(K\) has zero pool at every
clock: the Lagrange polynomial of \(C\) for the entire fibre at \(t\)
preserves \(K\), and summing that localized row gives its pool.

If \(w,wC,\ldots,wC^{m-1}\in W\), then
\[
  \dim(W/K)\ \ge\ \min\bigl(m,\#\{t:\operatorname{pool}_t(w)\ne0\}\bigr).
\]
Indeed the pool map factors through \(W/K\), and on \(wP(C)\),
\(\deg P<m\), its coordinates are \(\operatorname{pool}_t(w)P(t)\).
Evaluation at the distinct nonzero-pool labels has the asserted rank
by Vandermonde. No sign or distinctness of physical rows is assumed.

## Paid defect growth in the clock-pool quotient

Let an ordinary rooted order-\(p\) tableau over a field have true
stage spaces \(E_j\), zero-model spaces \(F_j\), clock \(C\), and output
weights \(b\). Write \(Bv=(b_i v_i)_i\) as a row. Fix \(m\le p-1\)
and put \(n=p-1-m\), \(W=\operatorname{Ann}(E_m)\), and \(U\) the
largest clock-invariant row space in \(W\). No width or triangularity
assumption is needed in the following count.

For a linear subspace \(H\subseteq E_m\), let \(P_t\) be the diagonal projector on
the full physical clock fibre \(t\), and take the local pairings
\[
 \Gamma_H(w)_t(u)=wP_tu\quad(u\in H),\qquad
 r_j(H)=\dim\Gamma_H(BF_j)\quad(0\le j\le n).
\]
The case \(H=\langle\mathbf1\rangle\) gives the usual weighted
clock pools. On the product of the dual spaces \(H^*\), clock multiplication
\(D\) acts by scalar \(t\) on the \(t\)-block. Then
\[
 r_j(H)>0\quad\Longrightarrow\quad
 r_j(H)+(n-j)\ \le\ \dim\Gamma_H(W)\ \le\ \dim(W/U).
 \tag{1}
\]
For \(H=E_m\), the second inequality is equality, and equivalently
one may take \(r_j(E_m)=\dim((BF_j+U)/U)\).

**Proof.** The original paid products \(F_j\odot E_m\) put \(BF_j\)
in \(W\). Clock marks give
\(\Gamma_H(BF_j)+D\Gamma_H(BF_j)\subseteq\Gamma_H(BF_{j+1})\).
Every vector in \(\Gamma_H(W)\) sums to zero across its blocks.
It contains no nonzero \(D\)-invariant space: spectral projection
of such a space would give a nonzero vector in a single block,
contrary to that zero sum. Consequently each paid step grows
any nonzero image by at least one.

The invariant \(U\) is annihilated by \(\Gamma_H\) since
\(wP_t\in W\) for \(w\in U\). Conversely, if \(H=E_m\) and
\(\Gamma_H(w)=0\), all \(wP_t\) lie in \(W\) and their span
is invariant, so \(w\in U\). This proves (1). If the starting
image and all its paid clock marks are in a measured subspace
of \(\Gamma_H(W)\), the span of the starting image and successive
marks gives the same lower bound inside that subspace. In particular
a measured missing coordinate can lower the right-hand dimension.

## The invariant-third ERK12 chart with four proper clean labels

Let a strict explicit tableau in nineteen physical stages have ordinary
rooted order twelve over a characteristic-zero field. Write \(E_j,F_j\)
for the numerical rooted and zero-model spaces, with grade equal to tree
size minus one, and \(f_j=\dim F_j\). Put
\(\mathbf d=A\mathbf c-\mathbf c^{\odot2}/2\), and call a row clean if \(d_i=0\); a proper clean
clock is a clock outside \(\{0,1\}\) with at least one clean row. Assume
\(f_4=3\), exactly four proper clean clocks, and \((f_5,f_6)=(5,7)\).
Let \(K=L_3\) be a two-dimensional clock-invariant genuine third
adjoint, so \(K\subseteq\operatorname{Ann}(E_8)\).

Set \(W=\operatorname{Ann}(E_6)\). At grade six the scalar band
separates from \(F_6\): if \(P(c)\in F_6\) with \(\deg P\le6\), the
literal zero first row gives \(P(0)=0\), and writing \(P=xR\) the six
paid tests against \(1,x,\ldots,x^5\) give the nonsingular shifted
Hilbert system for \(R\). Thus \(\dim E_6=7+f_6=14\) and
\(\dim(W/K)=19-14-2=3\). The vector \(\mathbf d\) is a genuine grade-two
defect. For \(0\le j\le3\), the product of \(C^j\mathbf d\) with any
genuine \(E_6\) column is pure of grade at most \(2+j+6\le11\), so
\(wC^j\in W\) for \(w_i=b_i d_i\).

The [four-clean-clock result](erk12-nineteen-clean-clock-requirement/README.md#5-restrictions-with-exactly-four-proper-clean-labels)
gives a polynomial \(R\) through degree two with \(d_i=R(c_i)\)
on every dirty row, and at least eleven distinct clocks with nonzero
dirty-only pool
\(\beta_t=\sum_{i:c_i=t,\ d_i\ne0} b_i\). At each of these clocks,
\(R(t)\ne0\) because it takes the value of a dirty row, and
\(\operatorname{pool}_t(w)=R(t)\beta_t\ne0\). Clean rows at the same
clock contribute exactly zero to this computation. More generally,
even without one global \(R\), each nonzero \(\beta_t\) at which the
dirty \(d_i\) agree supplies a live pool of \(w\). Hence the four
modulation rows force
\[
  4=\min(4,11)\ \le\ \dim(W/K)=3,
\]
a contradiction.

This is a written exclusion of the indicated chart, not a new
unrestricted stage bound. The argument itself only needs \(f_6\ge7\)
and a two-dimensional clock-invariant subspace of
\(\operatorname{Ann}(E_6)\); it does not need the alignment, exact suffix
positions, or any choice of raw clock representatives.
