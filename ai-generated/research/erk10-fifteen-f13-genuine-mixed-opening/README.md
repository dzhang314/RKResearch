# Genuine one-direction size-five tilt: exact six-label and pure seven-label F13 exits

Work over \(\mathbb F_{13}\) in the [regular five-opening chart](../erk10-five-opening-nonsplit-kernel/README.md), with ten high physical rows. Only the old origin and high rows may be scored. The high rows are pure through derivative size four. Their **actual** size-five error has rank one and supplies a genuine early-null tilted evaluation
\[
    \widetilde E f=Ef+\ell(f)\boldsymbol\delta,\qquad
    U=X\mathcal P_3,\qquad
    \ell\ne0,\quad \boldsymbol\delta\ne0 .
\]
Assume the [full-mark hypothesis](../erk10-five-opening-rank-one-size-five/README.md), \(\ker\ell+X\ker\ell=X\mathcal P_4\). It is automatic in the nonsplit regular opening, but is kept explicit to exclude the separate split single-evaluation host. Allow arbitrary old-contact coefficients in the rank-one chart. All high clocks are nonzero; the last forward high stage is the **unique** \(x=1\). Allow **arbitrary** physical score zeros, even every score at a zero pooled mass.

There is no order-ten continuation with exactly six distinct high clocks. With seven distinct high clocks there is no such continuation when the fourth actual reverse defect space is pure, meaning its sum on each clock group is zero. In the remaining leaking seven-label case the whole dirt vector is supported at one ordinary label, with at least two distinct dirt values there. Neither an unrestricted \(\mathbb F_{13}\) stage lower bound nor a characteristic-13 lift follows.

## Actual shared rank receipts

Use the [rank-one tilt ledger](../erk10-five-opening-rank-one-size-five/README.md). The full mark buys every pure word through length four, and \(\boldsymbol\delta,C\boldsymbol\delta\), and
\[
       \widetilde T(f)=B\widetilde E f-EJf
\]
annihilate both \(D_4\) and all five nominal observers \(\boldsymbol w,C\boldsymbol w,\ldots,C^4\boldsymbol w\). Here \(B\) is the literal strict high block in forward order, \(C=\operatorname{diag}(\boldsymbol x)\), and \(J\) integrates from zero. The shifted Hilbert observer rank is five modulo \(D_4\).

The rank-one dual exit in that ledger needs either \(P(a)\ne0\) at the first nonzero high clock or absence of \(\sqrt6\); the latter holds in \(\mathbb F_{13}\), independently of splitting of \(P/X\). Thus at width ten the dual rank is two, \(D_4\) has rank three, and the combined annihilator \(V\) has rank exactly two. In reverse order write \(Y=I-C,\ K=B^T\), with simultaneous index reversal implicit. The paid plateau gives \(K\boldsymbol w=Y\boldsymbol w\). Moreover \(\dim D_3=2\): two distinct silent growth steps from nonzero \(D_2\) are required before rank-three \(D_4\) whenever \(D_3\) is pure. This follows from the same silent-plateau argument. Only pure length-at-most-four tests, plus the three earned dual receipts, are used; no pure grade-five contact is imposed.

Write \(W_x=\sum_{i:\,x_i=x}w_i\), and \(Z\) for the vector space of high columns with **unweighted** zero sum on each label. A vector orthogonal to \(Z\) is constant on each label. Raw dual pairings use the literal coordinates, never division by a physical score. Every nonempty reverse defect vanishes at the first physical reverse row, since \(y=0\) there and no earlier input exists. Thus the unique endpoint coordinate of \(D_4\) vanishes. The positive-moment probes through degree five kill all remaining aggregates for six labels; for seven they allow a single line. At grade three there are six positive probes, so \(D_3\subset Z\) in both cases.

## Six labels: exactly one dirt color, then a four-dimensional row contradiction

Exact degree-nine scalar quadrature with external origin has a unique six-high-label mesh:
\[
       {\cal C}=(1,3,4,7,10,11),\qquad
       (W_x)_{x\in{\cal C}}=(3,7,8,4,8,7).
\]
The independent scalar replay solves the finite Vandermonde systems on every anchored set and checks all ten moments. In particular no pooled entry is zero.

By the nominal pairings of \(\boldsymbol\delta,C\boldsymbol\delta\), the vector of weighted dirt pools \(\sum_{x_i=x}w_i\delta_i\) annihilates degrees zero through five. Thus all its six pools are zero. At any label where the dirt is not identically zero, it cannot be constant on that group: a constant nonzero value would have weighted pool \(W_x\delta_x\ne0\). Since \(D_4\subset Z\) and \(\dim Z=4,\dim D_4=3\), restrictions of \(\boldsymbol\delta,C\boldsymbol\delta\) to \(Z\) have joint rank at most one. Their restrictions would be independent if dirt varied on two distinct labels: pair against a difference vector at each label and use the two different eigenvalues. Hence dirt is supported on a single ordinary label \(h\) and varies among its copies. No assumption on physical score signs or liveness is involved.

Set \(H(X)=\prod_{x\in{\cal C}}(X-x)\). The column constant per label with value
\[
                 \lambda_x=\frac1{W_x H'(x)}
\]
annihilates the five nominal observers by interpolation, and annihilates pure \(D_4\). Its entries never vanish and it is independent of \(\boldsymbol\delta\), so \(V=\langle\boldsymbol\delta,\boldsymbol\lambda\rangle\). Identify functionals on \(U\) with rows on \(X,X^2,X^3,X^4\):
\[
 E_x=(x,x^2,x^3,x^4),\qquad
 J_x=(x^2/2,x^3/3,x^4/4,x^5/5),\qquad j_x=J_x/\lambda_x .
\]
The genuine forward requirement \(\widetilde T(f)\in V\) supplies fixed functionals \(A_*,B_*\) such that at every row \(i\) the required literal high read is
\[
      \Omega_i=J_{x_i}+\delta_i A_*+\lambda_{x_i}B_* .
\]
By strict explicitness this belongs to the span of all preceding actual input rows \(E_{x_j}+\delta_j\ell\). In particular it is not a condition on group-averaged forward taps.

Let \(a,b\) be the first two distinct forward labels. Suppose both first copies have zero dirt. Until \(b\) only rows at \(a\) occur. If \(h\ne a,b\), they are all clean. The first row fixes \(B_*=-j_a\), so \(j_b-j_a\) must belong to \(\langle E_a\rangle\). But \(f=X(X-a)(X-a/2)\) vanishes at \(a\), satisfies \(J_a f=0\), and has \(J_b f=b^2(b-a)^2/4\ne0\). This is impossible. A clean first copy at \(h=a\) is not ruled out by this observation alone. The case of a later first nonzero dirt copy is handled separately below, with its preceding \(E_a\) retained as a genuine donor.

### Chronological reduction, including a zero first dirt value

If the first physical copy at \(h\) is itself dirty, normalize its dirt to \(1\) and denote its input by \(\psi=E_h+\ell\). Copies at other labels are single eval directions; repeated unchanged copies do not enlarge the input span. At the first later \(h\)-copy with a different dirt value, the difference has nonzero multiple of \(A_*\) as its required read. Thus \(A_*\) belongs to the preceding span (subtract the preceding actual required read of the first \(h\)-copy). Conversely this is precisely the extra linear span test for that first changing row. Its input adds \(E_h\) to the span with \(\psi\). Thereafter all copies are in their span.

* If \(h=a\) with dirty first row, this first row sets \(A_*=-J_a-\lambda_a B_*\). At each subsequent clean first label or first dirt variation, the condition is \(j_x+B_*\) in the current input span, taking \(x=a\) for the variation. Let \(z\) denote the first such event. It fixes \(j_z+B_*\in\langle\psi\rangle\) and its input makes \(E_z\) available. For the next two events \(r,s\), necessity gives
\[
 j_r-j_z\in\langle E_z,\psi\rangle,\qquad
 j_s-j_z\in\langle E_z,E_r,\psi\rangle .
\]
* If \(h=b\) with dirty first copy, the initial \(a\) sets \(B_*=-j_a\). The first \(b\) read puts \(J_b+\lambda_b B_*+A_*\) in the preceding \(\langle E_a\rangle\). At a first changed \(b\)-copy, the condition \(A_*\) in the current span is therefore equivalent to \(j_b+B_*\) in that span. Clean first labels again require \(j_x+B_*\). Take \(z=a\) and \(r,s\) to be the first two events after the first \(b\). The same two inclusions result.
* If the first copy at \(h\) is clean, two different distinct labels cannot debut before the **first nonzero** dirt copy: clean-to-clean propagation with just \(E_a\) fails by the cubic test just given. If \(h=b\) this excludes a clean first copy at \(h\) outright. If \(h=a\), the first nonzero dirt copy occurs while the only distinct clock is \(a\). The first clean copy gives \(B_*=-j_a\); after the first nonzero dirt copy, the input span is exactly \(\langle E_a,\psi\rangle\) (or a subspace thereof if \(\psi\) is dependent). Its own read merely adds an extra constraint on \(A_*\), which can be discarded. For the next two distinct labels \(r,s\), the same two inclusions hold with \(z=a\).
* If \(h=b\) is first dirty but there were earlier clean copies only at \(a\), the second bullet already includes all such copies. If the first distinct label is not \(h\), then the above clean-to-clean test forces \(h=b\) and its first copy dirty.

In these cases \(z,r,s\) are distinct ordinary clocks: the unique endpoint is last and there are five ordinary labels. Subsequent unchanged repetitions cannot add a new profile. The first bridge \(j_r-j_z\notin\langle E_z\rangle\) follows from the same cubic with \(a=z,b=r\). It pins \(\psi\) modulo \(\langle E_z\rangle\) to the line of \(j_r-j_z\). So both inclusions require
\[
           \det(E_z,E_r,j_r-j_z,j_s-j_z)=0 .
\]
The exact four-release Lean scalar check shows this determinant nonzero for every one of the **60** distinct ordered ordinary triples. The independent Python rank check also goes through every earliest-variation gap in the dirty-first cases (1,080 placements); no condition on \(P\) or \(\ell\) is used in the determinant.

## Seven labels with pure \(D_4\)

Here \(\dim Z=3\), so \(D_4=Z\) and both dual dirt columns are constant per clock. Define \(H\) for the seven high clocks. The six nominal probes now give
\[
                         W_x\delta_x=\kappa/H'(x).
\]
There are nine anchored degree-nine meshes. On the three whose seven pooled masses are all nonzero, \(\kappa\ne0\) because dirt is not zero. The **actual** grade-five square-dirt test at order nine gives \(0=\sum_iw_i\delta_i^2\), so this would require
\[
                     \sum_x (W_x H'(x)^2)^{-1}=0.
\]
The exact residues are \(6,7,8\), respectively. The additional degree-one mark gives residues \(8,0,9\) in the same order and is not needed.

The other six meshes each have one zero pooled mass at some \(h\), and their six live labels are exactly the preceding six-label mesh. At \(h\), the pool formula gives \(\kappa=0\); hence the common dirt \(\delta_h\ne0\) is supported only there. Again \(V\) has basis \(\boldsymbol\delta,\boldsymbol\lambda\), where \(\lambda_h=0\) and the other values are precisely the six-label cofactors. The \(h\)-rows have one common input \(\psi\). Such a donor must be available before the second distinct live label, by the same no-donor cubic test; “live” here is a pooled classification, not individual scoring. The first live label \(z\) satisfies \(j_z+B_*\in\langle\psi\rangle\), even if that donor had not appeared yet. The next live labels \(r,s\) give the same two span inclusions and the same determinant contradiction. This argument retains all actual taps into or away from the zero-mass pool.

## Leaking seven-label fourth grade: remaining exact necessary shape

With seven high labels the leaked raw sum line for \(D_4\) has entries
\[
                    \gamma_x=\frac{x-1}{x H'(x)} .
\]
This is zero at the first reverse endpoint, and annihilates \(x^1,\ldots,x^5\) by the six-point barycentric identity. Its other coordinates do not vanish. Thus \(D_3=D_4\cap Z\) of dimension two. On columns constant at each clock, \(V\) is determined by the five weighted nominal moments and the additional \(\gamma\) pairing. The exact scalar certificate checks rank six on seven columns and a null generator \(\boldsymbol\lambda\) with **every entry nonzero**, separately for all nine meshes.

If \(\boldsymbol\delta\) were constant on every label, both it and \(C\boldsymbol\delta\) would be in this one-dimensional constant dual line. A nonzero vector whose values never vanish on distinct clocks cannot be a \(C\)-eigenvector. Thus dirt varies somewhere. The restrictions of the two columns to \(Z\) have joint rank at most one (both annihilate \(D_3\)), so dirt varies at exactly one label \(h\). Now \((C-hI)\boldsymbol\delta\) is constant across each label and annihilates the actual observers, but it has zero value at \(h\). The nonzero entry of \(\boldsymbol\lambda\) there forces \((C-hI)\boldsymbol\delta=0\). Hence all nonzero dirt is at \(h\), and \(h\ne1\) because the endpoint occurs once. This does not divide by a zero grouped mass. It also gives exact useful known spaces for a constructive search:
\[
\begin{aligned}
 D_3&=Z\cap\boldsymbol\delta^\perp,\\
 D_4&=\{v:\mathrm{pool}(v)\in\langle\boldsymbol\gamma\rangle,\
                     \boldsymbol\delta^Tv=0\}.
\end{aligned}
\]
Both formulas follow by containment and dimension. Running the chronological determinant with the new seven-label cofactors leaves survivors. The separate [causal projection and terminal argument](../erk10-fifteen-f13-mixed-projected-terminal/README.md) excludes this leaking branch.

## Reproduction and native scope

    python3 -B scalars.py | diff -u exact.log -
    lean --threads=1 ERK10F13MixedOpeningScalars.lean
    sha256sum -c sources.sha256

The native module checks the \(4\times4\) determinant cuts, square-dirt residues, and the nine cofactor ray/rank receipts. The reduction from ordinary rooted order and the chronological span arguments are mathematical. This packet contains no literal order-ten tableau.
