# M6-double: an entirely grade-seven exclusion of the monomial sextet

**Repair of a scope transfer.** In §4 of the [anchored prefix theorem](../dirk14-width-twenty-marked-full-eleven-m6-two-reverse-core-live-anchored-prefix-refund/README.md), the transfer of the distinct-clock missing-fifth numerical arguments was stated without use of an eighth-grade input. The earlier [arbitrary-cut uninterrupted dispatch](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-three-uninterrupted-cut-dispatch/README.md), §2, in fact used such an input in precisely its degenerate constant-mark monomial case, allowing a repeated numerical zero after the sextet. Here we replace that one argument by a shorter grade-seven proof. No extra hypothesis excluding a late zero is needed. All of the anchored-prefix theorem's stated scopes therefore remain earned, and the localized eighth-grade refund of its §2 remains separate.

## Numerical lemma

Suppose a lower triangular numerical array \(T\) with diagonal clock \(C\), scalar base \(\beta\), and head \(g\) has its literal origin followed without interposition by six rows with distinct nonzero real clocks \(t_1,\ldots,t_6\). The origin has base one and head zero at clock zero; the six bases are normalized to one. Assume the true cubic/marked laws
\[
 T(\beta p(C))-\beta Jp(C)\in g\mathcal P_3\quad(\deg p\le6),
 \qquad T(gR(C))\in g\mathcal P_3\quad(\deg R\le2),
 \qquad Jp(x)=\int_0^x p(u)\,du .
\]
Here \(\beta p(C)\) denotes entrywise polynomial multiplication. Assume also that on a single homogeneous linear cut in
\[
 \mathcal S=x\mathcal P_4\oplus\mathcal P_1,\qquad
 Y=\beta p(C)-gR(C),
\]
the true primitive discrepancy \(TY-\beta Jp(C)\) is quadratic in its head multiplier. Thus the commutator \((CT-TC-T^2)Y\) belongs to \(g\mathcal P_3\) on that cut: expand it using the two full laws, the improved first law, and \(xJp-J(xp)=J^2p\).

Under these hypotheses the six actual heads cannot all be \(g_i=\kappa t_i^5\), with \(\kappa\ne0\). No assumption on later coordinates or grade-eight discrepancies is made.

## 1. A forced explicit pivot

Suppose the six heads are those monomial values. In particular all six heads are nonzero. The first-five input values and the one cut give a linear map from \(\mathcal S\) of rank either five or six: the scalar part alone interpolates arbitrary first-five values at the distinct nonzero clocks. If the rank is six, choose an input on the cut with zero first four input values and nonzero fifth value. Its value at the literal origin is also zero. By triangularity its commutator vanishes at the first four proper rows. The cubic head multiplier is therefore identically zero by four distinct nonzero head witnesses. At the first nonzero input, the commutator is \(-T_{ii}^2Y_i\), so the actual fifth diagonal is zero.

If the rank is five, the sixth input value adds a new independent measurement. Indeed the first-six input map itself has rank six: its scalar evaluations contain those of \(x,\ldots,x^5\), and the affine mark \(x\) supplies the evaluation of \(-\kappa x^6\). These six columns form an invertible nonzero-node Vandermonde matrix. Thus choose an actual input on the cut with zero first five values and nonzero sixth. The same commutator argument makes the sixth diagonal zero. Neither selection assumes that a later repeated coordinate is absent.

## 2. A fifth explicit pivot is impossible

For \(m=4,5,6\) let \(V_m(x)=\prod_{i=1}^m(x-t_i)\) and let \(\ell_m\) be the numerical row supported on its first \(m\) proper positions with coefficients \(1/(g_iV_m'(t_i))\). These denominators are nonzero by the actual distinct nonzero clocks and monomial heads. Barycentric interpolation gives the identities
\[
 \sum_{i=1}^m\frac{t_i^j}{V_m'(t_i)}=0\qquad(0\le j<m-1).
\]

If fifth is explicit, \(\ell_5T\) annihilates the marked degree-two bank, since \(\ell_5\) kills \(g\mathcal P_3\). Its proper support is among first four by triangularity and that explicit diagonal. On those four coordinates the annihilator of the three independent marked columns is exactly the line spanned by \(\ell_4\). Hence \(\ell_5T=a\ell_4\) on proper coordinates, for some real \(a\). Any coefficient at the literal origin drops out on positive scalar powers and all marked inputs.

Set \(n_k=\sum_{i=1}^5t_i^{k+1}/(g_iV_5'(t_i))\). The scalar tests \(x^k\), \(1\le k\le6\), now give
\[
 \frac{n_k}{k+1}=a(n_k-t_5 n_{k-1}).
\]
Here \(V_4'(t_i)=V_5'(t_i)/(t_i-t_5)\) for \(i\le4\), with no division at fifth. If \(a=0\), the five moments \(n_1,\ldots,n_5\) vanish, contrary to their five-node Vandermonde with nonzero weights \(t_i^2/(g_iV_5'(t_i))\). Thus \(a\ne0\). The monomial head gives \(n_4=\kappa^{-1}\sum_i1/V_5'(t_i)=0\). Starting at \(k=4\), the equation forces \(n_3,n_2,n_1,n_0=0\) successively because \(a t_5\ne0\). This contradicts the five-node Vandermonde on \(n_0,\ldots,n_4\).

## 3. A sixth explicit pivot is also impossible

If sixth is explicit, both \(\ell_6T\) and \(\ell_6 CT\) have proper support only on the first five rows and annihilate the marked degree-two columns. Indeed \(\ell_6,\ell_6 C\) kill the cubic head bank. Their common two-dimensional marked annihilator on five proper coordinates is the span of \(\ell_5,\ell_5 C\), by the distinctness and nonzero heads. Thus write
\[
 \ell_6T=a\ell_5+b\ell_5 C,\qquad
 \ell_6 CT=c\ell_5+d\ell_5 C
\]
on those proper coordinates. Define \(n_k=\sum_{i=1}^6t_i^{k+1}/(g_iV_6'(t_i))\) afresh. On positive scalar powers \(x^k\), \(1\le k\le6\), the two actual equations are
\[
 \begin{aligned}
 n_k/(k+1)&=a(n_k-t_6 n_{k-1})+b(n_{k+1}-t_6 n_k),\\
 n_{k+1}/(k+1)&=c(n_k-t_6 n_{k-1})+d(n_{k+1}-t_6 n_k).
 \end{aligned}
\]
The coefficient matrix is invertible: otherwise a nonzero pair \((u,v)\) annihilating its rows in combination would give \(u n_k+v n_{k+1}=0\) for every \(k=1,\ldots,6\). By the six-node Vandermonde these are the zero moments of six weights \(t_i^2(u+v t_i)/(g_iV_6'(t_i))\), forcing \(u+v t_i=0\) at six distinct clocks, impossible. In particular \((a,c)\ne(0,0)\).

Now \(n_4=n_5=0\) by the monomial head and barycentric interpolation, with powers zero and one respectively. Starting at \(k=4\), either equation with nonzero coefficient \(a\) or \(c\) forces \(n_3=0\); then the same argument at \(k=3,2,1\) forces \(n_2=n_1=n_0=0\). Six-node Vandermonde again contradicts the nonzero weights. No resonance case or division by an individual moment occurs.

This proves the lemma.

## 4. Exact scope of the repaired anchored transfer

In the degenerate case of the old uninterrupted-dispatch theorem, the genuine first primitive equation and root-multiplicity argument reduce its zero quartic residual to \(P=\kappa x^5\). Its affine nonconstant branches use only the degree-six/full cubic bank and the fixed terminal card, with the monomial-head obstructions of scalar degree at most four. In its remaining constant-mark branch, normalize the mark to one: the first-six head equality is exactly the hypothesis of the lemma above. Hence that branch also spends only the degree-six scalar/full cubic and marked laws and the actual combined cut, all genuinely paid in §4 of the anchored-prefix theorem. The old use of a grade-eight primitive of \(C^2(\beta P-g)\) is neither necessary nor imported.

For the nonzero residual, the [complete uninterrupted proof](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-three-uninterrupted-complete/README.md) uses only those same full laws, the genuine matched cut, the fixed terminal card and the actual terminal coordinate as before. The other chronological branches of the anchored-prefix theorem do not change. Thus the two stated alternative prefix premises and its precise full/missing-refund conclusions need no narrowing. This repairs the one overlooked higher-grade use, not an assertion of an unrestricted width-twenty exclusion or Lean verification.

## Replay

The new proof is elementary linear algebra and exact causality. The pinned endpoints contain the actual cut, high-band and older numerical arguments. No new finite search is needed.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
