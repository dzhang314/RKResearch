# The paid dirty-coordinate rank cut at saturated SDIRK10 width fifteen

**Result.** In a real strict 15-stage SDIRK tableau of ordinary order at least ten with exactly five nonzero pooled clocks, let \(S\) be the physical quadratic-dirty sites on those clocks and \(O\) all physical sites off them. Then
\[
 \operatorname{rank}(E_{k+3}|_S)+\operatorname{rank}(E_k|_O)
       \le \dim E_{k+3}\qquad(0\le k\le4).
\]
Here a site is quadratic-dirty if its actual normalized stage defect is nonzero, whether or not its individual output weight is zero. If there is any outsider, the dirty Gaussian reads fail to detect at least one true grade-three direction. The theorem assumes neither a single outsider nor anything about where outsiders occur. Its consequences below are structural, not a width exclusion.

## Saturated ideals and the literal dirty image

Normalize \(L=A/\gamma,\ x=L\mathbf1,\ X=\operatorname{diag}x,\ N=L-I\), and set \(g=Lx-x^2/2,\ G=\operatorname{diag}g,\ M=XL-LX-L^2\). Write \(E_j\) for the full rooted forward span through stage grade \(j\) (tree size \(j+1\)), \(q\) for the weight row, and
\[
 Z_r= E_r\cap\bigcap_{0\le h\le9-r}\ker(qX^h).
\]
The actual zero-model advance \(M E_j\) and the rooted product \(G E_j\) are in \(Z_{j+2}\) for \(0\le j\le7\). For \(M\) the model identity is \(xJ-Jx-J^2=0\); for \(G\) it is multiplication by the true quadratic zero-model defect. These computations are paid by \(j+2+h\le9\). The marks have rank at least \(\min(r+1,10-r)\) on the pure columns of \(E_r\), by the scaled scalar Hilbert Gram (its positivity is equivalently on the original unit interval, even if \(\gamma<0\)). Also \(M\) is lower triangular with diagonal \(-1\). The resulting even and odd lower recursions, starting at \(1,2\), both reach 15, so all increments are exact. Thus
\[
 Z_{j+2}=M E_j,\qquad G E_j\subseteq M E_j\quad(0\le j\le7).
\]

In fact the second inclusion is an equality after restricting the ambient image to the dirty coordinates:
\[
             (M E_j)\cap\operatorname{im}G=G E_j .
\]
To see this, \(T=M^{-1}G\) preserves \(E_j\). Its kernel consists of clean-supported vectors. If \(u\in\ker T\cap\operatorname{im}T\) were nonzero, \(Mu\) would be dirty-supported. But at the first nonzero (clean) coordinate \(i\) of \(u\), \((Mu)_i=-u_i\ne0\) by triangularity, a contradiction. Thus \(T\) is invertible on \(\operatorname{im}T\) (equivalently its zero eigenvalue is semisimple). Its restriction to the invariant finite-dimensional \(E_j\cap\operatorname{im}T\) is also invertible. Consequently \(T E_j=E_j\cap\operatorname{im}T\), giving the displayed equality after multiplication by \(M\).

## The outside pulse and the rank debit

Let \(P\) be the normalized monic degree-five hull of the nonzero pooled clocks. Those clocks are the shifted Gauss roots in physical units by scalar precision nine, but only the property of being the pooled hull is used here. For \(f\in E_k\), \(P(X)f\in E_{k+5}\). Its paid scalar mark \(qX^hP(X)f\) equals the normalized integral of \(x^hP(x)\bar f(x)\), where \(\bar f\) is the polynomial model of any actual rooted representation of \(f\). This model has degree at most \(k\), and \(h+k+5\le9\). The integral vanishes by applying scalar quadrature to this polynomial: all other clocks have zero **pooled** weights, and \(P\) kills the five remaining ones. Thus \(P(X)E_k\subseteq M E_{k+3}\).

The latter space also contains \(G E_{k+3}\), whose restriction to \(S\) has the same rank as \(E_{k+3}|_S\). Meanwhile \(P(X)E_k\) has zero restriction to \(S\) and has rank \(\operatorname{rank}(E_k|_O)\), since the diagonal \(P(X)\) is nonzero exactly on \(O\). Rank-nullity in \(M E_{k+3}\) proves the theorem. If **all** physical outsiders are quadratic-dirty, the literal dirty image gives the stronger \(P(X)E_k\subseteq G E_{k+3}\). No such inclusion in \(G E_{k+3}\) is claimed with a clean outsider.

## Two actual consequences

* At \(k=0\) any outsider gives a nonzero \(z=p_3(x)+g\,\ell_1(x)\in E_3\) vanishing on every dirty Gaussian read; this follows from the rank debit and the saturated basis \(\mathcal P_3(x)+g\mathcal P_1(x)\) when the certified first-three Gauss progression is in place. If there are four distinct dirty Gaussian clocks, \(\ell_1\not\equiv0\). Any Gaussian clock with two different nonzero actual defect values forces \(p_3\) and \(\ell_1\) to vanish there. Thus at most one such unequal dirty fibre is allowed. In the fifth-outsider case the first four Gaussian reads have the certified invertible \(V=(1,x,x^2,g)\). The unequal fibre cannot be at their missing fifth Gaussian label: dividing \(p_3,\ell_1\) by the linear factor there would make the four prefix defect values agree with one quadratic, contradicting \(V\).

* The actual lift \(u=M^{-1}P(X)\mathbf1\in E_3\) gives a chronology restriction. Suppose the first outsider is at physical \(i\) with normalized value \(v\), following the three distinct dirty Gaussian reads. Before the first strict receiver of \(i\) or the next physical outsider, whichever comes first, \(u\) is exactly the single pulse \(-P(v)e_i\) on the literal prefix. This follows from \(M=-I+[X,N]-2N-N^2\): on that prefix the \(i\)-th column of \(M\) is just \(-e_i\). Four other distinct quadratic-clean clocks before that event would force the cubic model part of \(u\) to vanish, and the three early dirty reads would then kill its affine multiple of \(g\), contradiction. If the first receiver \(\ell\) strictly precedes the next outsider, its read is \(u_\ell=P(v)(v+2-x_\ell)N_{\ell i}\). With exactly one outsider **globally**, its individual weight is zero and the [five-individually-weighted-clock exclusion](SDIRK10-FIVE-GAUSS-CLOCKS.md#width-fifteen-five-active-gauss-labels-and-a-nonzero-weighted-defect) gives \(qG=0\), so every weighted row is clean. In that narrower case the first strict receiver occurs no later than the fourth distinct weighted Gaussian observation. It must exist: otherwise the dead outsider can be literally removed without changing order or the strict diagonal, against the unconditional width-fifteen floor. This last weighted chronology does not follow from exactly one outsider merely among the first five.

No result about real roots of the finite fourth/fifth outsider eliminants, no additional scan, and no unrestricted stage-count claim.
