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

The [generic triangular/diagonal lemma](../lean/RKCert/ReviewedNative/TriangularDiagonal.lean) now formalizes this intersection property over a field with finite, linearly ordered coordinates. Its abstract invariant-subspace step only needs the subspace to be finite-dimensional. The [separate import audit](../lean/AuditTriangularDiagonal.lean) checks a coupled two-by-two case with singular \(G\). The module and audit were checked on Lean/Mathlib 4.34.1 and 4.36.0 with warnings treated as errors; the SDIRK saturation input and its consequences in this note are not formalized by this module.

## The outside pulse and the rank debit

Let \(P\) be the normalized monic degree-five hull of the nonzero pooled clocks. Those clocks are the shifted Gauss roots in physical units by scalar precision nine, but only the property of being the pooled hull is used here. For \(f\in E_k\), \(P(X)f\in E_{k+5}\). Its paid scalar mark \(qX^hP(X)f\) equals the normalized integral of \(x^hP(x)\bar f(x)\), where \(\bar f\) is the polynomial model of any actual rooted representation of \(f\). This model has degree at most \(k\), and \(h+k+5\le9\). The integral vanishes by applying scalar quadrature to this polynomial: all other clocks have zero **pooled** weights, and \(P\) kills the five remaining ones. Thus \(P(X)E_k\subseteq M E_{k+3}\).

The latter space also contains \(G E_{k+3}\), whose restriction to \(S\) has the same rank as \(E_{k+3}|_S\). Meanwhile \(P(X)E_k\) has zero restriction to \(S\) and has rank \(\operatorname{rank}(E_k|_O)\), since the diagonal \(P(X)\) is nonzero exactly on \(O\). Rank-nullity in \(M E_{k+3}\) proves the theorem. If **all** physical outsiders are quadratic-dirty, the literal dirty image gives the stronger \(P(X)E_k\subseteq G E_{k+3}\). No such inclusion in \(G E_{k+3}\) is claimed with a clean outsider.

The [finite-dimensional rank lemma](../lean/RKCert/ReviewedNative/SubspaceRankDebit.lean) formalizes this dimension argument as one application of rank-nullity inside the common carrier. The [coordinate audit](../lean/AuditSubspaceRankDebit.lean) instantiates it for the two diagonal images and restriction to the observed coordinates, taking the rooted inclusions as hypotheses. Both separate source/import builds passed on Lean/Mathlib 4.34.1 and 4.36.0 with warnings treated as errors.

## Two actual consequences

* At \(k=0\) any outsider gives a nonzero \(z=p_3(x)+g\,\ell_1(x)\in E_3\) vanishing on every dirty Gaussian read; this follows from the rank debit and the saturated basis \(\mathcal P_3(x)+g\mathcal P_1(x)\) when the certified first-three Gauss progression is in place. If there are four distinct dirty Gaussian clocks, \(\ell_1\not\equiv0\). Any Gaussian clock with two different nonzero actual defect values forces \(p_3\) and \(\ell_1\) to vanish there. Thus at most one such unequal dirty fibre is allowed. In the fifth-outsider case the first four Gaussian reads have the certified invertible \(V=(1,x,x^2,g)\). The unequal fibre cannot be at their missing fifth Gaussian label: dividing \(p_3,\ell_1\) by the linear factor there would make the four prefix defect values agree with one quadratic, contradicting \(V\).

* The actual lift \(u=M^{-1}P(X)\mathbf1\in E_3\) gives a chronology restriction. Suppose the first outsider is at physical \(i\) with normalized value \(v\), following the three distinct dirty Gaussian reads. Before the first strict receiver of \(i\) or the next physical outsider, whichever comes first, \(u\) is exactly the single pulse \(-P(v)e_i\) on the literal prefix. This follows from \(M=-I+[X,N]-2N-N^2\): on that prefix the \(i\)-th column of \(M\) is just \(-e_i\). Four other distinct quadratic-clean clocks before that event would force the cubic model part of \(u\) to vanish, and the three early dirty reads would then kill its affine multiple of \(g\), contradiction. If the first receiver \(\ell\) strictly precedes the next outsider, its read is \(u_\ell=P(v)(v+2-x_\ell)N_{\ell i}\). With exactly one outsider **globally**, its individual weight is zero and the [five-individually-weighted-clock exclusion](SDIRK10-FIVE-GAUSS-CLOCKS.md#width-fifteen-five-active-gauss-labels-and-a-nonzero-weighted-defect) gives \(qG=0\), so every weighted row is clean. In that narrower case the first strict receiver occurs no later than the fourth distinct weighted Gaussian observation. It must exist: otherwise the dead outsider can be literally removed without changing order or the strict diagonal, against the unconditional width-fifteen floor. This last weighted chronology does not follow from exactly one outsider merely among the first five.

No result about real roots of the finite fourth/fifth outsider eliminants, no additional scan, and no unrestricted stage-count claim.

## One physical outsider globally: at most six dirty stages at width fifteen

**Scope.** Suppose a real strict fifteen-stage SDIRK tableau has ordinary rooted order at least ten, exactly five nonzero pooled abscissae, and exactly one **physical row in the whole tableau** whose clock is outside those five labels. Assume that unique outside row occurs among the first five physical rows. It is then in slot 4 or 5 by the [early-outside exclusion](SDIRK10-FIVE-GAUSS-CLOCKS.md#width-fifteen-an-isolated-early-non-gauss-clock-is-impossible). In this scope the first five quadratic defects are nonzero, the last five quadratic defects are zero, and there are at most six quadratic-dirty stages in total. In particular, at most one further dirty stage can follow the first five. No theorem is asserted for a window with later outsiders, for five pooled labels with several cancelling individually weighted labels, or for unrestricted real stage counts.

Normalize as in the five-Gauss proof, \(L=A/\gamma,\ x=L\mathbf1,\ X=\operatorname{diag}x,\ Y=\gamma^{-1}I-X,\ N=L-I,\ M=XL-LX-L^2,\ g=Lx-x^2/2,\ G=\operatorname{diag}g,\ q=b^\top,\ K=qM\). The five nonzero pooled weights are strictly positive and their clocks Gauss by scalar quadrature. Since the lone physical outside row is the only occurrence of its label, its own weight is zero. All individually nonzero weights are therefore on the Gauss labels, and positive pooled mass gives at least one individually nonzero weight on each. Thus there are **exactly five** individually weighted labels. The [dirty five-active-label width-fifteen theorem](SDIRK10-FIVE-GAUSS-CLOCKS.md#width-fifteen-five-active-gauss-labels-and-a-nonzero-weighted-defect) applies by contradiction and forces \(qG=0\): every weighted stage is clean. The [first-five defect theorem](SDIRK10-FIVE-GAUSS-LATE-OUTSIDER.md) applies without a weight hypothesis, so those five rows are dirty and individually weight-zero.

### The four separate terminal coefficients

The width-fifteen saturated dual ranks give \(D_8\) full, \(qL=qY\), \(D_3^0\) of dimension two, and \(D_2M=\operatorname{Ann}(E_5)\) of dimension four. Here \(D_j\) is the genuine dual \(q\)-word flag and \(E_j\) the full rooted forward flag. The last four physical clocks are all Gauss (the sole outside row was early). The raw last-four calculation uses just these ranks and the four terminal Gauss labels. For clarity the last weight cannot vanish by actual deletion, and the penultimate dead weight would make its only later tap zero by \(qL=qY\). Their true reversed weighted adjoint rows have distinct normalized clocks \(1,y\), since a repeat is a full dual duplicate forbidden by \(D_8\). Set \(u=y-1,\ \kappa=1+2u-u^2\ne0\). As there, the two paid grade-three identities are
\[
             q[L,M]=0,\qquad K(Y-I)=\kappa KN.
\]

At a first dead coordinate with trailing active suffix, use its true weighted tap functional \(\lambda(F)=\sum_{j>i}b_j L_{ji}F_j\) on the reflected suffix, and let \(\xi=Y_{ii}\). The genuine raw reads are
\[
 \lambda(1)=0,\quad K_i=-2\lambda(\widehat x),\quad (KN)_i=-2\lambda(\widehat g),\quad
 (q[L,M])_i=\lambda((\xi+1)\widehat x-\tfrac32\widehat x^2+\widehat g).
\]
The dead diagonal is included in the last formula as audited. With only two later active rows, if the weighted tap into the second effective reflected row is nonzero, the last comparison forces \(\xi=2y-1\), and then \(K(Y-I)=\kappa KN\) gives \(-uH(u)=0\) for \(H=-2+u+4u^2-u^3\). The distinct Gauss triple is the known centered progression with \(H\ne0\); if that tap is zero, \(\lambda(1)=0\) already permits deletion. Thus the third-last row is active. Without a dead row, the same local first-three proof gives precisely the centered Gauss progression, and the actual three-read interpolant \(U\) of \(\widehat g\) is the legacy one. With these three later active rows, a dead fourth-last row would give two homogeneous rows on \(\lambda(\widehat x),\lambda(\widehat x^2)\) with determinant
\[
 (\xi-1-\kappa U_1)(U_2-\tfrac32)
        +\kappa U_2(\xi+1+U_1).
\]
At the split prime 211, in node order \(55,82,106,130,157\), its five residues are \((141,35,58,81,186)\), \((149,71,72,73,206)\), \((41,168,23,89,5)\), and \((210,17,33,49,67)\) for the respective noncentral first clocks \(55,82,130,157\). These use the centered progression and the same \(U\) as the forward replay; all denominators are units at this place. Thus all three weighted taps would be zero, again removable. All four terminal weights are individually nonzero.

Their actual local reverse profiles satisfy the legacy four-row calculation. They have four distinct clocks, \(\widehat g_1=1/2\ne0,\ \widehat g_2=\kappa/2\ne0\), the exact nonzero \(\widehat g_3\) of the centered frame, and the exact nonzero \(\widehat g_4=(J-I)U/B\) (the legacy residues certify the numerator and the actual comparison forces \(B\ne0\)). Also the evaluation \(V=(1,\widehat x,\widehat x^2,\widehat g)\) is invertible. Therefore **each** of the four literal \(K_i=-2b_i\widehat g_i\) is nonzero, not merely some linear combination. This uses only the independently audited local forward/reverse identities and the existing exact split-place checks from the [five-Gauss test](SDIRK10-FIVE-GAUSS-CLOCKS.md#exact-residue-and-scope).

### Pay the rank and count clean stages

The restriction of \(D_2M\) to this active suffix is injective: the four \(D_2\) rows may be taken as \(q,qY,qY^2,K\); after weight division and reverse order they are the column vectors of the above \(V\), with \(\widehat g\) multiplied by \(-2\). Right multiplication by \(M\) is then the actual local left multiplication by \(\widehat M\), invertible by its unit negative diagonal. The expression \(KG=qMG\) is in \(\operatorname{Ann}(E_5)\) because \(GE_5\subset E_7\) by the genuine rooted product, and \(K\) annihilates \(E_7\). All four terminal active stages are clean by \(qG=0\), so \(KG\) vanishes at these coordinates. Injectivity forces \(KG=0\) globally. In particular every nonzero \(K_i\) occurs at a clean physical row.

There are six distinct physical clock labels in this scope. At each, the degree-five cardinal vector belongs to \(E_7\) and hence has zero \(K\)-pairing. Thus the pooled \(K\)-coefficient at each physical clock is zero. Each of the four distinct terminal labels has a nonzero terminal \(K_i\), so it requires a **second clean** physical row on that same label with nonzero \(K\)-coefficient. The fifth Gauss label has a positive pooled weight and therefore a clean active row. There are at least nine clean physical rows and hence at most six dirty. This does not assume that the second \(K\)-read on a label has nonzero output weight.

Finally, the physical fifth-last stage cannot be dirty. If it were, it would be dead (\(qG=0\)) and \(K_i=0\) (\(KG=0\)). Its four later rows are the true active suffix above. The first two raw comparisons give \(\lambda(1)=\lambda(\widehat x)=0\), then \(K(Y-I)=\kappa KN\) gives \(\lambda(\widehat g)=0\), and \(q[L,M]=0\) gives \(\lambda(\widehat x^2)=0\). Invertible \(V\) forces every later tap into that dead stage to be zero, a literal deletion against the unconditional width-fifteen lower bound. It is therefore clean as claimed. No new exact arithmetic is required and no tableau is constructed.
