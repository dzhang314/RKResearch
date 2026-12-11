# Mixed \(L=12\) both-fresh: guarded finite reconstruction of the actual middle block

**Scope.** Retain the full ordinary-image independent fifth endpoint-marker real width-nineteen ERK12 chart with nonuniform square \(v^2=vR+mQ\), \(Q\ne0\), nonzero numerical \(Bv\)-pool, \(L=12\) distinct nondirty labels, and both genuine inlets fresh. The [finite half-scale theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-mixed-L12-bothfresh-finite-halfscales/README.md) already confines all \((t,u)\) to a finite algebraic set. We now show that, outside an explicitly specified algebraic rank/denominator exceptional locus with finite half-scale support, each possible half-scale pair determines **all nondirty numerical labels, weights and \(v\)-reads up to finitely many choices, and then the actual five-site strict middle block uniquely per physical ordering**. This also supplies a further rational polynomial gate, not just parameter recovery. We do not claim finiteness of all unknown coefficient fibers above the exceptional locus, nor recovery of the entire tableau outside the middle block, nor an unrestricted stage bound (real ERK12 remains **19--20**).

## 1. Two unknown scalars already recovered in the generic singleton gate

Orient the true sole middle pair first. Its clock is the paid rational \(\lambda=n(t,u)/l(t,u)\), and the actual double hull is \(H_d=(X-p)(X-q)(X-\lambda)\) with \(p=2t,q=1-2u\). On the generic locus of the finite half-scale theorem, the forward and reflected true fresh derivative inlet parameters \(\rho,\bar\rho\) and their monic harmonic cubic hulls \(H_f,H_r\) are rational functions of \(t,u\). All six of their roots are true, distinct nonzero-read singleton labels.

Let \(F=X^2(p-X)\), \(G=(1-X)^2(X-q)\). Normalize the forward \(v\)-amplitude to one, and denote the other nonzero amplitude by \(K\). The normalized \(P_2/\kappa=Z+\alpha D\) and \(V/\kappa=T_Z+\alpha T_D\) from the singleton-amplitude theorem involve one real coefficient \(\alpha\). Its \(3\times4\) coefficient matrix \(E\) has columns \(G T_Z,G T_D,-Z,-D\) reduced modulo \(H_r\). The true vector \((K,K\alpha,1,\alpha)^\top\) is in its kernel, hence with signed minors \(N_i=(-1)^{i+1}\det(E_{\hat i})\) we have
\[
N_1N_4-N_2N_3=0 .
\]
On the further locus \(N_3\ne0,\ N_1\ne0\), \(E\) has rank three and the actual two scalars are uniquely
\[
K=N_1/N_3,\qquad \alpha=N_4/N_3 .
\]
These formulas are rational functions of the half scales on the known irreducible curve \(T_0=0\).

## 2. Eight true square equations in just six coefficients

The actual cubic \(R\) and affine \(Q\) of the nonuniform square are now the only unknowns in the early harmonic square reads. The six harmonic singleton values are \(F(x)\) at a root of \(H_f\), and \(K G(x)\) at a root of \(H_r\). Consequently the actual square gives the two exact polynomial congruences
\[
\begin{aligned}
F R+D Q&\equiv F^2\pmod{H_f},\\
(KG)R+D Q&\equiv (KG)^2\pmod{H_r}.
\end{aligned}
\]
Each supplies three scalar linear equations in the six coefficients of \(R,Q\) because the hulls are monic cubics. This construction requires no selection of an ordering of the two new harmonic roots.

At the first true paired host \(p\), one of the two actual reads is \(v_p=-4t^3\), nonzero. At the reflected first paired host \(q\), one actual read is \(v_q=-4K u^3\), also nonzero. The corresponding two true square equations are
\[
v_p R(p)+D(p)Q(p)=v_p^2,\qquad
v_q R(q)+D(q)Q(q)=v_q^2.
\]
Together these eight necessary equations are a linear system \(M x=\mathbf a\) for
\(x=([X^0]R,\ldots,[X^3]R,[X^0]Q,[X^1]Q)^\top\). Here \(M\) is \(8\times6\).

Order the four forward rows first (three ascending remainder-coefficient rows and the \(p\)-equation), then the four reflected rows in the same way. The exact determinant \(\mathcal S\) of the first seven rows of the augmented \(8\times7\) matrix \([M\mid\mathbf a]\) must vanish:
\[
\boxed{\mathcal S(t,u)=0.}
\]
This is a new rational-function gate on the recovered generic half-scale curve; it has no ordinary-weight or stage-tap variable. It is valid irrespective of the rank of \(M\). If the first six rows of \(M\) have nonzero determinant, these rows already recover the six square coefficients uniquely; the remaining two still have to be checked.

## 3. Exact generic nondegeneracy certificate

At the regular residue point \(t=7,u=1\) modulo 13 used by the previous finite half-scale theorem, all the earlier denominator guards were verified, and the signed minors there are
\[
(N_1,N_2,N_3,N_4)=(1,7,9,3).
\]
In particular \(N_1,N_3\) are units there, and the rational formula for \(K\) specializes to 3. This point was intentionally used to certify nonidentity of the necessary gate, not to claim an actual tableau.

The corresponding monic harmonic hulls have ascending coefficients
\(H_f=[11,4,6,1]\), \(H_r=[0,12,12,1]\). The exact augmented square system at that point is
\[
\begin{pmatrix}
11&1&2&6&7&12&9\\
4&9&10&3&9&9&7\\
7&1&3&5&6&12&11\\
6&6&6&6&1&1&10\\
3&0&0&0&12&0&9\\
0&3&0&3&7&6&0\\
0&0&3&3&7&1&0\\
1&12&1&12&7&6&1
\end{pmatrix}\pmod {13}.
\]
The first-six-row coefficient determinant is 7, and the first-seven-row augmented determinant is 5, both nonzero modulo 13. The replay calculates these from the exact congruences, using only the previously verified regular-point data.

As \(T_0\) is primitive and irreducible and every preceding rational denominator evaluates to a unit at that point, the same characteristic-zero nondivisibility argument as in the finite half-scale theorem shows that \(N_1,N_3\), this coefficient determinant, and \(\mathcal S\) are nonzero rational functions on \(T_0=0\). Their denominator-loss and required coefficient-rank-loss loci therefore meet that curve in finite sets of algebraic half-scale pairs. This is a genuine generic statement; a rank loss at an actual parameter is retained as an exceptional branch, not discarded.

Outside these finite-support exceptional strata, the two scalar amplitudes and the six square coefficients are uniquely recovered if the necessary equations hold. In particular the candidate generic half scales must satisfy both the singleton-minor gate and the additional augmented square determinant gate. This is not yet their exact finite root enumeration.

## 4. Recovery of the entire nondirty scalar data

At a candidate generic half-scale pair passing these gates, \(R,Q,\alpha,K\) are fixed. Use the established mixed Cauchy identities. The normalized numerator polynomials are
\[
\widehat P_2=Z+\alpha D,\quad
\widehat V=T_Z+\alpha T_D,\quad
\widehat U=(\widehat P_2-R\widehat V)/Q .
\]
The last expression is the exact polynomial quotient for any actual tableau, since \(Q\ne0\). Its divisibility and degree at most four are further checks. The actual singleton hull satisfies
\[
H_s=\kappa(D\widehat V^2-\widehat U\widehat P_2).
\]
It is monic of degree nine, so the bracket must have degree nine with nonzero leading coefficient; monicity determines \(\kappa\) uniquely. Thus all three original numerators \(U,V,P_2\) are fixed, and so are the two label hulls \(H_d,H_s\).

Every actual label is among their finitely many roots. The roots must be the stipulated distinct real labels, with the appropriate nonfixed double guards and the previously established true fixed-singleton rules. By the mixed Cauchy theorem, at each nonfixed singleton its \(v\)-read and ordinary weight are uniquely recovered by the exact local residues; at a fixed occupied singleton the nonzero \(v\)-read is \(R(x)\) and the genuine \(bv\)-residue recovers its weight. At each genuine double host, the two distinct \(v\)-reads are the roots of the true local quadratic \(Y^2-R(x)Y-D(x)Q(x)=0\); the two weights then solve the two ordinary and \(bv\) pool equations with their nonzero two-peer determinant. There are only finitely many possible assignments of these recovered roots and weights to physical positions. The first-seven inlet assignments and the sole middle pair can be required as explicit guards. The literal endpoints and separate quadratic pair are not asserted recovered by this scalar census.

## 5. The actual middle advance matrix is unique for each such physical ordering

For a fixed candidate chronological assignment of the nondirty scalar data, recover the original and reflected grade-five zero-inlet middle columns, not just their scalar models. At the forward end a basis of scalar models is
\[
f,\quad Jf,\quad Xf,\quad X+\frac{\rho-1}{2p}X^2,\qquad
f=X^2(X-p)^2 .
\]
This follows from the true fresh scalar model theorem \(\pi(0)=0,\pi'(p)=\rho\pi'(0)\); the reflected basis is its genuine opposite-end version.

For each such model \(\pi\), its actual full representative away from the literal endpoints and quadratic pair has the form
\(\pi(c_i)+\gamma D(c_i)+v_i L_2(c_i)\), \(\deg L_2\le2\).
At its actual first paired label \(p\), the two zero read equations and unequal \(v\)-values give \(L_2(p)=0\), \(\gamma=-\pi(p)/D(p)\). The latter division is earned by the nonfixed first-pair marker. At the three genuine early harmonic singleton labels, zero read in the true prefix forces
\(L_2(x)=-(\pi(x)+\gamma D(x))/v_x\).
These are three distinct nonzero \(v\)-reads, so unique quadratic interpolation recovers \(L_2\); its required additional root \(p\) can be checked. The reflected representative is recovered in physical coordinates in the same way, using \(q\) and its three genuine reflected harmonic singleton labels. The quadratic-peer correction does not affect any middle site.

Hence the actual middle representative matrices \(U_M,V_M\) are determined by the candidate recovered nondirty data. The [sparse-endpoint theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-middle-sparse-endpoint-exclusion/README.md) proves that their first four and last four rows, respectively, are invertible in every actual tableau. Write \(U_-\) for the first four rows of \(U_M\), \(V_+\) for the last four rows of \(V_M\), and \(B_+\) for the genuine nonzero diagonal weights of the last four middle sites. These are earned invertibilities for actual tableaux and further checkable guards at a candidate.

Let \(G_A\) be the exact once-advanced scalar pairing \(\int g J f\) of the four recovered forward/reflected model bases. Since the true strict middle \(A_M\) has zero first row and zero last column, its only possible advance block is the four-by-four last-row/first-column block \(\mathcal A\). Its original paid equality is precisely
\[
G_A=V_+^\top B_+\mathcal A U_- .
\]
Therefore the actual block is necessarily the unique matrix
\[
\boxed{\mathcal A=(V_+^\top B_+)^{-1}G_A U_-^{-1}.}
\]
Its entries are recovered from the original tableau identities; one should not fit a merely scalar-equivalent advance matrix. Check the required strict zero pattern in its physical order, the remaining paid clock and ordinary pairings, and the actual grade-four commutator identities. The resulting exact finite candidates must still pass any further original-tableau equations involving outside-middle sites. No claim of sufficiency or final exclusion is made here.

Thus the generic branch is reduced to a finite scalar and actual middle-block search, with the finite-support exceptional rank strata identified separately.

## Replay

The very small exact replay uses the regular mod-13 point from the pinned finite half-scale theorem and verifies the square coefficient and augmented determinant nonidentities. All other deductions are the algebraic recovery proofs above. Measured cold exact replay 0.072 s, exit 0.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python replay.py | diff -u replay.expected.txt -
