# A literal silent-stage census in the remaining low-label ERK16 charts

Let an original real strictly explicit 25-stage tableau have ordinary order sixteen, \(f_8=9\), zero first reverse seed, and \(\dim L_6=7\). Let \(n\in\{1,2,3\}\) be the numerical clock count on the physical support of the quadratic reverse seed. In the [original reverse cyclic decomposition](../erk16-width25-eighth-nine-rank-seven-low-seeds-cyclic/README.md), let \(U\) be the invariant part of \(L_4\) of dimension \(k\). Put \(C=\operatorname{diag}(A\mathbf1)\) and let \(V\) be the maximal \(C\)-invariant part of \(F_5\), of dimension \(j\). Let \(z\) be the number of distinct original nonorigin sites with \(b_i=0\).

**Theorem.** If \(j<k\), then \(z\ge10-k\). Equality forces a specific original ten-dimensional invariant pure space. In the matched case \(k=n\), every original quadratic-seed site is individually live, the literal origin is offseed, and that invariant space is exactly the sum of all nonorigin silent axes and the indicators of the true seed fibres.

In particular at \(n=3\), suppose \(\mathbf b\odot\mathbf q=0\) for \(\mathbf q=2A\mathbf c-\mathbf c^{\odot2}\). If \(z=7\), then \(\mathbf q\) occupies at most two original stages and their individual axes are already in \(V\). In this case \(f_{11}=15\). If \(z=8\), then \(\mathbf q\) occupies at most three original stages. In both cases its support is on at most two numerical clocks. Thus the cases of seven or eight zeros demand a physically small quadratic defect; the theorem does not exclude them.

## 1. Two actual one-rank chains and the weighted trace

The reverse reduction gives \(f_5,f_6,f_7=5,6,7\), \(\dim L_4=5\), \(\dim L_5=6\) and \(\dim L_6=7\). The genuine forward clock steps at grades five and six are the full steps, by the [paid outgoing gain](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean): invariance would cost more than one dimension. The [one-head exclusion](../erk16-universal-grade-four-one-head/README.md) then gives \(j\le2\). The forward one-drop decomposition and two actual marks give
\[
        W_m\coloneqq V+\mathbf w\,\mathbb R[X]_{\le m-1-j}(\mathbf c)
                 \subseteq F_m\qquad (5\le m\le10)
\tag{1}
\]
for one actual \(\mathbf w\), with equality at \(m=5,6,7\).

There are no \(E_8,E_9,E_{10}\) plateaus, by the proof of [the original full-space trace](../erk16-width25-eighth-nine-three-quadratic-labels-full-trace/README.md): a plateau would make its actual annihilator invariant under \(N,Y\), and the quadratic seed and causal theorem would put \(Y\mathbf b\) in that annihilator, despite its nonzero mass \(1/2\). This part of that proof uses no three-label hypothesis. The original \(E_8\) has dimension \(18\) and the paid \(L_5,L_4\) have ranks \(6,5\); thus \(\dim E_9=19,\dim E_{10}=20\) in all present low-label charts. The positive anchored Cauchy map in the [outgoing argument](../erk16-width25-eighth-nine-three-quadratic-labels-invisible-fourth-ghosts/README.md#1-paid-rank-bounds-for-physically-invariant-pure-subspaces) gives \(f_9\le11,\ f_{10}\le13\). These bounds are on the original spaces, with no assumption that all high scalar columns separate.

Each of the next three advances in (1) adds at most one rank. If \(W_7\), \(W_8\), or \(W_9\) were invariant at its respective grade, the respective paid outgoing gain would require \(f_8\ge11,\ f_9\ge12,\ f_{10}\ge14\). Inductively these are all actual strict advances, so \(\dim W_m=m\) through \(m=10\). In particular the clock class of \(\mathbf w\) modulo \(V\) has at least \(9-j\) nonzero distinct clock components, by \(\dim W_9=9\).

The original weighted image of \(F_5\) lies in \(L_4=E_{10}^\perp\) by the pure product budget \(5+10+1=16\). Modulo the reverse invariant \(U\), its image has the form \(\bar{\mathbf h}\,P(C)\) with \(\deg P\le4-k\); there are at least \(10-k\) true nonzero clock components of \(\bar{\mathbf h}\). Each eigenvector of \(V\) has weighted image in \(U\), because an eigenvector's weighted class is supported at one clock, which a nonzero polynomial of degree at most \(4-k\) could not accomplish on those \(10-k\) components. For \(\mathbf w\) and its last \(F_5\)-mark, compare the two fitted polynomials. The latter must be \(X^{4-j}\) times the former: their difference has degree at most \(8-k<10-k\) and vanishes on every nonzero component. If \(j<k\) the degree bound forces the initial polynomial to be zero. Thus \(\mathbf b\odot F_5\subseteq U\), and so are the weighted images of all \(W_m\).

Let \(r\) be the rank of \(\mathbf b\odot W_{10}\). This image is invariant and equals that of \(W_9\): \(U\) is a diagonal invariant space of rank at most three, and all marks needed to generate the complete weighted cyclic subspace of \(\mathbf w\) are long since in \(W_9\). Multiplication by \(\mathbf b\) on \(W_{10}\) has kernel dimension \(10-r\). Its kernel consists of vectors on the actual nonorigin silent axes, since pure columns vanish at the literal origin. Hence
\[
                                z\ge10-r\ge10-k.
\tag{2}
\]

## 2. What a saturated silent census forces

If \(z=10-k\), then \(r=k\), and \(W_{10}\) contains the full nonorigin silent-axis space \(Z\). Its weighted image is \(U\). Since \(U\) is invariant, for each original \(\mathbf v\in W_{10}\) lift \(C(\mathbf b\odot\mathbf v)\) through the same weighted image and subtract that lift from \(C\mathbf v\). The result belongs to \(Z\). Thus \(W_{10}\) itself is invariant.

If \(k=n\), the reverse \(U\) is the span of the \(n\) signed seed-fibre rows. At saturation its equality with the weighted image proves that every physical nonzero seed entry has nonzero \(b_i\) and the original origin is offseed. Also the original \(F_5\) is uniform on every physical seed fibre by the genuine product \(\mathbf d\odot F_5\subseteq U\); every \(W_m\) inherits that uniformity. A lift of the signed row of a single seed fibre has nonzero uniform value on the fibre, so \(b_i/d_i\) is constant within it. Off that fibre its weighted image is zero; since all actual silent axes \(Z\) belong to \(W_{10}\), subtract its silent part to obtain the physical indicator of the fibre. The resulting \(k\) indicators and \(Z\) give a direct sum of dimension ten, hence exactly \(W_{10}\).

At \(n=3,z=7\), the [full-space trace](../erk16-width25-eighth-nine-three-quadratic-labels-full-trace/README.md) gives \(\dim E_{11}=21\). The same positive anchored Cauchy argument with scalar degree five gives \(f_{11}\le21-6=15\). The invariant \(W_{10}\) of rank ten forces \(f_{11}\ge15\): use five nonzero failed clock blocks in the paid outgoing Hermite theorem. The nodal positivity proof needs scalar test degree at most four on \(F_{10}\), paid since \(10+4+1\le16\); the scalar product degree is at most nine. The same proof asks for primitive input degrees through nine, also paid into \(F_{11}\). Therefore \(f_{11}=15\).

## 3. The genuinely silent quadratic defect at seven and eight zeros

Suppose \(n=3\) and \(\mathbf b\odot\mathbf q=0\). The quadratic defect is nonzero: at the first physical nonzero abscissa, its value is minus that abscissa squared. In (1) write \(\mathbf q=\mathbf v+P(C)\mathbf w\) with \(\mathbf v\in V\). Since \(C^3\mathbf q\in F_5\), the bound on the number of true clock components of \(\mathbf w\) from \(W_9\) makes the polynomial comparison exact, and if \(P\ne0\) then \(\deg P\le1-j\). In the weighted quotient by \(\mathbf b\odot V\), the cyclic generator is killed by \(P(C)\). This gives
\(r\le \dim(\mathbf b\odot V)+\deg P\le1\). By (2) this would require \(z\ge9\). Thus when \(z=7\) or \(8\), \(\mathbf q\in V\). Its support uses at most \(j\le2\) actual numerical clocks.

Let \(S\) be the actual physical support of \(\mathbf q\), a subset of the nonorigin silent stages. The genuine products \(\mathbf q^{\odot2},\mathbf q^{\odot3}\), and \(\mathbf q\odot\mathbf w\) lie in \(F_4,F_6,F_7\), respectively, and are supported on only those same at-most-two numerical clocks. For any such column its class modulo \(V\) in \(F_7=W_7\) is given by a polynomial of degree at most \(6-j\) times the class of \(\mathbf w\). This polynomial would have at least \((9-j)-2=7-j\) distinct zeros away from the support. Hence all three columns belong to \(V\). The same reasoning puts \(\mathbf q\odot\mathbf v\) in \(V\) for each \(\mathbf v\in V\).

On each numerical fibre the nonzero values of \(\mathbf q\) number at most the rank of \(V\) on that fibre, by applying Vandermonde to its first three pointwise powers. Because \(V\) is clock invariant, the actual indicators of its distinct nonzero-value blocks on these fibres are also in \(V\). There are at most two such blocks in total. If there are two, their indicators span \(V\); if there is only one, \(\mathbf q\) is a nonzero constant on \(S\). In either case \(V|_S\) is invariant under componentwise multiplication and division by the nonzero entries of \(\mathbf q|_S\). From \(\mathbf q\odot\mathbf w\in V\) we obtain \(\mathbf w|_S\in V|_S\), so \(W_{10}|_S=V|_S\) has rank at most two.

At \(z=7\), \(W_{10}\) contains all silent axes; hence this restriction has rank \(|S|\), and \(|S|\le2\). Moreover the products \(\mathbf q\odot V\subseteq V\), supported on \(S\), give every individual axis there because the restriction has full rank and \(\mathbf q|_S\) has no zero entry. At \(z=8\), the weighted kernel on \(W_{10}\) has rank \(10-r\ge7\) inside the eight-dimensional silent-axis space, so its restriction to \(S\) has dimension at least \(|S|-1\). The same bound of two gives \(|S|\le3\). These statements distinguish individual zero weights from repeated clocks or signed zero pools.

This is a written deduction from the original paid ranks, not a new unconditional stage bound or a native Lean theorem.
