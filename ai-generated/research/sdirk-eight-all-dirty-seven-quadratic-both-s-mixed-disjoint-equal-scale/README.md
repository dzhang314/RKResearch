# Mixed-count disjoint \((2,1)\): equal reverse scale is impossible

Work over a characteristic-zero field with a strict ten-stage SDIRK tableau of ordinary order at least eight, every literal quadratic defect nonzero, exactly seven clock labels, and the genuinely quadratic seven-clock singleton graph. Both physical endpoints are singleton. Orient by the actual weighted mirror so that one true three-row prefix is S,D,D with doubled labels \(p,q\) in their literal order; the other has just one later D and one later S. Here its doubled label \(r\) differs from both \(p,q\). This is the disjoint mixed-count case, not a branch of the former disjoint \((1,1)\) proof. The packet excludes **reverse residual scale \(\lambda=1\)** in all phases.

## Equal endpoint reads force two kinds of parity

Use diagonal-one axis \(y=x-1\), with literal endpoints \(0,H\), and center \(w=y-h\), where \(h=H/2\), \(m=1+h\). The actual quadratics \(R\) and \(C=A_2+BR\) have equal values at \(\pm h\), namely \(1/2\) and \(2L_4(h)\); no nonzero assumption on \(L_4(h)\) is used. They are both even, since \(H\ne0\). Thus the true degree-four singleton polynomial \(L_4-RC\) is even. If the paid later reverse S is \(t\) in original coordinates, the hidden fourth singleton is \(H-t\). All of \(0,H,p,q,r,t,H-t\) are pairwise distinct.

The [seven-clock factorization](../sdirk-eight-all-dirty-seven-clock/README.md) gives \(L_3-F_*L_4=P_3R\), after a nonzero scalar normalization of the cubic \(P_3\) for the doubled labels. If the true affine \(F_*\) has nonzero constant coefficient, the even part implies \(R\mid L_4\), then the full equation gives \(R\mid L_3\). But \(L_3\) and \(L_4\) are coprime: at \(w=0\) the latter is \(3m^4/35\ne0\), and at \(w^2=3m^2/5\) it is \(-12m^4/175\ne0\). Hence \(F_*=\sigma w\) is odd. The genuine degree-five factorization gives \(\sigma\ne0\), and \(P_3\) is odd because \(R\) is even and the field is a domain. Accordingly the three genuine doubled coordinates are the center and a pair \(\pm d\), \(d\ne0\). This is parity of the actual polynomial data, not a reflection assumption on the tableau.

## Literal locations, own-axis taps, and two independent kinds of reads

Write \(u\) for the actual second offset in the SDD orientation, so \(p=u\). The forward arithmetic phase has \(q=2u\) and paid \(f_p=k(u)/2,\ f_q=N(u)/(2D(u))\); the forward star has \(q=2-u\) and both equal to \(k(u)/2\). The latter describes both actual orders by taking their own genuine second offset, not by swapping rows. Use \(k,D,N\) and all the [literal guards](../sdirk-eight-all-dirty-seven-quadratic-both-s-mixed-share-rank/README.md#physical-coordinates-and-all-nine-types) from the actual first-three formulas. At the other end \(v=H-r\) is its reflected D offset. Use later S offsets \(2v,v/2,2-v\) for reverse A2,A3,star; the paid reverse pair is in that orientation's own tap law. Denote its known normalized D and S defects by \(f_r,\rho_t\). Here \(\lambda=1\), so they are also the original defects.

Exactly one of \(p,q,r\) is the center. If the center is \(p\), then \(H=2p,\ r=2p-q\); if it is \(q\), then \(H=2q,\ r=2q-p\); if it is \(r\), then \(H=p+q,\ r=H/2\). Thus all candidates are in the \(2\times3\times3\) one-variable meshes; six or seven distinct clocks are not presumed after taking such a mesh. In any mesh an identity making two required labels equal simply excludes it.

For the noncentral doubled offset \(d\), actual \(L_4(d)\ne0\), and
\[
 \sigma=\frac{d^2-3m^2/5}{L_4(d)},\qquad
 \eta=\frac1{\sigma}+\frac{6m^2}{7}-d^2,\qquad
 R(w)=\frac{w^2-\eta}{2(h^2-\eta)} .
\]
The first is the paid ratio at a doubled clock, the second the coefficient comparison of
\[
 L_3-\sigma w L_4=-\sigma w(w^2-d^2)(w^2-\eta),
\]
and the last normalizes the actual quadratic by the endpoint value. Let \(x_t=t-h\). The exact rear S equation is \(R(x_t)=\rho_t\). The even \(C\) is determined by \(C(h)=2L_4(h)\) and \(C(x_t)=L_4(x_t)/\rho_t\); the latter divides only by the true nonzero defect and \(x_t^2-h^2\ne0\). At each of the three physically known D copies \(i\), set \(X_i=L_4(w_i)-f_i C(w_i)\) and \(U_i=f_i(f_i-R(w_i))\). They satisfy \(X_i=B U_i\) with one true \(B\), so all three two-by-two minors vanish. This uses no unidentified mate or guessed fourth row. Both physical \(f_i\ne0\) and \(f_i-R(w_i)\ne0\) are true because \(L_4-RC\) has only the four singleton roots.

## Exact replay

All nine identically impossible meshes are rejected by a required clock coincidence: forward arithmetic with \(p\) centered, reverse A2 when \(r\) centered, reverse A2 with arithmetic \(q\) centered, or reverse star under any forward-star center placement. The other nine meshes use the exact rear S row and the three paid D minors. After true guard factors are removed, the nonzero numerators have joint unit gcd in \(\mathbb Q[u]\) in every remaining mesh. The checker audits every denominator and verifies the clock-coincidence census. No modular calculation, ordering, or assumption that graph roots split is used.

Run `SYMPY_GROUND_TYPES=flint python check_equal_scale.py` using SymPy 1.14/python-flint 0.8. The [native scalar companion](../../lean/RKCert/Research/SDIRKEightDirtySevenBothSingletonMixedDisjointEqualScale.lean) checks the centered cubic coefficient identity and the two-read clearing, not the full tableau ingress or univariate census. The complementary \(\lambda\ne1\) and general numeric stage interval remain separate.
