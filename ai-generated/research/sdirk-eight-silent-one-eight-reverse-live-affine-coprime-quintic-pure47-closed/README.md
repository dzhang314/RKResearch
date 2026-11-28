# Pure affine-coprime quintic, physical silence 4–7

This excludes the remaining pure-quintic placements in the strict ten-stage order-eight reverse-live nine-site chart over any characteristic-zero field, without ordering. Physical first is ordinarily and reversely silent and has the sole nonzero quadratic defect. The other nine actual clocks are distinct. Eight are ordinarily active and the one ordinarily silent \(\zeta\) is actually reverse-live. The reverse numerator \(T\) is affine, the mixed numerator \(S\propto L_5\) is genuine quintic, and \(S,T\) are coprime. Here \(\zeta\in\{4,5,6,7\}\), so eighth is ordinary. Both actual literal fronts and both ordinary eighth rear phases are kept separate.

## Common five true ordinary pegs

Use the [pure-quintic profile and explicit cofactor](../sdirk-eight-silent-one-eight-reverse-live-affine-coprime-quintic-pure23-closed/README.md). For normalized literal fronts \(A_0,B_0\), the two physical amplitudes fix
\[
 h(X)=\frac{\gamma\Delta L_5(X)}{Q(X)},\qquad
 Q(X)=\gamma q_0+q_1X,\qquad D_8=\ell_5 R_3+\lambda P_Q ,
\]
where \(\ell_5=L_5/252\), \(R_3\) is monic cubic and \(B(\ell_5,P_Q)=Q^2\). The true ordinary interpolation equation uses only precision seven. Every physical \(Q(c_i)\ne0\) from coprimality; every ordinarily weighted \(L_5(c_i)\ne0\) from its true nonzero deflated amplitude. No continued amplitude is assigned at a pole.

Let \(a=c_2,b=c_3,x=c_{10}=1-\gamma,c=c_9=x-\gamma u\), and \(d=c_8\). The actual ordinary star or arithmetic rear sets \(d=x-\gamma(2-u)\) or \(d=x-2\gamma u\) respectively, and pays the polynomial \(F(\gamma,u)=0\) from the [true tail comparison](../sdirk-eight-silent-one-eight-reverse-live-affine-coprime-quintic-pure23-closed/README.md#exact-pure-quintic-literal-orientations). Its degree is four or seven in \(u\) after only the genuine pads, and \(17\) in \(\gamma\). It does not use any actual silent label or silent amplitude.

The five clocks \(a,b,d,c,x\) are genuinely ordinary for every contemplated physical \(\zeta\). Their evaluation of the shape of \(D_8\) forces the determinant for columns \(L_5,XL_5,X^2L_5,P_Q,X^3L_5\) to vanish: the true joint coefficient vector has monic last entry. Divide off the actual Vandermonde using polynomial Newton divided differences. The quotient \(N_{\rm raw}\) has \((u,\gamma)\)-bidegree \((8,32)\). It contains exactly the stated product \(L_5(a)L_5(b)\); removal of this actual nonzero product gives \(N\) with bidegree \((8,22)\). The [native determinant lemma](../../lean/RKCert/ReviewedNative/SDIRK8AffinePureQuinticOrdinaryPegs.lean) uses only the monic coefficient vector and works over a commutative ring, with no chosen linear independence or reduced-clock pivot.

## Full exact diagonal and two different fourth tests

The exact padded resultant \(\operatorname{Res}_u(F,N)\) has \(\gamma\)-degree \(224\) for star rear, \(290\) for arithmetic rear. Exact multiplication verifies its division by
\[
 \gamma^{32} L_5(a)^2 L_5(b)^2 C_{20}^2
   \quad\text{or}\quad
 \gamma^{32} L_5(a)^2 L_5(b)^2 C_{20}^2 D_4^2
\]
respectively, where \(C_{20}=q_1^5L_5(-\gamma q_0/q_1)/(L_5(a)L_5(b))\) is the actual coprime guard and \(D_4=L_5(x)/(2x-1)\) the actual terminal-amplitude guard. Only these genuine factors are removed, in the original quadratic coefficient field. Retained exact degrees are \(132,190\). No reduced \(u=0,1,2\) value, vanished denominator, or incomplete factor is used as a guard.

For the actual \(s=c_4/\gamma\), keep the true literal cubic \(Q_4(s)\) constructed from \(H_4(s)\) and the two physical predecessor pads. Use one of the following **different** necessities.

* **Actual silent \(\zeta=4\):** its genuine clock is \(z=\gamma s\), not an ordinary peg. The true affine comparison \((x-z)h(c)=k(c-z)h(x)\) produces \(G_4(s)\) after multiplying the two actual \(Q\) denominators and removing only \(u\ne0\). Apply it as an affine polynomial in actual \(s\), without dividing its slope. The second native lemma checks that the original physical slope is nonzero, but the arithmetic needs no inversion of its residue.
* **Actual silent \(\zeta=5,6,7\):** fourth is ordinary. Add its true physical clock \(\gamma s\) to the five common ordinary pegs. All five-row divided determinants using this fourth and any four of the other pegs are necessary. They are computed without dividing a residue of an ordinary clock difference. The actual extra \(\zeta\) is never a peg in this argument and is not exchanged with another physical row.

## Complete verified local arithmetic

At \(p=1009,t=285\), each exact diagonal retains its full degree and nonzero constant. All \(25\) \(\gamma\) factors across the four phases are retained, with multiplicities. In all their fields \(F,N,Q_4\) retain their full degrees. Factoring each complete \(F,N\) gap gcd gives \(30\) finite gap fields, including quadratic extensions where necessary. In each field \(Q_4,G_4\) have gcd one for \(\zeta=4\), and \(Q_4\) and the family of divided determinants have common gcd one for \(\zeta=5,6,7\). The successive full-degree unit-leading parents make the actual \(\gamma,u,s\) algebraic and integral at the indicated place of the quadratic coefficient field. Factor computations check the full product. No good reduction of the hidden tableau or weights is asserted.

## Complete pure-quintic placement ledger

* [Actual silent 2/3, four front/rear phases](../sdirk-eight-silent-one-eight-reverse-live-affine-coprime-quintic-pure23-closed/README.md).
* **Actual silent 4–7**, this packet, both ordinary-eighth rear shapes.
* [Actual silent eighth, both fronts](../sdirk-eight-silent-one-eight-reverse-live-affine-coprime-quintic-pure8-closed/README.md), via the degree-independent fixed-gap theorem and a separate physical tail law.

Thus the **whole pure \(S\propto L_5\) affine-coprime quintic** is excluded within the stated nine-site chart. This does not exclude mixed degree-five \(S\) or the remaining quadratic numerator/support possibilities, and the unrestricted strict SDIRK8 stage interval remains **10–11**.

Run `python3 check_pure_middle.py` with `python-flint==0.9.0`; the replay is standalone. The two native algebra lemmas were checked on Lean/Mathlib `4.36.0`. Chronology and the complete exact arithmetic are source-level.
