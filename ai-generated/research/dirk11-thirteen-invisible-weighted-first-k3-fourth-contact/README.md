# No intervening ghost can reuse the fourth ordinary clock in K3

**Scope and result.** In normalized characteristic-zero weighted-first DIRK11/13 with **exactly three** reverse \(h\)-only ghosts between the fourth and fifth proper weights \(b=1\) and \(a\), the actual hull satisfies \(\Gamma(1)\ne0\). Thus neither later ghost can reuse the numerical clock at \(b\); the first ghost was already proved foreign to all ordinary clocks. Generic K3, other chronologies and unrestricted DIRK11 remain open. Real DIRK11 stays at 13–14.

## 1. The literal fourth row reduces the contact to the old cubic quotient

Use the [actual K3 ingress and paid affine gate](../dirk11-thirteen-invisible-weighted-first-three-before-fifth/README.md), its common monic \(P,G,V\) scaling, and notation \(R=XS,\ T_4=(X-1)S,\ \delta=IR-I(XR),\ H_c=XJ_4(zX)\). In the genuine difference
$$
NW((X-1)R)+W(\delta)=\Gamma(X)G+\varepsilon L ,
$$
the first left term vanishes at the actual fourth proper row. Its only possible source taps are the later \(a\) and the physically later forward origin. Thus \(\Gamma(1)=0\) gives \(\delta(1)=\varepsilon H_c(1)\), with \(H_c(1)=J_4(z)\ne0\).

Write \(\Gamma=(X-1)\widehat\Gamma\). In the four-sample quotient \(\Gamma P_\gamma=\delta-\varepsilon H_c\). The numerator below has the exact polynomial factor \(X-1\). Cancel it from this congruence modulo \((X-1)S\) and use \(P_\gamma\equiv P\pmod S\):
$$
P\widehat\Gamma
=\frac{H_c(1)\delta-\delta(1)H_c}{(X-1)H_c(1)}\pmod S .
$$
The first ghost \(r\ne1\) and the remaining member of the three-root hull are roots of the exact quadratic \(\widehat\Gamma\). Let \(\Pi=(p+6)P\) and \(M_\Pi\) be its multiplication on the monic cubic quotient by \(S\). The polynomial
$$
\Phi_b=\operatorname{adj}(M_\Pi)\frac{H_c(1)\delta-\delta(1)H_c}{X-1}\pmod S
$$
is a live multiple of \(\widehat\Gamma\): the actual old \(P\) samples, \(p+6\), \(H_c(1)\), and \(M_\Pi\)'s determinant are live. Thus \(\Phi_b(r)=0\). The formal projection instead uses the adjugate with **no inversion**, so lost-guard fibres are retained.

## 2. Exact projection and the exceptional field

Take \(\operatorname{Res}_{3,2}(F^\#,\Phi_b)\) using true cleared \(F^\#=10(2p+3)H^2F\), with fixed Sylvester caps. Then take the full monic \(p\)-cubic and \(a\)-quartic norms. The ordinary quartic leader \(132z^5J_4(z)\) is the only variable denominator. The exact reduced degrees are **948/1320**. Remove only the [proved impossible ordinary factors](../dirk11-thirteen-invisible-weighted-first-k3-a-contact/README.md#2-a-complete-exact-ordinary-clock-projection). The positive primitive degree-402 support has exactly irreducibles **D30,D372** and is saved as ascending integer coefficients.

D30 is the same primitive \(H=0\) guard field as in the fifth-alias proof. The **new** relative resultant has full-tower rank 10 on its 12-dimensional ordinary algebra at the good place \(103,z+100\); the two monic derivative norms and \(p(p+6)\) are units. Independently, the exact characteristic-zero ordinary quartic has gcd degree 2 with \(\operatorname{Nm}_p(H)\).

At a guard coordinate \(H=0\), the [cleared formal anchor](../dirk11-thirteen-invisible-weighted-first-k3-a-contact/README.md#3-the-two-exceptional-fields-are-exactly-occupied-by-forbidden-guards) gives \(S=(X+s_2-p)q,\ q=X^2+pX+p^2/(p+6)\). Then \(\Pi=(p+6)Xq\) is a multiple of the degree-two divisor \(q\) of \(S\), so its multiplication on the cubic quotient has rank at most one and its adjugate is zero. These exact guard coordinates occupy at least two kernel dimensions of the new resultant. Modular rank gives at most two exact dimensions, and the ordinary algebra is étale. Thus there is no other zero coordinate and no point with live \(H\) in D30.

## 3. Both possible second-ghost placements in D372

At the good place \(103,z+37\), exact transposed multiplication cofactors in the **whole** degree-372 field recover \(a,p,r\). Use the first three transposed rows of the quartic filter (conditional \(p\)-norm), the first two of the conditional cubic filter (relative resultant), then the first two of multiplication by \(\Phi_b\) in the live monic first-ghost cubic. Each zeroth cofactor is a unit. The normalized evaluation vector \((1,x,\ldots)\) is a kernel vector and forces the recovered first/zeroth cofactor ratio at any actual root. Residues are \(a=57,p=45,r=25\), with the actual old and fourth fits' inverse operands live.

The other root \(q=-[\Phi_b]_1/[\Phi_b]_2-r\) has residue 20. According to which later ghost reuses \(b\), the actual **second** ghost is \(s=1\) or \(s=q\). The original genuine grade-seven affine word \(e_0+e_1s\) has residues **96** and **39**, both nonzero. Independently the genuine second-marked cubic divided by \(X-r\) has residues 82 and 66. No third-ghost diagonal relation is asserted. This rejects both placements throughout the exact field, without reducing any tableau.

## Replay

With SymPy and python-flint:

    python3 project.py
    python3 check-guard.py physical.txt
    python3 check-regular.py physical.txt

The exact projection takes tens of seconds and can regenerate **physical.txt** with **--output**. **DIRK11WeightedFirstK3FourthContact.lean** checks the scalar synthetic identities and the cleared two-placement affine condition over commutative rings. The actual chronology and whole-field argument are separate.
