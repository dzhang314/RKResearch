# A common root at the actual fourth is impossible for a quiet eighth

In the ten-stage strict order-eight SDIRK one-dirty-first, nine-distinct nonfirst, eight-ordinary plus one reverse-live silent chart, let the actual ordinary silence be physical **8**. Suppose T is genuinely quadratic and S a genuine combination of the shifted Legendre cubic and quartic. If the ordinary fourth is a common root of S,T, there is no such tableau. This is a characteristic-zero calculation for both star and arithmetic literal heads and both signs. It covers repeated roots of T and a possible common root at another physical clock, including physical fifth. An endpoint weight ratio is not imposed. The unrestricted real stage interval remains **10–11**.

## Actual fourth and fifth equations

Use X=c/γ, t=1/γ−1, s=c₄/γ, Y=c₅/γ and v²=2. Let A=2+v and B=2−v (star) or 3+2v (arithmetic). Write H for the literal fourth amplitude cubic, C,L for the monic normalized Legendre cubic and quartic. The [signed ordinary read](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-pure-cubic-silent8-closed/README.md#signed-low-degree-cofactor-valid-at-shared-roots) is bᵢhᵢD₈′(cᵢ)=μT(cᵢ) and S=T h, up to the fixed nonzero normalizations. At fourth it gives the **actual H(s)=0**. Normalize H to be monic, and keep its whole cubic quotient ring over Q(v), without selecting an irreducible factor or a real embedding. Its cubic coefficient is an explicitly invertible element of Q(v). Both literal readings hA,hB are nonzero.

Mark the common factor and set
```
 q(X)=[L(s)C(X)−C(s)L(X)]/(X−s),
 l(X)=[(B−X)q(A)/hA+(X−A)q(B)/hB]/(B−A).
```
The source computes Res(C,L)=27(t+1)¹²/274400000, nonzero since t+1=1/γ. Genuine mixture forces both L(s),C(s) nonzero. Thus q,l are S/(X−s), T/(X−s) at one common nonzero scale. For any other physical i, q(i)=l(i)hᵢ, whether or not l(i) is zero. We do not replace the actual fourth h₄=0 by a canceled rational reading; we do not invert l(Y).

Take the [original paid fifth equations](../sdirk-eight-quadratic-mixed-quartic-one-shared-fifth-hole/README.md#mark-the-actual-hole-not-its-continued-amplitude). The three actual columns h,Xh,L are independent even if S,T share a factor: multiplying a relation by T gives a polynomial relation (a+bX)S+eTL=0 on nine distinct nodes. The term TL of degree six forces e=0, then a=b=0. The actual fourth graph pivot cannot vanish: if it did both corrected fourth graph residuals would vanish; on star these are 1/4 and on arithmetic their original s-resultant is a nonzero constant in Q(v). Consequently the actual fifth compatibility polynomial Q(s,Y,t) of Y-degree two must vanish. For ν=A,τ, put zν=(Y−A)(Y−B)(Y−s)Pν−EνH(Y), where Eν,Pν are the two paid original tap slopes and residuals. Their actual equations read zν+Eνh₅=0, without dividing by a slope or requiring h₅≠0. Hence both cubics
```
 Zν=(l(Y)zν+Eνq(Y))/[(Y−A)(Y−B)]
```
vanish. Each monic linear division is multiplied back in the original fourth algebra; the two denominators are physical differences. Use the three fixed-grade Y-Sylvesters U₀=Res(Q,ZA), U₁=Res(Q,Zτ), U₂=Res(ZA,Zτ), of grades (2,3),(2,3),(3,3). At a true Y all vanish even if an input loses leading degree. These algebraic consequences involve no fifth nonzero condition.

The [corrected actual rear](../sdirk-eight-silent-eighth-entire-arithmetic-closed/TERMINAL-WEIGHT-ERRATUM.md#what-the-actual-reads-give) has φ(u)=u³−4u²−u+2=0, k=1+2u−u², and 2h(t−u)=k h(t). The distinct terminal clocks differ from the marked fourth; cross multiplication gives the necessary norm
```
 U₃=Res_u(φ, 2q(t−u)l(t)−kq(t)l(t−u))=0.
```

## Exact height obstruction and checks

For each Uⱼ take the norm over the whole monic fourth cubic, then over v²−2. A root in any fourth component makes its norm zero; this also holds for a product algebra. For a scalar in the cubic algebra its norm is its cube. All other norms use the original monic fourth and a reduced polynomial representative: a height-dependent leading-degree drop cannot remove a finite common fourth from the Sylvester determinant. Divide only rational numeric content to form primitive univariate polynomials. For **both** heads the exact four degrees are 192,192,360,234. Already the degree-192 first projector and degree-234 gap norm have gcd one **over Q**. This directly rules out a finite characteristic-zero height, without any assumed good reduction of a tableau, fifth, fourth or weight. As an independent certificate each degree is retained and the pair is coprime at both 65537 and 65521.

Run `python -Bu certify.py` and `python -Bu direct.py` with python-flint 0.9.0 and SymPy. Beyond the linked source packet for the marked fifth and its public dependencies no stored input is needed. At 12289, the independent check uses both literal signs: the fourth cubic stays irreducible in each star orientation and splits 1+2 in each arithmetic orientation. It reconstructs the two fifth taps from the actual three-predecessor Vandermonde at trial amplitudes 0 and 1, recovers the three Y polynomials at four ordinary test values and checks a fifth, reconstructs the original u polynomial, then computes the four fixed-grade determinants and multiplies all component norms. It checks their primitive scalar traces up to constant nonzero normalization at **362 heights**, exceeding all four degrees. The public Init module records four complete bounded-lane modular Bézout identities; it does not formalize the tableau extraction. Run `python stock.py LEAN EMPTY_DIRECTORY` for the separate public consumer as well.
