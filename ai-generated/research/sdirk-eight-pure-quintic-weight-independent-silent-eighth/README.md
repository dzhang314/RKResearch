# Pure Legendre quintic excluded at the true silent eighth without equal terminal weights

There is no strict ten-stage order-eight SDIRK tableau in the one-dirty-first, nine-distinct-nonfirst, eight-ordinary plus one truly reverse-live silent chart with **physical eighth** the actual ordinary silence, T genuinely quadratic and S proportional to the shifted Legendre quintic. Both literal head types and signs are included, with no coprimality assumption. The proof is characteristic zero after the physical reads, hence applies over the reals. This is an isolated genuine-quintic shape, not all degree-five numerators or all ten-stage tableaux. The unconditional real interval remains **10–11**.

## Original roots and slope guards

Use the [paid signed cofactor for the pure quintic](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-pure-quintic-silent8-closed/README.md#paid-ordinary-signed-cofactor) **before its derivative comparison**. At ordinary sites bᵢhᵢD₈′(cᵢ)=μT(cᵢ), and at all nine S=T h. Normalize S=L₅ monic. The actual degree-seven quadrature and the adjacent Legendre identity give D₈=λT²L₄+S R₃ with λ=−44100μ≠0. Both summands may have degree eight. The cubic need not vanish in leading order.

Write g=γ, 2t²=1, u³−4u²−u+2=0, x=1−g, c=x−gu and k=1+2u−u². The [corrected inverse-column law](../sdirk-eight-silent-eighth-entire-arithmetic-closed/TERMINAL-WEIGHT-ERRATUM.md#what-the-actual-reads-give) gives 2h(c)=k h(x), without any condition on b₉/b₁₀. The first literal pegs a,b have known nonzero hₐ,h_b. At c,x the actual affine bᵢhᵢ=wᵢP₁(cᵢ) with its sole root the reverse-live silent c₈ and both nonzero w/b endpoint readings give nonzero h. The signed reads above show S,T nonzero on all four pegs. There is no division at a putative fourth/fifth hole.

Let E₂=(X−a)(X−b), U=(b−X)S(a)/hₐ+(X−a)S(b)/h_b, α=2S(c)E₂(x)−kS(x)E₂(c), β=2S(c)U(x)−kS(x)U(c). The actual affine gap amplitude and the two head calibrations imply F=αU−βE₂=mT, m=α(b−a). Here the exact gcd of α,β in Q(t,u)[g] is one on both fronts: α=0 would force β=0 on an actual tableau. The quadratic leading coefficient −β is nonzero. With Z=U(c)E₂(x)−U(x)E₂(c), F(x)=kS(x)Z and F(c)=2S(c)Z, so Z≠0. All defining coefficients of the sextic field are original: the two irreducible quadratic/cubic fields are disjoint, and the replay checks the irreducible primitive-element polynomial for t+u and its inverse basis.

The four true pegs determine the actual cubic cofactor by interpolating −F²L₄/S there, with their Vandermonde V to clear differences. For the returned cubic numerator R write D*=V F²L₄+S R. This is a **nonzero scalar multiple of D₈** by the four nonzero S-values; K is its quotient by the four peg factors. The inherited constructor also returns a derivative polynomial: its return slot is ignored and no division, projection or physical assertion in this proof uses that polynomial.

## Actual fourth then actual fifth

Let s=c₄/g, A=a/g and B=b/g. The genuine fourth H₄(s) is the two-predecessor polynomial and E(Y)=(Y−A)(Y−B). Use the three original fourth polynomials
```
 H=(m S(gY)−F(gY)H₄(Y))/E(Y),
 K_g=K(gY),
 O=(VmF(gY)L₄(gY)+H₄(Y)R(gY))/E(Y).
```
Divisions by the two pads are original polynomial identities; the actual fourth differs from both. Evaluating at the physical s gives zero for H and K_g. If F(gs)≠0 the cofactor gives O(s)=0 as well; at a shared fourth F=0 forces the actual h₄=0 by the signed ordinary read, giving O(s)=0 directly. O is a zero-safe fourth equation; it is **not** asserted independent of the other two. The (g,Y) degrees are (13,3),(32,4),(31,4). Their three fixed-Y-grade pairwise Sylvester determinants have exact g degrees 148,145,252 and must vanish even at specialized fourth leading-degree drops. Their original common gcd has degree 103, squarefree part degree 82. Remove only g, true differences x−a,x−b,c−a,c−b, and L₅ at the two true terminal pegs (degrees five each); these account for 15 squarefree degrees. The other listed nonzero shape/head guards remove nothing. The resulting exact monic G(g) has degree **67** on each front. All gcds have been verified by original-field exact divisibility and by a full-leading modular bound, not guessed from modular common factors.

Given an actual s, the next Y=c₅/g is a root of the original cubic K_g(Y)/(Y−s). The [two actual fifth tap equations](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-arithmetic-fifth-cross-zero/README.md) apply here: the nine-site grade-four columns h,Xh,L₄ are independent because (a₀+a₁X)L₅+dT L₄ identically zero on the nine sites would give L₅ dividing dT by gcd(L₄,L₅)=1; genuine quadratic T forces d=0 and then both other coefficients vanish. The genuine fourth graph pivot is nonzero by the original corrected fourth residuals, as in the linked source. In original slope/residual notation both fifth tests are
```
 Eν(s,Y) · [H(Y)−H(s)]/(Y−s) + Pν(s,Y) F(gY) = 0     (ν=A,τ).
```
These follow by multiplying the true row by F(gY) and using F h=mS at fifth. The only remaining cancellation at a physical point is the true difference Y−s along with the padded earlier gaps. The equations remain necessary if F(gY)=0.

At (p,t,u)=(1031,279,316),(1129,203,238), G stays monic squarefree of full degree 67. In every irreducible g component the fourth quartic retains full degree, the three fourth tests have a single common fourth, the monic residual fifth cubic has full degree and is coprime jointly to the two true fifth tests. A proposed characteristic-zero solution has integral g by the monic original G with unit denominators, then integral fourth and fifth because K_g has unit leading coefficient at every residue component. The monic fifth quotient specializes even if the proposed two different clocks collide after reduction. A true finite residue would satisfy all three fifth equations, impossible. Transporting the place under a complex embedding covers all literal and gap conjugates. A third split place 1783 checks both literal orientations afresh, rebuilding the cubic cofactor by four-peg Newton interpolation and the two fitted fifth residuals from actual predecessors over every retained component.

## Verification

With python-flint 0.9.0 and SymPy run `python -Bu certify.py` and `python -Bu direct.py`. The only imports beyond Python packages are the published original pure-quintic source, the [weight-independent pure-cubic field arithmetic](../sdirk-eight-pure-cubic-weight-independent-silent-eighth/README.md), and the actual fifth-row geometry. There is no large precomputed projection. `stock.py LEAN EMPTY_DIRECTORY` checks the public Init-only module and a separate consumer. Its four bounded coefficientwise Bézout certificates include the base derivative, the fourth leading unit and a determinant norm on each genuine fifth cubic. This does not formalize the full tableau-to-polynomial derivation.
