# Genuine mixed quintic at silent eighth: finitely many tableaux in the remaining single-hole chart

Let a strict ten-stage SDIRK tableau of order at least eight have a sole quadratic-defective stage at first with zero ordinary and reverse weight; the nine later clocks are distinct, exactly eight have nonzero ordinary weight and physical eighth is the further ordinarily silent, actually reverse-live stage. Take T genuinely quadratic and S=(X−ρ)L₄+ηL₃ genuinely quintic with η≠0, using the shifted monic Legendre polynomials. In characteristic zero, **if S and T have a common factor there are only finitely many such tableaux**. The [double-hole repair](../sdirk-eight-mixed-quintic-two-ordinary-holes-weight-independent-eighth/README.md) and [ordinary fourth/fifth repairs](../sdirk-eight-mixed-quintic-fifth-hole-weight-independent-eighth/README.md) leave exactly one common root, at physical 6 or 7. Either choice and a repeated root of T at that one location are included. We do **not** assume b₉=b₁₀; the [prior diagonal](../sdirk-eight-silent-eighth-single-hole-diagonal-finite/README.md) and [aggregate](../sdirk-eight-silent-eighth-single-hole-clocks-finite/README.md) deductions that used the unweighted endpoint comparison remain historical, conditional calculations, not proofs of their original particular diagonal values.

| Literal chronology | Distinct possible diagonals per fixed front/gap embedding, at most | Fourth clocks at each diagonal, at most |
|---|---:|---:|
| Star, actual fifth on the head cubic | 3,456 | 21 |
| Star, actual fifth not on the head cubic | 7,632 | 42 |
| Arithmetic, either fifth chronology | 41,376 | 91 |

These are algebraic upper bounds on candidates, not counts of actual tableaux or of real roots. The result does not exclude either physical 6/7 placement on its own, establish emptiness of the shared locus, or address the coprime quintic. The unrestricted real stage interval remains **10–11**.

## Calibrate the actual marked root; do not continue the amplitude there

Write g=γ≠0, A,B the normalized second and third clocks (2+2v,2−2v for star; 2+2v,3+4v for arithmetic; 2v²=1), a=gA, b=gB, q=gs=c₄, q₅=gy=c₅. Let z=gR be the truly marked ordinary hole (sixth or seventh); let x=1−g=c₁₀, c=x−gu=c₉, with u³−4u²−u+2=0, k=1+2u−u². Among the rear relations only [2h(c)=kh(x)](../sdirk-eight-silent-eighth-entire-arithmetic-closed/TERMINAL-WEIGHT-ERRATUM.md#what-the-actual-reads-give) is used in the projection. In the [genuine reduced calibration](../sdirk-eight-silent-eighth-arithmetic-fifth-hole-closed/README.md#the-reduced-shape-is-determined-by-three-real-physical-heads) let

    Φ_R(X)=[L₄(z)L₃(X)−L₃(z)L₄(X)]/(X−z),
    K_P(X)=(b−X)P(a)/h_a+(X−a)P(b)/h_b,
    r_P=[(b−a)P(q)−h_q K_P(q)]/[g(s−A)(s−B)],
    r₀=r_{L₄}=(B−A)D(s) ≠ 0,  r₁=r_{Φ_R},  U=r₀Φ_R−r₁L₄, V=K_U.

H₄ is the actual head cubic, h_q=H₄(s)≠0. The nonzero D(s) follows from the corrected [physical fourth graph](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-regular-fifth-slope-closed/README.md#head-graph-pivot-and-the-true-literal-fifth), not from a fifth comparison being nonzero. All divided polynomial factors are checked in the original field; L₄(z)≠0 by η≠0 and consecutive Legendre coprimality. The reduced pair S/(X−z),T/(X−z) is represented at the same scale by U,V/(b−a), so (b−a)U=Vh on the other genuine sites. The original h(z)=0 is left untouched. The true amplitude parent is Tᵣ=[2U(c)V(x)−kU(x)V(c)]/g, with the original g factor multiplied back.

## A true five-ordinary-node parent instead of the old endpoint-weight comparison

The undifferentiated ordinary cofactor D₈=λT²L₄+S R₃, λ≠0 and deg R₃≤3, gives after deflating the actual marked ordinary z a necessary D₇=λ′(X−z)V²L₄+U R′₃. For the five true nonholes E=(a,b,q,c,x), let Δᵢ be the Vandermonde of the four other pegs times (−1)^(4−i), i=0,…,4. The five cubic cofactor ordinates have zero fourth divided difference. At the three heads V/U=(b−a)/hᵢ, and at c this quotient is 2V(x)/(kU(x)) by the true amplitude gap. Clearing gives the polynomial

    Nraw = Σᵢ Δᵢ(eᵢ−z)V(eᵢ)L₄(eᵢ)Cᵢ,
    Cheadᵢ = (b−a)k h_q U(x)/hᵢ,   C_c = 2h_q V(x),   C_x = k h_q V(x).

At q use C_q=(b−a)kU(x); only the fixed nonzero h_a,h_b need inversion in the coefficient source. The original (g,s,y,R) grades (33,10,0,7) fall to **(25,7,0,7)** after exact division by g⁵(s−A)(s−B)(x−a)(x−b)(x−q), consisting solely of strictness and actual distinct-clock factors. No original or reverse output weight was divided or taken equal to another.

Use the [true fifth taps](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-regular-fifth-slope-closed/README.md#head-graph-pivot-and-the-true-literal-fifth): Eᵢ(h₅−H₄(y))+e₃Pᵢ=0, e₃=(y−A)(y−B)(y−s)≠0, and on arithmetic Q₅=0 has grade two in y. The two original reduced fifth rows are

    Fᵢ=[(b−a)EᵢU(gy)−(EᵢH₄(y)−e₃Pᵢ)V(gy)]/(g²e₃r₀),  i=A,τ.

These remain necessary if the individual Eᵢ vanishes. Star, noncubic has y=(3s−1)/2 and uses F=F_A after substitution. Star, cubic has y=−s−d₁/d₂, d₂≠0 by the actual fifth symmetry and gcd(d₂,d₁)=1, D(Y)=d₂Y²+d₁Y+d₀. The true cubic-specific fifth row is initially [(b−a)U(gy)−H₄(y)V(gy)]/(g² e₃), affine in y. After the actual substitution and multiplication by d₂, its exact original factor D(s) is removed **only then**, since the original head pivot is nonzero. The resulting F has grades (9,0,0,3), independent of the fourth clock. In particular this covers cubic star directly and does not assume the old whole cubic-star ledger.

## Projections on two transverse sections

On either star phase set B=Res_R(F,Tᵣ), L=Res_R(F,N). On arithmetic first use B₀=Res_R(F_A,Tᵣ), L₀=Res_R(F_τ,N), then B=Res_y(Q₅,B₀), L=Res_y(Q₅,L₀). Nominal degrees depend only on the verified original coefficient supports. In particular the R-grades are (3,6) or (3,7), and arithmetic inner y-grades are 12,14 against Q₅ of grade two. Exact fixed Sylvester determinants must vanish at any common *finite* physical clock, even if their fiberwise input degrees drop. Before either finite-field section, `bounds` computes source upper degrees by maximizing the coefficient-degree sum on every fixed Sylvester support (a primal/dual integer assignment certificate). On arithmetic it uses the simultaneous s- and total-(s,y)-degree bounds; for example L₀ has s-,y-,total-grades at most 35,14,42, so [yʲ]L₀ has s-grade at most min(35,42−j). The resulting bounds for (g,s) are:

| | B | L |
|---|---|---|
| Cubic star | (96,12) | (120,21) |
| Noncubic star | (96,30) | (120,42) |
| Arithmetic | (240,66) | (296,91) |

At genuine base-field places (1031,279,316) and (1783,79,191) the probe **g=1** makes both s-grades equal their caps, and each pair is coprime. Therefore the original Res_s(B,L) is not the zero polynomial in g; the grade cap for g equals gdeg(B)·sdeg(L)+gdeg(L)·sdeg(B), giving the three bounds in the table. No actual tableau has been set to g=1. The base field is the compositum of disjoint quadratic/cubic fields Q(v,u); a single simple place suffices to detect an original polynomial, and its conjugate embeddings preserve nonzero. No integrality of any physical unknown at this specialization is required.

To rule out a whole fourth-clock line at a physically possible g, specialize **s=0** in the original coefficient field before reduction. On either star phase B(g,0) has exact degree 90 and valuation 21 at g=0; on arithmetic the corresponding values are 228 and 42. The original fixed resultants and exact multiplication back certify both removals, with no reduced contact lifted. Divide just those powers, since g≠0 for a physical tableau. The remaining degree-69 or degree-186 normalized g-parent has its leading coefficient and constant term units in both reductions. Its companion L(g,0) has actual reduced degree 114 or 284 respectively, and each pair is coprime. Here the first parent alone retains its *known exact* g-degree, which suffices: padding a disappeared leading coefficient of the companion multiplies its ordinary resultant by a power of that unit, not by zero. Thus for any actual g, B(g,s) and L(g,s) cannot both vanish identically in s. The maximum s-degree, 21,42,91 respectively, bounds all fourth-clock choices including degenerate individual polynomials.

## All remaining actual parameters, and formal scope

Star fixes y as above. Arithmetic has at most two y: the [nowhere-null quadratic Q₅](../sdirk-eight-silent-eighth-single-hole-clocks-finite/README.md#no-completely-free-fifth-or-hole-clock) uses exact g-grades 16 and 12 for pairs of its three coefficient-polynomials, with full-degree coprimality at the source places; it does not use any endpoint formula. The new run checks this part only of the old packet. The independent [lost-fifth-slope repair](../sdirk-eight-mixed-quintic-star-lost-fifth-slopes-weight-independent-eighth/README.md) and the arithmetic head-only loss test recover the true h₅ from at least one actual nonzero slope. For each (g,s,y,h₅) there are at most three R. Indeed the determinant of the four power coefficient columns in Φ_R is 27/274400000≠0 in the unscaled marked clock, so these cubics span all cubic polynomials as gR varies. The fifth functional P↦(b−a)P(gy)−h₅K_P(gy), after P↦r₀P−r_P L₄, cannot vanish identically on the cubic space: test P=(X−a)(X−b)(X−q), giving the actual nonzero (b−a)r₀P(gy). This is an identically-nonzero polynomial in R of degree at most three.

The marked node z supplies the original mass b_z U(z)=I(U)=−r₀/2800≠0 by scalar precision and the pure-amplitude tests against the affine V, with the true h(z)=0. Hence J(P)=U(z)I(P)−I(U)P(z) is U(z) times the seven remaining genuine ordinary weights for degree≤7. Let P₆ be the product of the six known ordinary nodes a,b,q,gy,c,x. At the remaining *nonhole* ξ among 6/7 one has J(P₆)=U(z)b_ξP₆(ξ)≠0, as each of these three actual factors is nonzero. Consequently **ξ=J(XP₆)/J(P₆)**, not the conditional old signed terminal monic law. Retain both physical orders of z,ξ. Ordinary weights follow by scalar cardinal integration; reverse scale is fixed by w₁₀=−g²b₁₀ and all physical amplitudes by the reduced pair away from z (at z take actual zero). Given those data the [chronological linear uniqueness proof](../sdirk-eight-silent-eighth-single-hole-clocks-finite/README.md#the-whole-matrix-is-unique-over-this-finite-clockprofile-data) uses the forward four-moment restrictions, nonzero three-tail determinant and bᵀC²A c⁴=1/40; it makes no terminal equality assumption. Thus at most one actual tableau exists per *ordered* calibrated tuple, completing finiteness. No claim that there is even one such tuple or tableau follows.

Run `python -Bu certify.py` (python-flint 0.9.0) to regenerate both original sections and their complete Bézout receipts. `python -Bu direct.py` shares no ancestor geometry, source numerator implementation or eliminant: a third prime 65521 reconstructs both sections from trial fifth amplitudes 0 and 1, direct three-predecessor moments, explicit true reduced pairs and cubic ordinates, with inner and outer interpolation holdouts. Both full polynomial arrays and both normalized Bézout arrays match the source digests in all six sections. The module-first, publicly importable stock Lean file checks twelve no-carry finite coefficient identities, two sections for three phases at two places. It does not formalize the tableau-to-cofactor or linear uniqueness implications. Run `python stock.py LEAN EMPTY_DIRECTORY` for the module and downstream test. 
