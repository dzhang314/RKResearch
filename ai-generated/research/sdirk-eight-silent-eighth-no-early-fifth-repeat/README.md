# The ordinary fifth must introduce a new clock at a silent eighth

Work in the strict ten-stage SDIRK order-eight floor over a characteristic-zero field. The sole nonzero quadratic defect is on the ordinarily and reversely silent first stage, eight physical weights are nonzero, and the other ordinary silence occurs at physical eighth. Then **c₅ differs from each of c₂,c₃,c₄** for both literal front phases. This makes the four ordinary early stage labels c₂,…,c₅ pairwise distinct. It does **not** assert that c₅ is singleton in the complete tableau, or that it differs from c₁, nor exclude a ten-stage tableau.

Write g=γ, normalized early labels A,B,s,y=c₂/g,c₃/g,c₄/g,c₅/g, v²=1/2, A=2+2v, B=2−2v or 3+4v. The actual terminal labels are x=c₁₀=1−g, c=c₉=x−gu and r=c₈=x−2gu, with u³−4u²−u+2=0 and 2h(c)=k h(x), k=1+2u−u², by the [weight-correct suffix](../sdirk-eight-silent-eighth-entire-arithmetic-closed/TERMINAL-WEIGHT-ERRATUM.md#what-the-actual-reads-give). No endpoint mass ratio is substituted.

## A true repeated fifth forces *both* actual slopes to vanish

The [full nonfirst fourth flag](../sdirk-eight-silent-eighth-full-fourth-flag/README.md) holds with repeated clocks and forces two equal-clock nonfirst stages to have **different** h. The fourth s itself cannot be A or B: its actual two nonfirst strict taps at A,B and its separate first column are uniquely determined there by the three scalar moments; its cubic H(s) agrees with the same earlier h, so this would be a padded twin. Take y=A, B, or s. The earlier row at y has amplitude H(y) whereas h₅≠H(y).

Here is the ingress into the [fraction-free actual fifth graph](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-regular-fifth-slope-closed/fifth_graph.py). Its h derivatives E_A,E_τ are for the *fifth row*, not for a nodal cofactor or for moving an ordinary clock. The two equations are Eᵢ(h₅−H(y))+E₃Pᵢ=0 with E₃=(y−A)(y−B)(y−s). At a repeated y, E₃=0 and the amplitude difference is nonzero, so E_A=E_τ=0. Equivalently, at a fixed y the genuine three nonfirst predecessor taps are affine in the trial h by their scalar moments. At h=H(y) they are exactly the padded earlier row, even before the actual h₅ is inserted; both affine graph residuals therefore have two distinct zeros. The independent replay checks this earlier root and takes the difference of the *actual trial-zero and trial-one stage residuals*.

The fourth graph pivot d(s) cannot vanish: R_A,R_τ have no common root (R_A=1/4 on star), and vanishing d would force both physical residuals zero. The source checks the original identity R_τE_A−R_AE_τ=d J. Thus J(s,y)=0. At y=A,B,s its original fourth degrees are respectively (1,1,1) on star and (3,3,2) on arithmetic. Every factor of each entire J is kept. At every reduced fourth at both proof places the two actual fifth slopes have full g-degree four and their joint g-gcd is squarefree of degree four. No slope or parameter of the coincident h is divided.

## Six or fewer ordinary labels

At each retained (s,g) section the five physical **ordinary** locations

    pe=(gA,gB,gs,c,x)

are distinct and g is a unit; this is checked on the complete finite set, not assumed from the support count. Let N be their monic product and Mᵢ=I(XⁱN), i=0,1,2, I(Xʲ)=1/(j+1). With at most six ordinary labels there is at most one unpegged ordinary site. Quadrature through degree seven would force M₀M₂−M₁²=0 even if its aggregate mass vanished. This determinant is a unit on every (s,g) field. The case of eight distinct ordinary labels is impossible already from the assumed ordinary fifth copy. Only seven remain.

## Seven ordinary labels: remove the *unknown pair* by a signed square moment

Let d₀=gy denote the double ordinary site (distinct from the fourth pivot d). The eight individual nonzero masses now have exactly **one ordinary double**, at d₀, and the other six ordinary sites are singleton **among ordinary rows**. Physical r may be a singleton silent clock or may equal an ordinary clock, in particular a singleton ordinary label. A zero ordinary weight at r does not contribute to *any* equation below, even if its h differs from that of the ordinary occupant. No grouped reverse weight or inverse of an eighth gap is used.

For the seven ordinary labels let Ω=N(X)(X²+mX+n). The two missing ordinarily occupied labels are both new and distinct, since the only ordinary double is already paid. Ordinary degree seven gives I(Ω)=M₂+mM₁+nM₀=0. As the masked determinant is nonzero, at least one of M₀,M₁ is a unit at each residue. If M₀ is a unit parameterize by m and solve n; otherwise use n and the *full original equation* m=−(M₂+nM₀)/M₁. Both orders are exhaustive and no residue-zero term is deleted from an original equation.

Let W=I_Y[(Ω(X)−Ω(Y))/(X−Y)]. At a root e, W(e)=Ω′(e)Σₑbᵢ. Define V=ΩΣ bᵢhᵢ/(X−cᵢ). The five paid zero b h moments through degree four give deg V≤1. At every ordinary singleton e, V(e)=h(e)W(e). Among the three early pegs gA,gB,gs exactly two are singleton; their earlier physical amplitudes are the actual hA,hB,H(s), as appropriate. Those two readings fit the affine V, without assuming either is nonzero or that its site is a reverse singleton. Both W and V are affine in the remaining parameter. The two terminal pegs c,x are singleton among ordinary rows, so their true comparison gives

    2V(c)W(x)−kV(x)W(c)=0.

This is quadratic and keeps its full degree in every (s,g) field. No sign or equality of the seven original aggregated masses is imposed.

The paid b h² and b C h² moments now give Σ bᵢ(cᵢ−d₀)hᵢ²=0. This kills both unknown ordinary masses and both possibly different amplitudes at the double *before* any division. Put P=Ω/(X−d₀), monic of degree six. The remaining six e are singleton ordinary, so W(e)=bₑΩ′(e)≠0 there and the sum becomes

    Σ_{P(e)=0} V(e)²/[P′(e)W(e)]=0.

By Lagrange interpolation this is the top coefficient [X⁵]((V²/W) mod P). On every quadratic parameter section Ω is squarefree and W is a unit modulo P, both explicitly checked on the complete set, and this top coefficient is **nonzero**. There is no inverse at d₀; its real or complex aggregate b may indeed be zero.

The complete (fourth, diagonal, quadratic shape) conjugate counts, per coefficient place, are (1,4,8) at each of the three star copies, (3,12,24) at each arithmetic head copy, and (2,8,16) at the arithmetic fourth copy. These count residue field choices, not real or characteristic-zero tableaux.

## Original-field transfer and independent proof checks

At (p,v,u)=(1031,279,316) and (1783,79,191) the quadratic and irreducible cubic coefficient fields have a genuine simple place of their degree-six compositum. The original degrees in s and g are preserved as described, so the physical s,g are algebraic and integral at every prolongation. Polynomials defining the masked moments are integral there, and their units pay the parameter choice. The true parameter is integral by the full quadratic leading coefficient; leading and denominator guards make W inversion and the exact singleton sum integral. Any true zero sum in the original field would therefore reduce to zero, contrary to the computed unit on **every** such section. No ordinary bᵢ or individual amplitude at the repeated site had to be integral. Some unused places can have singular Ω; none is used to rule out a physical case.

Run `python -Bu certify.py` and `python -Bu direct.py` with python-flint 0.9.0. The primary program constructs both slope identities over the original head field, tests all reductions and compares twelve source-bound polynomial Bézout receipts. The independent control at both signs at 5023 and 65521 reconstructs all six fourth parents and both full g-slope arrays from literal trial fifth taps, including spare interpolation checks. It fits the seven-site scalar relation using a different parameter when possible, splits the actual missing-clock quadratic, integrates each *original singleton* cardinal by the exact seven-point closed rule, checks all eight ordinary moments, and sums the six explicit weighted squares. There is no inverse of a grouped double mass in either calculation. The [module-first Init-only certificate](../../lean/RKCert/ReviewedNative/SDIRK8NoEarlyOrdinaryFifthRepeatAtSilentEighth.lean) checks the twelve finite Bézout identities; `python stock.py LEAN EMPTY_DIRECTORY` separately imports them on each of 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1. These receipts do not purport to formalize the RK-to-source extraction in Lean.
