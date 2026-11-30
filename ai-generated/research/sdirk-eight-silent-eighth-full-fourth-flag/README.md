# At an actual silent eighth the nonfirst pure-four flag has its full graph, even with repeated ordinary clocks

Let a strict ten-stage SDIRK tableau over a characteristic-zero field have order at least eight, with its sole nonzero quadratic defect at the ordinarily and reversely silent first stage, eight physical nonzero output weights, and the further ordinary silence at physical eighth. No pairwise-distinct clock assumption is made. On the nonfirst physical rows the three actual columns **h, Ch, L₄(c) are linearly independent**, and hence span the nonfirst restriction of F₄. Here h is the cubic defect (any fixed nonzero normalization), C the diagonal clock matrix, and L₄ the monic shifted quartic Legendre polynomial.

Consequently **no nonfirst clock can occur three times**, and if two nonfirst stages have the same clock their actual cubic amplitudes differ. Together with the [ordinary clock count](../sdirk-eight-silent-eighth-at-least-six-ordinary-clocks/README.md) and [distinct ordinary placement](../sdirk-eight-repeated-silent-eighth-eight-distinct-ordinary/README.md), the remaining ordered-field one-dirty-first / silent-eighth candidates are (i) seven ordinary clocks with one double and a separate eighth; (ii) seven ordinary clocks with one wholly ordinary double and a *different* double consisting of the silent eighth and an ordinary stage; or (iii) six ordinary clocks with precisely two double ordinary labels, four singleton ordinary labels, and a separate silent eighth. These constraints do not exclude those three alternatives or change the unrestricted real interval **10–11**.

## A dependent profile would have a genuinely affine pole away from every Legendre root

Write g=γ; the normalized front labels are A=2+2v, B=2−2v or 3+4v, 2v²=1, with m=0 or (1+6v)/2. The actual first two nonfirst h-values hA=(A−1)/2,hB=(B−1−m)/2 are nonzero. Hence h,Ch are independent. The first axis, h,Ch and L₄ belong to F₄ by [saturation](../sdirk-eight-saturation/README.md): the four scalar tests of L₄ vanish by ordinary degree seven, and its w,wC tests vanish by the six scalar reverse moments. If the asserted independence failed, L₄(cᵢ)=Q(cᵢ)hᵢ on *all nonfirst rows* for some polynomial Q of degree ≤1. This pointwise equation is the assumption of the contradiction, not an interpolated assertion at a repeated root.

Put a=gA,b=gB, Δ=b−a. The scaled Qhat=ΔQ is therefore the affine interpolant

    Qhat(X)=(b−X)L₄(a)/hA+(X−a)L₄(b)/hB=q₀+q₁X.

The physical r=c₈=x−2gu, c=c₉=x−gu, x=1−g and 2h(c)=kh(x), where φ(u)=u³−4u²−u+2=0, k=1+2u−u²≠0, follow from the [weight-correct physical suffix](../sdirk-eight-silent-eighth-entire-arithmetic-closed/TERMINAL-WEIGHT-ERRATUM.md#what-the-actual-reads-give); the proof [does not need earlier distinctness](../sdirk-eight-silent-eighth-at-least-six-ordinary-clocks/README.md#three-genuinely-different-ordinary-sites-require-cubic-amplitude). If Q were constant, the head and terminal equations imply L₄(a)hB−L₄(b)hA=0 and 2L₄(c)−kL₄(x)=0 when Q is nonzero; when Q=0 both equations also vanish. These two original quartics are coprime at full grade. In general

    Γ=2L₄(c)Qhat(x)−kL₄(x)Qhat(c)=0.

If Q shares *any* root with L₄, the homogeneous expression J=q₁⁴L₄(−q₀/q₁), expanded before specialization, must vanish. The exact original (g)-grades of Γ,J are 9,20; at each proof place both retain that grade and have gcd one. Thus Q is genuinely affine and coprime to L₄. Its root cannot be any physical nonfirst clock, because there Qh=L₄. In particular **h is single-valued on equal clocks** in this hypothetical dependent case. Also the [earlier original Γ–L₄(r) check](../sdirk-eight-repeated-silent-eighth-eight-distinct-ordinary/README.md#every-zero-adjacent-quintic) is purely univariate after the present Q fit: it shows L₄(r)≠0. The true affine multiplier bᵢhᵢ=μ(cᵢ−r)wᵢ forces the ordinary h to be zero at every ordinary occupant of r. Thus r must be a separate nonordinary site. We do not identify h₈ with an arbitrary original ordinary reading.

## Multiplicity-safe signed identities before choosing any ordinal denominator

Let D be the degree-eight product over **individually ordinary** clocks, counting repetitions. Define

    T = (D/μ) Σᵢ bᵢhᵢ/(X−cᵢ)  = D(X−r) Σᵢ wᵢ/(X−cᵢ),
    S = (D/μ) Σᵢ bᵢhᵢ²/(X−cᵢ) = D(X−r) Σᵢ wᵢhᵢ/(X−cᵢ).

The two expressions in each line agree by the multiplier and the zero scalar sums of w and wh. They are polynomials: only one pole per distinct label can remain before multiplication, even at a repeated clock. The six zero scalar w moments and the three zero wh moments give deg T≤2, deg S≤5. At a simple ordinary site S=T h by these formulas; at a multiple ordinary site both vanish. At the separate silent r one has T(r)=D(r)w₈≠0 and S(r)=T(r)h₈. The nonzero w aggregate there and the six vanishing moments force at least seven distinct nonfirst labels. Thus QS−T L₄, of degree ≤6, vanishes identically. Since Q is affine and coprime to L₄,

    T=UQ,    S=U L₄,    U≠0, deg U≤1.

The ordinary multiplicity factor ∏ₑ(X−e)^(mₑ−1) divides both original polynomials, by their **Cauchy** definitions. It therefore divides U. If U is constant, every ordinary site is distinct and r is separate, so the [nine-site lower-reverse quartic exclusion](../sdirk-eight-low-reverse-degree-quartic-weight-independent-eighth/README.md#an-incompatible-actual-fifth-root) is now applicable exactly with its stated hypotheses. If U is affine, scale it to X−ρ (adjusting μ harmlessly). The only possible ordinary repeat is a double at ρ. We next exclude that repeat *without* appealing to a theorem that assumes it absent.

Write W_F=I_Y[(F(X)−F(Y))/(X−Y)], I(Yʲ)=1/(j+1). The algebraic identity

    S W_D−D W_S=μ T²

is still exact when D has a repeated factor. Indeed quadrature through degree seven gives W_D=DΣbᵢ/(X−cᵢ) and W_S=SΣbᵢ/(X−cᵢ)−ΣbᵢS(cᵢ)/(X−cᵢ). Hence the displayed left side equals DΣbᵢhᵢT(cᵢ)/(X−cᵢ). Replacing T(cᵢ) by T(X) changes nothing since their divided difference has degree at most one in cᵢ and the first two b h moments vanish. The first Cauchy definition gives the result. There is no division by D′ at the possible double.

For S=(X−ρ)L₄ and T=(X−ρ)Q, W_S=(X−ρ)W_L₄ by I(L₄)=0. Divide once by the *original common polynomial* X−ρ. The adjacent Legendre identity L₄W_L₅−L₅W_L₄=1/44100 yields

    D=λ(X−ρ)Q²L₅+L₄ R₄,    λ≠0, deg R₄≤4.

No value of the individual omitted weights, and no cancellation between the duplicate rows, entered this cofactor.

## The real physical fifth, not an assumed distinctness condition

The actual fourth clock s=c₄/g is different from A,B: if equal, its literal strict taps onto A,B are the padded earlier taps by the three scalar stage moments with its same actual h (now Qh=L₄ with no pole). The duplicate is forbidden by full forward saturation. Similarly the actual fifth y=c₅/g may not be A,B,s: at the same clock h₅ is the earlier amplitude, the first strict column is fixed by h, and the three remaining strict power moments determine the taps onto the three different A,B,s. They would be the padded earlier strict taps, so the two stages' forward profiles could never be separated. This uses no assumption about the later sixth/seventh or whether either terminal clock coincides with a head.

The [zero-adjacent finite clock source](../sdirk-eight-quadratic-quintic-zero-adjacent-weight-independent-eighth/README.md#a-true-fifth-stage-determinant-supplies-the-missing-finite-parameter) now applies **only through its clock tower**. Its degree-nine Γ is the present Γ. Its actual fourth is the quadratic from ΔL₄(gs)−Qhat(gs)H(s) after dividing the two true head differences, H given by the actual two strict predecessor taps. At every original fourth component the five a,b,gs,c,x and their L₄ values are tested units/distinct after reduction; this excludes an original head/terminal collision, rather than assuming it. On 2–5 the four columns h,Xh,A′h,τ₄ have nonfirst rank at most three because F₄ has dimension four and contains e₁. Multiply the actual fifth row by Qhat(gy); its h₅Qhat(gy)=ΔL₄(gy) replaces the amplitude without division. The three actual predecessor differences just established pay the exact pads, giving the source's quadratic fifth and its full-degree guards. This is a **rank-only** test and does not assume the full flag sought here.

The five-peg cofactor interpolation then gives the cubic pencil B₀+ρB₁ on the three remaining individually ordinary rows, with multiplicities still allowed. At each retained fifth, B₁(y) is a unit and all six known ordinary pegs distinct. The required ρ is integral, and division by the monic fifth yields the actual quadratic for sixth/seventh. At both (1031,279,316) and (1129,203,238) both head phases keep all 9·2·2=36 fifth sections per label. The remaining quadratic has nonzero leading coefficient and discriminant, and its values at **each of the six known ordinary pegs** are units. These conditions exhaust all possible ordinary collisions, without splitting the quadratic or computing any bᵢ by a divided cardinal. The relevant full and monic grades force g,s,y,ρ and the two missing clocks integral at a prolongation of each selected coefficient place; the six named gaps, discriminant and evaluations cannot be zero in the original field. Now the eight ordinary clocks really are distinct and we already proved r is separate. Only **at this point** invoke the [published distinct-nine genuine zero-adjacent tableau exclusion](../sdirk-eight-quadratic-quintic-zero-adjacent-weight-independent-eighth/README.md#one-square-coefficient-system-and-one-extra-order-eight-moment), with all of its noncollision hypotheses. This rules out the last dependent shape in characteristic zero.

## Multiplicity consequence of the recovered flag

All E₄ vectors on the nonfirst coordinates now read P(cᵢ)+ℓ(cᵢ)hᵢ with deg P≤4, deg ℓ≤1: the other four grade-four directions are the scalar columns of degrees 0–3; the first axis is separate. The saturated annihilator Ann(E₄)=Z₃ is the span of the true rows w,wC. At any same-clock cluster, its E₄ values have dimension at most two (constants and h), or one if h is constant on that cluster. Thus three occupants, or two with equal h, give a *nonzero* annihilating row supported entirely at that one clock. It would have to be w times an affine polynomial vanishing at the other two of the three distinct clocks r,c,x where w₈,w₉,w₁₀ are nonzero. An affine polynomial with two distinct zeros is zero, a contradiction. In particular at an ordinary/silent duplicate r the ordinary h is zero but the silent h₈ must be nonzero.

## Computation and scope

`python -Bu certify.py` (python-flint 0.9.0) computes the full original pole/constant parents, their fixed-degree coprimality at both simple places of Q(v,u), and the squarefree univariate discriminant/evaluation products on every degree-nine clock field. Its only clock-tower callback tests distinctness, not a matrix or an assumed ordinary Jacobian. The imported clock routine's generic log mentions the older augmented matrix because that routine also served its parent; the current callback computes only the explicit quadratic and gaps. `python -Bu direct.py` stably refits the actual fifth and both missing clocks by the independent five-peg Newton reconstruction at 1783 and 65521, both signs on both heads. It checks the pole directly in the nine full fields and every ordinary gap on 72 ordered profiles; no tableau fitting is called by its callback. The [module-first stock certificate](../../lean/RKCert/ReviewedNative/SDIRK8FullFourthFlagAtSilentEighth.lean) covers twelve source-bound finite Bézout identities, with four separate downstream versions via `python stock.py LEAN EMPTY_DIRECTORY`. The Cauchy and flag-to-source arguments above are source mathematics.
