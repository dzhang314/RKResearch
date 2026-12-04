# The tilted inlet has size-eight rank at least fifteen, and a repeated measured endpoint still imposes a sextic

The fourteen weighted rough stages have distinct clocks and satisfy g=P(c)/Q(c) there with deg P=4, deg Q=1, gcd(P,Q)=1. There are five unmarked measured rows and one hidden zero-weight row. We now **allow a repeated measured clock**; assume at least four distinct measured clocks with P nonzero there. Assume the actual tilted low action: size seven contains P₆(c)+gP₃(c)+ℝh, with g-polynomial terms and the hidden singleton h having zero exact scalar model. The first six-row Lobatto inlet has measured sites 0 and s≠0, the zero first row, three distinct intervening rough values and the adjustable hidden coordinate. The scalar output integrates P₁₃, and bg annihilates P₁₀. Write Vⱼ for the span of weight vectors of trees through size j. Assume in the terminal part the seven complete identities of the [five-rough packet](../dirk14-five-consecutive-rough-real-order-thirteen/README.md), including d₂=γℓ with γ≠0. These are model hypotheses, not facts asserted for general twenty-stage tableaux.

## A fifteenth independent direction is necessary at size eight

The known size-eight subspace S=P₇(c)+gP₄(c)+ℝh has dimension fourteen. A dependence would give QD+PF=0 at fourteen distinct roughs, hence as polynomials since its degree is at most eight. Thus D=PL with deg L≤3. On four distinct non-root measured sites L must vanish; the hidden coordinate is independent as well.

If V₈=S, the scalar part of every unary extension A e of a size-seven input with exact polynomial p is exactly Jp, the integral from zero. Indeed its scalar part D has degree at most seven, and the six available scalar markings through degree six show D−Jp is orthogonal to P₆[0,1]: the marked correction gP₄ is killed by the output through degree ten. Both polynomials agree at zero because the first physical row is zero. Test with (D−Jp)/x to get the integral of x times a square, so D=Jp. Now take p=x(x−s). Add g times a quadratic interpolating the three rough values to cancel them, and cancel the hidden coordinate by h. The resulting actual size-seven e vanishes through the first six physical rows. Therefore A e vanishes there too; at the sixth measured stage this says Jp(s)=0, although Jp(s)=−s³/6. Hence dim V₈≥15. This argument does not use the terminal rough clocks, their ordering or the split between coincident measured weights.

## A rank-one test involving just two terminal inputs

Put x=(1−c)/d, X=diag(x), with d≠0, ℓ=bᵀdiag(g), and dⱼ=bᵀXʲA/d−bᵀXʲ⁺¹/(j+1). At order fourteen d₂ forces ℓV₁₁=0. Therefore the four independent rows ℓP₃(X) annihilate V₈, and the common kernel has dimension sixteen. Both d₅ and ℓX²A/d also annihilate V₈. By the previous rank bound their joint evaluations on *any two inputs in that sixteen-dimensional kernel* have rank at most one. This argument does not assume that either input individually belongs to V₈; in particular it does not separate two same-clock measured copies.

Take a late measured coordinate e_v of nonzero weight and reverse clock v≠0, followed by five distinct rough stages and a measured terminal at x=0. The other input e is the five-site cardinal vector with entries 1/(bᵢgᵢH′(xᵢ)), H the five-rough hull, zero elsewhere. Both inputs lie in the kernel just described. Define Mⱼ=∑xᵢʲ/(gᵢH′(xᵢ)). For j=0,…,3 put

    Aⱼ=Mⱼ₊₂−vMⱼ₊₁,                        Bⱼ=Mⱼ₊₃−vMⱼ₊₂,
    Cⱼ=Mⱼ₊₃/(j+3)−vMⱼ₊₂/(j+2),          Dⱼ=−vʲ⁺³/[(j+2)(j+3)].

Then a necessary condition is det[A,B,C,D]=0. To see it, take scalar tests K=x(x−v)L with deg L≤3. Such a test agrees with g times a quadratic at all five rough sites exactly when its two leading cardinal moments vanish: these are A·L and B·L in the monomial coordinates of L. It also vanishes at the two measured outputs. Test Ae and Ae_v on the equality. The primitive scalar targets are C·L and b_v D·L, respectively. The seven lower adjoint errors vanish on both inputs by the cardinal and measured properties, so the target differences are linear combinations of the two remaining residuals d₅ and ℓX²A/d. On this space of L those two output functionals must consequently have rank at most one. This gives the stated determinant, without selecting a pole or a formal structure for the higher errors. Removing v³ from the last column leaves a polynomial of degree at most six in v.

## A fixed real repeated-endpoint scalar geometry fails for every fifth site

Repeat the early measured s at the late measured stage, so there are just four distinct measured labels 0,s,n,1; the two weights at s may split its scalar weight. The uniform eight-node Gauss–Lobatto rule supplies these four nodes and the four virtual P-roots. Take s and n respectively the fourth and second of its six interior nodes in increasing order. Recover Q and the tilt η from the three genuine inlet values as in the fourteen-mark construction. Take θ=28/25, μ₀=1 and μⱼ=jμⱼ₋₁/(θ+j). The equation μ[xP(1−dx)]=0 has a bracketed real root d≈1.034743795, and v=(1−s)/d≈.38207563363. Write P_b(x)=P(1−dx), Q_b(x)=Q(1−dx).

For the terminal beta law assume four rough sites (x₁,x₂,x₃,1) have normalized cardinal moments μ₁,…,μ₅, as in the [five-rough construction](../dirk14-five-terminal-rough-genuine-clean-column/README.md). Let w be the fifth and set K_P(z)=μ[x(P_b(x)−P_b(z))/(x−z)]. The four-to-five extension on the same rational graph gives

    M₁=−K_P(w)/P_b(w),           Mⱼ₊₁=w Mⱼ+μⱼ,

after a common nonzero normalization. This follows by interpolation at the four original sites, or the divided-difference identity for their hull in the linked construction. The ordinary seven identities already require

    det[Mⱼ, μⱼ, μⱼ₊₁, Mⱼ₊₁/(j+1)]_(j=1,…,4) = 0.

Indeed a scalar test xL of degree ≤4 agreeing with a marked affine polynomial on the five roughs has its first three leading cardinal moments zero; applying it to the five-site input forces the fourth displayed moment to vanish whenever the other three do. The moments Mⱼ₊₁−wMⱼ and Mⱼ₊₂−wMⱼ₊₁ are μⱼ and μⱼ₊₁.

Clearing the two moment denominators in this determinant leaves a polynomial F of degree at most three in w. For precision: Uⱼ=P_b(w)Mⱼ consists of the divided difference μ[x(xʲ⁻¹P_b(w)−wʲ⁻¹P_b(x))/(x−w)]. For j≤6 it has degree at most three; in the possible degree-four case use μ[xP_b]=0. Across j=1,…,4 its leading cubic coefficient is proportional to μⱼ, and its quadratic coefficient is a linear combination of μⱼ and μⱼ₊₁, as seen by expanding the numerator or its unit-time recurrence. Thus the first column reduces to degree at most one. In the last column the leading μⱼ₊₁/(j+1) is a combination of the same two constant columns by the beta recurrence. The last column reduces to degree at most two. Likewise, after multiplying its first three columns by P_b(w) and removing v³, the additional determinant det[A,B,C,D] is a polynomial G of degree at most nine in w. These are degree bounds for the exact polynomials, not approximate coefficient trimming.

The real physical four-site hull is obtained by interpolating H₃ at the P_b-roots z with H₃(z)∝−zQ_b(z)/[(z−1)K_P(z)]. Its three distinct real roots are .274909102…, .456534845…, .706779253…. The cubic F admits a fifth real rough w≈2.37727333…, separated from the other physical and virtual abscissae and with nonzero seven-site dual determinant. The replay checks its actual cardinal moments through degree six. Thus the earlier scalar and lower adjoint conditions are not vacuous. Nevertheless the padded Sylvester resultant of F,G lies in (7.24370,7.24371)·10⁻¹²⁷. No fifth clock, even complex on this regular chart, passes both necessities at these scalar data. The determinant criterion itself does not require the beta parametrization.

Run `python -B replay.py` with python-flint. No claim is made for every θ, every scalar geometry, more general low models, or unrestricted twenty-stage DIRK; no Lean verification or numerical stage-bound improvement is asserted.
