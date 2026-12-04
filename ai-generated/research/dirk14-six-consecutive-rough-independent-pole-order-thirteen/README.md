# Six consecutive terminal rough stages and nine complete adjoints with independent poles

We use the genuine [singular-tilt inlet](../dirk14-singular-tilt-independent-poles-real-order-thirteen/README.md), now with a different real scalar quadrature. In reverse time the last eight physical stages are the terminal, **six consecutive nonzero roughs**, and the earlier measured m. The two highest adjoint errors vanish separately on that measured column, and in fact all nine are complete identities on the entire real twenty-stage tableau. The independently movable pole ζ is essential to solving the sixth-site equations. The example has exactly order thirteen, not fourteen, and does not change a stage bound.

## Two terminal moments determine a nondegenerate sixth site

Use d≠0, x=(1−c)/d, X=diag(x), and normalize the fourth rough clock to 1. Put P_b(x)=P(1−dx), Q_b(x)=Q(1−dx); g=P_b/Q_b on the roughs, Q(c)=(c−η)/λ, f=(c−η)g. The cardinal weight numerator for ℓ=bᵀdiag(g) is proportional to Q(c)(c−ζ); write r=(1−ζ)/d. The desired errors are d₀=d₁=0, d₂∈ℝℓ, d₃ and ℓA/d in ℓP₁(X), d₄ and ℓXA/d in ℓP₂(X), then

    d₅,  ℓX²A/d   ∈   ℓP₄(X)/(X−rI),       dⱼ=bᵀXʲA/d−bᵀXʲ⁺¹/(j+1).

Here division is coordinatewise away from the pole. On all measured sites g=0, so both high errors have zero individual coefficients there. Prescribing the two rational high errors is part of our construction; we do not assume every real DIRK has such identities.

The five-variable Jacobi system of the predecessor gives a different simple scalar solution, s≈.619681482226, n≈.936941059530, m≈.379620822883, λ≈.15943201426, with four simple real virtual P-roots. Let μ₀=1, μⱼ=jμⱼ₋₁/(θ+j); these are the normalized cardinal moments of the four terminal roughs after imposing μ[xP_b]=0. Write w for the fifth clock and u for the sixth. Their five- and six-site moments obey

    Mⱼ₊₁=wMⱼ+μⱼ,       Nⱼ₊₁=uNⱼ+Mⱼ.

For each extension, the new first moment at z is −B(z)/P_b(z), where B(z) is the old cardinal sum of x(P_b(x)−P_b(z))/(x−z). This follows by deleting z from the hull and by summing xP_b/(gH′)=xQ_b/H′. No guess for the other three terminal locations appears in these scalar equations.

The fifth rough has the familiar one-constraint condition

    D₅=det[Mⱼ, μⱼ, μⱼ₊₁, Mⱼ₊₁/(j+1)]_(1≤j≤4)=0.

At the sixth site the signed input supported on six roughs with entries (xᵢ−r)/(bᵢgᵢH₆′(xᵢ)) kills all five allowed rational rough errors by cardinal interpolation. Scalar tests of degree ≤5 vanishing at the terminal are K=xL, deg L≤4. They agree with g times a quadratic on the six roughs exactly when their first three cardinal coefficients vanish. Thus (Nⱼ₊₂−rNⱼ₊₁)/(j+1) must lie in the span of Nⱼ,Nⱼ₊₁,Nⱼ₊₂, for 1≤j≤5. Replacing shifted columns by differences gives the single determinant before recovering r,

    D₆=det[Nⱼ, Mⱼ, Mⱼ₊₁, Nⱼ₊₁/(j+1), Mⱼ₊₁/(j+1)]_(1≤j≤5)=0.

The first four columns have a nonzero minor on the certified solution. The coefficient of the fourth column expressing the fifth is precisely r−u. This is also sufficient: the first five rough stages determine the two degree-four numerator polynomials by interpolation. Their residuals on the six-site cardinal input are proportional to their still-unmatched sixth-stage coefficients because all previous entries vanish. The lower seven tests are independently solvable on the seven outputs (terminal plus six roughs). The new two null tests among all nine project isomorphically to the two high coefficients. The cardinal compatibility just obtained therefore imposes both high identities, not merely a single necessary scalar evaluation.

At the earlier measured stage let v=(1−m)/d. Requiring the three marked output moments to vanish leaves three rough mass directions 1,x,x² divided by gH₆′, together with the two measured masses at 0,v. Scalar primitive exactness through degree five therefore requires and, at rank four after removing the constant equation, suffices that

    det[vʲ, Nⱼ, Mⱼ, Mⱼ₊₁, vʲ⁺¹/(j+1)]_(1≤j≤5)=0.

Zero terminal moment and the standard three-/four-site beta primitive recurrences complete the earlier physical columns.

## Why an ordinary numerical search missed the root

For fixed θ,w,M₁,u the sixth determinant is quadratic in H=N₁. After clearing denominators its discriminant is divisible over the integers by the primitive fifth-stage determinant. More precisely, with D=∏₁⁵(θ+j) using D-scaled moments, the 4-by-4 determinant factors as a nonzero constant times θ(θ+5) times a 105-monomial factor. This last factor divides the discriminant of the 5-by-5 determinant exactly (4,022 nonzero terms and an 880-term quotient). At θ>0 on the fifth locus, D₆ has a double root rather than changing sign. Solve its derivative with respect to H instead, **checking that its quadratic coefficient is nonzero**; degenerate leading coefficients can give spurious solutions of the differentiated equation.

Together with μ[xP_b]=0, D₅=0 and the clean determinant this gives four regular equations for θ,d,w,u. On the certified box the preconditioned displacement is <1.68·10⁻²²⁵, the derivative norm is <1.94·10⁻¹⁷³, the radius is 10⁻¹⁹⁰, and the quadratic leading coefficient exceeds 1.79·10⁻⁷. The nondegenerate solution is

    θ≈.988651869124,    d≈.604170875697,     w≈1.677065982327,
    u≈1.260873314249,   r≈.287177852603,     ζ≈.826495505312.

The true mark pole η can now be chosen separately. At η=−2/5 the interpolating cubic defined from P_b,Q_b has three separated real roots x≈.3314054544,.8403660482,1.6345577112. The physical arrangement achieving all these moments is therefore real, not an abstract signed sequence.

## Full realization, and what remains missing

Use the original tilted forward inlet with seventh parameter a=.411; the eighth-row determinant has a bracketed root at b≈1.2901006533. The five early roughs have hull B₅ and the six terminal roughs have hull H₆ in physical coordinates. Only three compensating sites remain. Interpolate a cubic with values −Q(z)²(z−ζ)/[ω_zP′(z)B₅(z)H₆(z)] at the four virtual roots, and divide by its nonzero leading coefficient. The three roots of the resulting monic cubic are ≈.07057877,.08600661,.81722465, all real and distinct. The cubic normalization sets the scalar redistribution κ. Physical rows 12 and 13 are measured n,m, followed by the six roughs and terminal. The nine row identities act on an invertible last-nine-stage block. Compatibility on the six rough columns, the terminal, and the earlier clean column makes the full correction lower triangular. The scalar and filtered cardinal conditions ensure it preserves all nine low forward inputs. The rational high errors vanish on the size-seven model: against c⁶ and gc³ their rough cardinal numerators have degree at most eleven. The predecessor's filtered product and primitive-transfer proof therefore proves order thirteen exactly.

An independent enumeration of the 20,299 original elementary weights has maximum outward error <7.06·10⁻¹⁵². The earlier condition bᵀC⁵Ac⁷=1/112 now holds since ℓP₄/(X−rI) also kills the scalar c⁷. The new original counterexample is bᵀC⁶Ac⁶−1/98≈9.083399164·10⁻⁹. The actual size-eight space has a rank-seventeen minor. This is not an order-fourteen certificate.

## No earlier rearrangement repairs these same six cardinal moments

Here we assume the same fixed scalar data, true six rough moments and rational cardinal law, sized model containing P₆+gP₃+ℝh, and the seven complete lower identities including d₂ a nonzero multiple of ℓ. The five independent measured labels are 0,s,n,m,1. To see why an order-fourteen completion must make ℓ/(X−rI) vanish on V₈, first observe that the known V₈ contains S=P₇+gP₄+ℝh. Its measured-only polynomials (P−gQ)L, deg L≤3, impose four independent restrictions on high-row measured coefficients. Their one-dimensional kernel has nonzero terminal component, whereas d₅ and ℓX²A/d have zero terminal component by triangularity and d₀. Hence both high residuals vanish on all measured stages. The five-dimensional rough annihilator of S on fourteen roughs is ℓP₄/(X−rI), by the predecessor's cardinal formula. At least one of the two residuals has a genuine pole: if both lay in ℓP₃, the five-rough input with entries 1/(bgH₅′) would have primitive-exact scalar outputs through degree five and zero marked outputs through degree two. Only two rough output directions remain plus the terminal, so Mⱼ₊₁/(j+1) would be in the span of Mⱼ,Mⱼ₊₁. Its first three rows already have nonzero determinant −.000294861730…. Since ℓP₃ already vanishes on V₈ by d₂, the genuine pole forces the extra row claimed. This argument does not assume the constructed entries of the six columns.

If n has exactly those six roughs as causal successors, the true size-seven input c(c−s)(P−gQ) with hidden adjustment is supported on n,m,1. Marked annihilation leaves its rough output weights proportional to (xᵢ−r)/(gᵢH₆′). Let N=(1−n)/d and K=x(x−v)(x−N). Testing K and xK removes all three measured outputs. The two prescribed primitive targets from n,m are not proportional to that unique rough output pair: the determinant is −1.40981186·10⁻⁷. Thus changing earlier coefficients alone cannot help.

If n has at least seven causal roughs, the last nine sites contain seven roughs, m and the terminal. Let B₇ be the other seven rough sites' physical hull. Take p of degree ≤6 vanishing at 0,s,n with values B₇(z)/Q(z) at the virtual P-roots, and q=(B₇−Qp)/P, deg q≤3. The true input p(c)+gq(c) with the hidden coordinate removed vanishes at the first eleven positions. On its seven roughs the weighted entries are proportional to (x−r)/(gH₇′). There can be a **nonzero measured input at m**: retain its normalized amplitude L rather than assuming it zero. The terminal contributes nothing to primitive targets. Marked annihilation on the outputs leaves the two rough directions (x−r)(α+βx)/(gH₇′). For j=0,…,4 use the scalar test xʲ⁺¹(x−v) to cancel measured outputs. With Zⱼ the seven-site cardinal moment of (x−r)xʲ/g the independent scalar equations become

    Zⱼ₊₃/(j+3)−vZⱼ₊₂/(j+2) ∈ span { Zⱼ₊₂−vZⱼ₊₁, Zⱼ₊₃−vZⱼ₊₂,
                                            −vʲ⁺³/[(j+2)(j+3)] },

in vector notation across the five indices. The last column represents the unrestricted L. On deleting the unknown seventh site t, subtract t times the first column from the second to recover a constant six-site moment column W. Multiply the two varying columns by P_b(t). Each needed scaled moment of xʲ/g is a polynomial of degree ≤3, since it equals [tʲQ_b(t)−P_b(t)I₆(xʲ/g)(t)]/H₆(t) for j≤8, with I₆ the degree-five interpolation on the old roughs. The cubic coefficient of the first varying column is −[x⁴]P_b times W, since it uses only moments j≤7. Thus every 4-by-4 minor has degree ≤5. For rows {0,1,2,3} and {0,1,2,4}, the padded (5,5) Sylvester determinant lies in (6.20582,6.20584)·10⁻¹⁰¹. No seventh regular site works. Together these alternatives exclude every placement of n earlier than this six-rough measured end for the certified scalar data, independently of the earlier rough clocks or the choice of η realizing the given moments. A different scalar geometry or chronology remains open.

Run python -B discriminant.py, python -B replay.py and python -B completion.py with python-flint and the hash-pinned singular-tilt sibling. This is not Lean-native verification.
