# An actual order-thirteen tilted tableau with two independently movable poles

The previous tilted constructions imposed coprimality of the affine denominator Q and the tilt factor c−η, together with a cardinal weight numerator proportional to Q². Here the pole of Q **equals** η. On the fourteen rough sites the genuine size-five defect f=(c−η)g is consequently a scalar quartic, though it still vanishes on the five measured sites. The weight numerator can now be Q(c)(c−ζ), with ζ independent of η. On the known size-eight space the additional rational annihilator has pole ζ, not η; the old putative annihilator with pole η does not even annihilate the true size-seven vector g.

We construct a real twenty-stage lower-triangular tableau of exactly order thirteen, with all seven complete adjoints and the two higher size-seven restrictions. Both parameters vary independently in an open neighborhood. This is not an order-fourteen tableau and does not change any unrestricted stage bound.

## An aligned scalar inlet exists over the reals

Use the six physical Lobatto inlet rows from the [tilted construction](../dirk14-tilted-fourteen-marks-seven-complete-order-thirteen/README.md). Put u=(5−√5)/10. At its three rough clocks (1−u)s, us, s the f values are, respectively, s⁴(1+√5)/1800, s⁴(1−√5)/1800, −s⁴/180. We seek a monic quartic P and nonzero λ for which all three values are λP(cᵢ). The scalar rule has nine nodes: the five measured labels 0,s,n,m,1 and four virtual roots of P. Their monic hull must be orthogonal to every polynomial of degree at most four for uniform integration on [0,1]; its interpolatory quadrature then has degree at least thirteen.

Write Jⱼ for the monic Jacobi polynomial of type (1,1) in t=2c−1. The monic degree-seven internal hull, in t, is J₇+aJ₆+bJ₅. This is equivalent to the orthogonality, by the Jacobi weight 1−t². Impose that 2s−1, 2n−1, 2m−1 are roots. Divide out these three linear factors and convert the remaining quartic to monic physical c coordinates. The two further equations are P((1−u)s)/P(s)=−(1+√5)/10 and P(us)/P(s)=−(1−√5)/10. At the true solution

    (s,n,m)≈(.653611928881,.342795717571,.0584824036854),   λ≈−.295510524451.

The five-variable contraction has radius 10⁻²⁴⁰, center displacement <2.87·10⁻⁴²¹, and preconditioned derivative norm <1.61·10⁻²³⁶. The four virtual roots are real and simple. In particular this is an aligned actual inlet, not the formal substitution of a forbidden value into an argument dividing by Q(η).

## The two poles and their scalar redistribution

Set Q(c)=(c−η)/λ and R(c)=c−ζ. On the roughs let g=P/Q and f=(c−η)g=λP. Measured marks are zero; the hidden stage still has its prescribed inlet correction and zero output weight. With G the monic fourteen-site rough hull, take

    bᵢ = κ Q(cᵢ)² R(cᵢ) / [P(cᵢ)G′(cᵢ)],      bᵢ gᵢ G′(cᵢ) = κ Q(cᵢ) R(cᵢ).

The same partial-fraction proof as for the old Q³ numerator works because Q²R has degree three. Its prescribed residues at the four virtual roots are the negatives of their original scalar weights. Indeed fix five early rough clocks and five terminal-side rough clocks with hulls B₅,H₅, form the cubic C₃ interpolating

    C₃(z)=−Q(z)²R(z)/[ω_z P′(z)B₅(z)H₅(z)],       P(z)=0,

and use the four true compensating roots of P+κC₃. Here ω_z is the nine-node scalar quadrature weight. The partial fractions of κQ²R/(PG) now decay as x⁻¹⁵ at infinity, so the new fourteen rough weights replace the virtual weights exactly through degree thirteen. The measured weights do not change.

Importantly, this no longer forces a vanishing unqualified cubic mark. The rough numerators for one mark, two marks, one mark times f², and two marks times f are, apart from nonzero constants,

    QR,     PR,     QRP²,     RP²,

of degrees 2, 5, 10, 9 respectively. Dividing by G′ and summing kills the corresponding clock powers through degrees 10, 7, 2, 3. Likewise f³ has cardinal numerator Q²RP² times a nonzero constant, of degree 11, sufficient through degree one. These are the actual marked moment identities needed below. By contrast the computed sum of bᵢgᵢ³ is about −4.866811665·10⁻¹² and is **nonzero**.

Let ℓ=bᵀdiag(g). On the known space S=P₇(c)+gP₄(c)+ℝh the row ℓ/R vanishes: the rough numerators are Q against P₇ and P against P₄. Together with ℓP₃, it spans the five-dimensional rough annihilator of the rough restriction P₈/Q when R is genuinely affine and its root is not a rough site. The distinct pole is not cosmetic: (ℓ/Q)g≈−5.705188032·10⁻¹², whereas (ℓ/R)g=0. This claim is about S, not the whole size-eight span of the example, which has a rank-seventeen minor.

## Physical realization and ordinary order

Choose η=−2/5, ζ=47/100, κ=10⁻¹². The seventh initial parameter is a=.411 and the existing tilted eighth-row determinant has a sign-bracketed root b≈−.21556125674. The actual early target equations remain finite: they use g at the seventh rough and K₃(a), not Q(η). At the terminal side use the known beta moments μⱼ=jμⱼ₋₁/(θ+j), normalized reverse x=(1−c)/d, before the measured m with four following roughs. Require μ[xP(1−dx)]=0 and the standard quartic clean-column equation in θ and ρ=d/(1−m)−1. The two-variable interval contraction gives θ≈.927756271819 and ρ≈−.0425477600121 with radius 10⁻¹⁹⁰, center displacement <5.10·10⁻²³⁷ and derivative norm <1.59·10⁻¹⁸⁷. The four-site cubic graph interpolation and the clean-column moment criterion therefore give seven compatible lower adjoint identities on the literal suffix, as in the [four-rough proof](../dirk14-fourteen-mark-compact-rank-fifteen-real-order-thirteen/README.md). One earlier rough at c=.71 gives a nonsingular final seven-site system. The four compensating roots near .29131941, .51582405, .81002668, .94151124 are each certified by a sign change.

First impose the usual nine low forward inputs with their literal primitive, marked and hidden targets. The seven complete reverse rows correct from the last seven stages. On the twelve-dimensional size-seven model P₆+gP₃+ℝh, impose d₅=0 and ℓ(I−C)²A=0 by the further last-nine/first-twelve linear correction. The required determinants at this example are bounded away from zero, and the construction is lower triangular. The moment pairings ensure both corrections preserve the forward inputs, just as in the [primitive-transfer construction](../dirk14-five-consecutive-rough-real-order-thirteen/README.md).

Only one adjustment to that order-thirteen argument is necessary: the triple-mark calculation must use the **actual** filtered factors. For an extended child of size four the nonscalar term on weighted stages is a multiple of f; at size five it is f times an affine polynomial. The pure g times cubic promotion first appears for a child of size six (the first null input N has zero promotion coefficient by construction). At total scalar grade at most twelve, three marked factors therefore use three size-four children and yield only f³. In the induction with an extra ℓ the remaining grade is at most nine, so two marked corrections must come from sizes (4,4) or (4,5). These yield g f² times an affine polynomial at most. The one- and two-mark budgets elsewhere are covered by bgP₁₀ and bg²P₇. Hence the published order-thirteen induction applies with genuine tree factors, not with the false stronger assumption bg³=0. The first three lower adjoints and the two size-seven restrictions are unaffected by the changed numerator.

The computed 20,299 ordinary rooted-tree elementary weights through order thirteen have maximum outward residual below 3.75·10⁻¹³⁸. The order-fourteen residual bᵀC⁵Ac⁷−1/112 lies in (1.48130,1.48131)·10⁻⁸. There are fifteen positive weights, four negative and one zero. Every geometric denominator, the three needed rank pivots, the terminal/inlet/compensating root sign brackets, and the strict failed moment remain separated under small **independent** variations of η and ζ. Thus the construction exists on an open neighborhood in these two parameters (the initial abscissae and θ,ρ do not depend on them); this is not merely two unrelated parameter samples. Holding the same terminal chronology is not claimed to give an order-fourteen lift.

Run python -B replay.py with python-flint and the pinned neighboring source. This is a mathematical proof with exact formulas and outward real certificates, not Lean-native verification.
