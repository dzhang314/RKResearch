# Ordinary second slack: a fourth singleton-on clock excludes the regular branch

There is no characteristic-zero strict SDIRK order-nine tableau of width at most thirteen with exact active depth seven, ordinary pure rank two, the second slack start (reverse singleton five), nonzero first-pair parameter β, and forward singleton level k≥4. In particular no such real tableau exists. This removes k=4,5,6; k=3 and β=0 are not addressed. A level always means forward graph height, not physical row number. No condition that all individual output weights are nonzero is imposed. This does not resolve 13 versus 14.

## Physical reduction

We use the [regular second-slack candidate theorem](../sdirk-nine-seven-edge-ordinary-second-slack-regular-candidates/README.md) with its pinned earlier graph, pure-space and slack results. All sources and hashes are relative to this folder. In the normalized convention N=A/γ−I, h=N1, H=diag(h), d=(A/γ)(1+h)−(1+h)²/2. Write q=(1/γ−2)/7, T=7q+2, m=uv, β=1+m for the nonzero, distinct height-one shifts with u+v=2. The on-path shifts at heights two through four are t=2q, c=3q, a₄=4q. There is one off-path vertex at each of heights two and three since 2≤j<k; put z for the other second-height shift and x for the other third-height shift. The previous proof gives a degree-eight irreducible D(q), a cubic for z over Q(q), the exact original m, and an absolutely degree-24 irreducible norm. Work over K=Q(q,z); both scripts use all embeddings, not selected real roots. The square gives defects d₀=1/2, d₁=(1+m)/2 on both first shifts, and common δ=p(t)+2t(t²−2t+m)/[(5+m)t−4(1+m)] on both second shifts, where p(t)=(1+2t−t²)/2. At the on-path third shift c, d₃ is the quotient of the defect-weighted and ordinary bᵀN⁴ readings: the seven displayed scalar/defect/lower-site equations from the predecessor are solved again and the denominator is a field unit. The other third shift x has as-yet-unrestricted defect y.

Put R=bᵀN³. A stage contributes to R only if it can reach a nonzero output in at least three strict edges. Thus its forward height is at most four, and at height four it is on a longest path. When k=4 height four is a singleton; when k>4 only its on-path vertex is visible. Hence R(H−a₄I) sees at most the seven previous sites 0,u,v,t,z,c,x. Its required moments on the nine features

    Φ(X,Y)=(1,X,X²,X³,X⁴,Y,XY,X²Y,Y²)

are sᵢ=μ₃,ᵢ₊₁−a₄μ₃,ᵢ on Xᶦ, and zero on positive powers of Y. Here μₙ,ⱼ is the true bᵀNⁿhʲ model: the average integral on [0,T] of (J−I)ⁿ(s−1)ʲ, J the Volterra integral from zero. Normalization first proves this for real γ and equivalently by rational polynomial identity for every characteristic-zero γ≠0. All have grade at most 3+1+4=8, including the product d² of two homogeneous defects; these are ordinary order-nine moments.

In M=(six known feature columns | s), the two first-height columns use the constant and linear coefficients of powers reduced modulo X²−2X+m. Their span is the same as the two physical columns: their 2×2 Vandermonde is invertible since u≠v. Both programs check the first seven rows of M invertible. Thus the seventh site's modified reading cannot vanish and Φ(x,y)=M c with c₆≠0 (zero-based coordinates). Inverting the top block gives c. Its last two rows impose

    A(x)y+B(x)=0,     y²+L(x)y+C(x)=0.

Here A is monic quadratic and gcd(A,B)=1, so at every actual root A(x)≠0. The exact eliminant P=B²−ABL+A²C has degree eight. Its exact degree-six squarefree divisor E=X(X²−2X+m)(X−t)(X−z)(X−c) is the known clock set. At any such clock the known defect already satisfies the linear equation, and hence is the only possible one: Φ would lie in the first six-column span, contrary to c₆≠0. This rules out actual x at E=0 without cancelling a physical collision by assumption. The residual monic quadratic Q=P/E up to a nonzero field scalar is coprime to E and A.

## Complete original square gate

Work in the *whole* algebra K[X]/Q, retaining every root, orientation and multiplicity. With x the coordinate and y=−B/A, direct substitution checks all nine incidences. The modified readings in the above first-pair basis and the other sites are (−c₀,…,−c₅,1)/c₆. We explicitly invert c₆, A(x), x−a₄ and every original early-to-fourth gap. For the first pair the two modified sums are S₁−a₄S₀ and (2−a₄)S₁−mS₀; their determinant a₄²−2a₄+m is a field unit. This reconstructs the *unmodified* readings w on the seven early sites, with just their sum S₀ needed for the equal-defect first pair. No individual output weight was divided out. The remaining height-four weight is w₄=μ₃,₀−Σw. Let D₁=Σwd and D₂=Σwd² over the seven early sites. R d=R d²=0 for the actual, unknown on-four defect, implying the undivided necessary condition

    D₁²+w₄D₂=0

even if w₄=0. Both exact scripts construct the multiplicative inverse of its left side in the full quadratic algebra and multiply back to one. This is the characteristic-zero exclusion; the two modular controls are optional and not a transfer premise.

## Reproduction

In this directory (Python 3 with python-flint 0.9 for the first two commands):

    python3 -B certify.py       # Q[q]/D then the original cubic; compare full-exact.txt
    python3 -B primitive.py     # degree-24 absolute norm, reconstruct q by its exact linear gcd; compare primitive-exact.txt
    python3 -B direct.py        # stdlib: apply Volterra repeatedly, two complete split controls; compare direct-literal.txt
    python3 -B kernel.py        # stdlib: regenerate/compare the small finite-receipt Lean source; compare kernel-exact.txt
    python3 -B stock.py /absolute/lean /new/empty/workdir

The two rational scripts give different deterministic coefficient hashes because their bases differ. Each proves the element is a unit by an equality in its own complete original algebra. The stock Init source/independent importer verify two split quadratics and four explicit undivided square residues, not the RK transport or original field inversions. No Lean environment files or generated objects are part of the packet.
