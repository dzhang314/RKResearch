# The small quartic-rank curve is impossible; the two true defect interpolants are independent

Consider an ordinary order-at-least-eight lower triangular RK tableau of width at most ten over any characteristic-zero field, with common diagonal g≠0 and a true nine-edge active path. Define Q as the three-row coefficient matrix of the two local Legendre fits, and C(g,σ) as the irreducible (4,3) factor of the [original quartic-rank projection](../sdirk-eight-depth-nine-simultaneous-rank-loss-impossible/README.md#a-complete-projection-covering-every-common-rank-loss). If rank Q≤2, then **C(g,u+v)≠0**. In particular **the original three-stage defect interpolants D_f,D_r are linearly independent quadratics in the same physical clock** on every such chain, regardless of either calibration rank. The large projected (52,28) sheet M remains possible at rank Q=2; there is no blanket rank-three theorem or stage-bound change.

## An exclusion that does not require rank loss of the other calibration

The [original two ratios and three-node fits](../sdirk-eight-depth-nine-unequal-ratios-finite-diagonals/README.md#A-second-original-Segre-equation-before-either-fourth-clock-is-known) use forward normalized defect z=2δ/g². In reversed chronology the original defect equals λ times its local reflected, same-stage weight-normalized one; λ≠0. The two fits give P_f=A+B D_f and P_r=λA+λ²B D_r in the *original physical clock*, so Q has columns P_r,−P_f,D_f,−D_r, up to the known nonzero prefix scalings. All-dirty, live individual weights, and unequal true ratios u,v avoiding 0,1,2 are supplied by the [full-chain inputs](../sdirk-eight-depth-nine-finitely-many-tableaux/README.md). Their β,k,j factors are live by the original first-three reads.

On rank Q≤2 all four actual maximal cofactors vanish, without inverting any. Let E₀,E₁,E₂,E₃ in (g,σ=u+v,π=uv) be the [four primitive symmetric equations](../sdirk-eight-depth-nine-simultaneous-rank-loss-impossible/rank.py). The differences were divided only by the true nonzero u−v and the earlier genuinely nonzero one-variable factors. Separately the **whole clock Segre** S(g,u,v) from the [actual three fourth-clock bilinears](../sdirk-eight-depth-nine-first-ratios-algebraically-dependent/README.md) vanishes at all ranks of that other matrix, not just at lost rank. In (g,σ,π) it has tridegree (42,18,18). The original π-resultant of E₀,E₁ has only g³,4g−1,C and M up to a nonzero scalar. The [separate quarter-diagonal exclusion](../sdirk-eight-depth-nine-quarter-diagonal-impossible/README.md) forbids the second. In this packet we impose C=0 and keep all its intersections, even with M.

Compute the two exact primitive integer W₂,W₃=Res_π(E₀,E₂), Res_π(E₀,E₃) of bidegrees (86,56),(86,51). In Z[g] the primitive Res_σ(C,W₂) and Res_σ(C,W₃) have **actual** degrees 471,453, both with exactly six powers of g at zero. The entire primitive gcd is g⁶D, deg D=267 and D(0)≠0. These original integers are reconstructed before removing the origin, which strictness forbids. No other diagonal factor is divided.

The additional original companion is Z=Res_σ(C,Res_π(E₀,S)). The inner uses π-degrees 5 and 18. The total (σ,π)-degrees are respectively 8 and 18, so its σ-degree is ≤8·18+18·5−5·18=144: the Sylvester terms all have π-weight 5·18. Its g-degree is ≤6·18+42·5=318. Both upper bounds are met at p=2003 and 2011, with the full input π-degrees retained. The outer σ-degrees 3,144 are thus retained too. At **both** places Z has degree 1476 in g; no original g-degree inference about Z is needed. The entire original D retains degree 267, with leading/constant residues (1847,1508) and (31,1549) respectively. At each place gcd(D,Z)=1.

A true finite (g,σ,π) with rank Q≤2 and C=0 annihilates D and Z already in characteristic zero: a finite common root makes each padded Sylvester determinant zero, also on loss of a leading coefficient at the particular point. The original unit-leading D makes g integral at any extension of the chosen place, so its reduction would be a common root. No integrality of an uneliminated fourth-clock pair, tap, u, or v was assumed. This removes the small *entire curve*, not just a factor of a collective plane gcd.

## Physical consequence including σ=2

Use X=c/g. At a local first ratio s the normalized three weights in the defect interpolation are the *defect values* 1,β(s),τ(s), not output weights, at X=1,1+s,1+2s. Write k=4s−β(2−s), e=(s−2)(s−1)²/k and n=2−s−se. The unique quadratic D is 1+n(X−1)+e(X−1)². Its leading coefficient e is nonzero at all true ratios. Direct completion of the square gives
```
D(X)/e = (X−r(s))²−h(s),
r(s)=s(2s−1)/(s−1)²,       h(s)=s³(2s²−6s+3)/[(s−2)(s−1)⁴].
```
Thus proportional D_f(X),D_r(1/g−X) in the same original coordinate require h(u)=h(v) and 1=g(r(u)+r(v)). This comparison does not require either leading matrix minor, a sign of h, two real roots or a square root. Physical P_r−λP_f is in span(D_f,D_r), so the supposed proportionality also forces rank Q≤2, even if P_f is in that same line.

Take the numerator of (h(u)−h(v))/(u−v) and of 1−g(r(u)+r(v)) in (σ,π). All cleared denominators are true units. Their exact original π-resultant is (σ−2)⁵ C with the normalization checked in [head.py](head.py). If σ=2 then π≠1 (otherwise u=v=1); the two exact specialized numerators are
```
−2(π−1)²(3π²−2π−4),       −(π−1)(4gπ−6g−π+1).
```
The resultant of the two remaining π-factors is −4g²+16g−3. Since C(g,2)=−2g(4g²−16g+3), **this exceptional branch also gives C=0** without dividing by a π-dependent slope. Therefore every hypothetical proportional pair would have rank Q≤2 on the already impossible small curve. In particular Q always has rank at least two; when it has rank exactly two the two D columns form a basis. The argument does not infer anything merely from an isolated modular rank loss.

## Reproduce

Run `python3 -Bu certify.py`, `python3 -Bu head.py`, `python3 -Bu direct.py` and `python3 -Bu kernel.py` with Python-FLINT 0.9.0 and SymPy. Allow about one minute for the complete independent direct path. It interpolates three literal Legendre sites and 69 rooted clock-Segre sections, reconstructs the two original integer outer polynomials by a different route, and checks the independent two-step companion at **1531 distinct scalar g-values per prime**, including degree drops at each elimination. The 1531 points exceed the nominal outer degree bound 4·144+3·318=1530. `python3 -Bu stock.py LEAN EMPTY_DIRECTORY` builds the [portable Init two-prime Bézout receipts](../../lean/RKCert/ReviewedNative/SDIRK8DepthNineQuarticSmallRank.lean) and a separate public importer. The structural and original-field steps are source proofs, not a fully native order-eight tableau result.
