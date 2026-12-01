# A nonsingular three-site observation from the long singleton head

Assume a characteristic-zero lower triangular RK tableau of ordinary order ≥8, common nonzero diagonal γ, ≤10 physical stages and active dependency depth eight. Consider forward doubled heights 1,6,7. The [true double-first transfer](../sdirk-eight-depth-eight-double-first-nonzero-second/README.md#which-original-graph-placements-this-covers) gives a true short double at height 1 (ordinary for 1, signed reverse for 6 or 7). Its complement is a long cover with fixed singletons through label 6. In this setting **the restrictions of H,MH,YH to long sites 3,4,5 span all three coordinates**. For the rank-loss polynomial D9, this has a second consequence: the true long-site-5 clock c makes *both* coefficients of the bilinear constraint a|c vanish, not just its value at the single true clock a. This theorem does not itself decide D9 or exclude a stage count.

Write M,Y,z_l for the long strict operator, clock and starting column; N=Mᵀ, C=I−Y and z_s are the short data in the same physical coordinates. In the signed orientation the initial column consists of the actual individual weights; there is no division by one. H is the [two-slot long accelerator](../sdirk-eight-depth-eight-two-ended-accelerated-quadratics/README.md), vanishing before label 3. In long variable y it has continuous profile
```
φ(y)=(v−1)²(v−2)y²−2γv(2v−1)(v−2)y+2γ²v²(v−1)
```
with the actual long first normalized shift v. Its value H₃ is [nonzero](../sdirk-eight-depth-eight-double-first-live-long-norm/README.md); (MH)₄=M₄₃H₃ is also nonzero since a genuine eight-edge path must traverse both successive singletons. The first edge gives v≠0 and the [independent vertical exclusion](../sdirk-eight-depth-eight-long-vertical-ends-impossible/README.md) gives v≠1,2. Both the quadratic and constant coefficients of φ are therefore nonzero.

## Five paid scalar tests detect a putative loss

Suppose the three long columns were dependent on the designated sites. H and MH are independent there by their leading entries at 3 and 4. Consequently with a the true long clock at 3, there is a τ such that U=(Y−aI)H−τMH vanishes at all long labels through 5. To see this without using an unearned slope, the coefficient of H in the dependence is fixed at label 3 by H₃≠0; the remaining slope at label 4 divides only by (MH)₄≠0. The assumed dependence supplies the equality at label 5.

Use short-side normalized scalar variable η=y_s/γ and n=N/γ (profile J−I in η, with J integration from zero). The short singleton 2 has clock γ(1+x). Define the actual columns
```
p=n³z_s,      q=(C/γ−(1+x)I)n²z_s.
```
Both start at short height ≥3, because n²z_s already vanishes at heights 0,1 and height 2 is a singleton. So do np,nq,(C/γ)p,(C/γ)q. They have grades at most four, and are supported on long labels ≤5. Each paired with U therefore gives zero at total grade ≤7. In the factorial basis 1,η,η²/2!,…,η⁴/4!, the following five of the six scalar profiles already have determinant **−8**, for every x:
```
p       −1       3       −3       1       0
q       −x−1     2x+3    −x−5     3       0
np       1      −4        6      −4       1
nq       x+1    −3x−4     3x+8   −x−8     3
ηq       0      −x−1      4x+6   −3x−15  12
```
This is not a rank conclusion about arbitrary signed pointwise products: all five vectors are literal words and linear combinations with the stated supports. Their scalar profiles span the whole polynomial space of degree ≤4. The affine change η=(1−y)/γ is invertible; rational Hilbert nondegeneracy on degrees ≤3 now forces the degree-≤3 scalar profile of U to be identically zero. No real-order assumption is needed.

That profile equality would be (y−a)φ=τ(J−γI)φ in the long coordinate. Compare cubic terms: τ=3. Compare constants using φ(0)≠0: a=3γ. It follows that yφ=3Jφ. Comparing terms linear in y forces φ(0)=3φ(0), contradicting characteristic zero. This proves the three-site rank statement without any assumption that a weight, a Legendre coefficient, or an unknown short row is integral or nonzero.

## Which side can lose rank on D9

Let R=N³z_s, in short heights ≥3, i.e. long labels ≤5. Put X=[MH,YH,H] on the three designated long coordinates, and let Z have rows (NR)ᵀ,(YR)ᵀ,Rᵀ restricted there. All corresponding long columns and short rows overlap only on these three sites. The normalized three-by-three scalar reading matrix is K=8!·ZX, with K₀₀=L=8! Rᵀ M²H≠0. Its full original determinant is
```
det K = −21504 γ⁴ v³(v−1)²(v−2) D9(γ,v).
```
Here D9 is the original degree-(9,3) factor of the [long binary projection](../sdirk-eight-depth-eight-long-ordinary-finite-diagonals/README.md). The two-by-two determinant of the coefficient array of the covariance a|c equals L det K, the Schur-complement identity without dividing by L. Both polynomial identities are verified over the integers.

If D9=0 then X is still invertible by the first part, so Z is singular. Its rows R,NR are independent: the [true short two-hop feed](../sdirk-eight-saturated-signed-reverse-heights/README.md) gives a nonzero N²z_s at the singleton 2, hence R and NR have nonzero leading entries at short 3 and 4 along consecutive live taps. The third row YR is therefore a linear combination of them on all three sites. At short height 3 (long 5), NR=0 and R≠0, so the coefficient of R is the **actual long clock c at 5**. Thus (Y−cI)R=ρNR on the overlap for some ρ, including ρ=0. In the covariance a|c the corresponding two testing rows are proportional on the entire support that either MH or (Y−aI)H can see. Substitution of the true c therefore gives an identically zero polynomial in the free scalar a. Writing its coefficients as a₀+a₁ a+a₂ c+a₃ ac gives a₀+a₂c=0 and a₁+a₃c=0 separately. Neither a fitting slope nor the ratio of two unrelated individual weights was divided out.

With python-flint 0.9.0, run `python3 -Bu certify.py`, `python3 -Bu direct.py`, and `python3 -Bu kernel.py`. The literal reconstruction uses rooted factorial words on ten complete integer-v sections (the three-by-three determinant has v-degree ≤9), and ordinary-monomial integration for the separate short profile matrix. The [stock Init source](../../lean/RKCert/ReviewedNative/SDIRK8DepthEightLongThreeSite.lean) checks the full determinant coefficients by multilinearity in the only three nonconstant rows, using all eight mixed five-by-five integer determinants. Run `python3 -Bu stock.py LEAN EMPTY_DIRECTORY` for it and a separate public import. The field geometry and physical word transport are source-level statements.
