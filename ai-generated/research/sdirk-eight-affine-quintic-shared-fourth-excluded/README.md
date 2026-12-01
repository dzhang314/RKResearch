# A common affine-T/quintic-S root cannot be the actual fourth

Work in characteristic zero at the strict ten-stage SDIRK order-eight floor, with one nonzero quadratic defect on the first stage and nine distinct nonfirst physical clocks. There are nine individually active nonfirst ordinary weights, or eight with a unique additional ordinary-silent reverse-live row. Suppose deg T=1, deg S=5 and the actual nine-site numerators share a root β. **The actual fourth clock cannot be β**, on either literal front or rear. The [previous global marked argument](../sdirk-eight-affine-quintic-shared-gauss-excluded/README.md) already excludes a Gaussian β. This packet treats the unmarked-Gauss alternative ℓ₄(β)≠0. If the eighth is the additional ordinary-silent reverse-live row, use the [independent actual silent-eighth result](../sdirk-eight-low-reverse-degree-mixed-quintic-entire-eighth/README.md); otherwise the actual final three ordinary weights are nonzero. The ordinary fourth cannot itself be the reverse-live silent coordinate, because T(β)=0.

Together with the [true eighth-hole exclusion](../sdirk-eight-affine-quintic-shared-eighth-excluded/README.md), any other common root can only occupy 5,6,7 in this chart; this does not eliminate those placements or quintics coprime to T. The unrestricted real stage interval stays 10–11.

## Use the zero fourth reading, not the smooth extrapolation

Write g=γ and s=c₄/g, hence β=gs. With 2v²=1 let A,B be the chronological normalized second/third clocks, a,b their nonzero normalized h values, m the third-to-second tap. For the star, A=2+2v,B=2−2v,m=0; for arithmetic, B=3+4v,m=(1+6v)/2. In both cases a=(A−1)/2,b=(B−1−m)/2. The true marked row is ordinarily active with h₄=w₄=0. The three predecessor moment relation H₄(s)=0 is therefore
```
s³−[3+3(A+B)/2]s²+3(A+B+AB)s−3AB=0 .
```
For each head this monic cubic is irreducible over Q(v): at the split v=14 mod 23 it stays cubic with no root. The arithmetic in [original.py](original.py) is in the full degree-six original field Q(v,s). Its norm cofactors first eliminate s over Q(v) (the cubic depends on v in the arithmetic case), then conjugate v. This includes all chronological embeddings, not just a chosen real fourth.

Normalize L=ℓ₄ monic; use the [actual marked forward identity](../sdirk-eight-affine-quintic-smooth-profile-excluded/README.md#the-genuine-shared-root-and-its-zeroth-moment). With Lₐ=L(gA), Kₐ=K₃(gA,β), define Δ=LₐKᵦ−LᵦKₐ, cL=aKᵦ−bKₐ, cK=bLₐ−aLᵦ and C(X)=cL L(X)+cK K₃(X,β). A physical zero Δ would force both cL,cK=0; these are full-grade coprime degree-6,4 polynomials at both proof places. Thus every unmarked stage has h=C/Δ and both cL,cK are nonzero. **C(β)≠0 although h₄=0**. In particular C(β) must not be used as a donor reading for the true fifth.

For each Z=L(gY),τ,Ah remove the two head readings at A,B by r_Z(Y,H)=ab(B−A)Z(Y,H)−H[b(B−Y)Z(A,a)+a(Y−A)Z(B,b)]. At the fourth d_Z=r_Z(s,0); d_L=ab(B−A)L(β)≠0. At trial physical fifth y take H=C(gy)/Δ. Use its three distinct nonfirst predecessors A,B,s, with inherited h readings **a,b,0**, and the actual strict moments Y−1−2H, Y²/2−Y−2H and Y³/3−Y²−4H/3. These give τ=Y³−Y⁴/4+2H+ΣλⱼYⱼ³ and Ah=H+Σλⱼhⱼ. The clean-row rank-three theorem applies regardless of any extra silent output. The two genuine fifth parents are
```
Fτ=[d_L rτ−dτ r_L] Δ /[(y−A)(y−B)],
Fh=[d_L r_Ah−d_Ah r_L] Δ /[(y−A)(y−B)] .
```
Both head factors correspond to a padded earlier row, and are nonzero at the physical distinct fifth. There is **no division by y−s**: the trial smooth value at s need not equal the actual marked h₄. The two original grades in (g,y) are (14,3),(14,3). Their exact original padded y-resultant has degree 84 in g for each head.

The source divides this resultant in the original field by exactly
```
g⁹ (Δ/g)² cL L(β)³ [C(β)/g] .
```
The five divisor degrees are 1,9,6,4,9. Both divisions by g are original polynomial identities, and every divisor is nonzero at a true fourth mark. The remaining g polynomial is degree **30**. No gap or extra common factor seen only modulo a prime is deleted.

## Both genuine rears, including zero amplitudes at their clocks

All three terminal ω/b ratios are individually defined and nonzero: x=1−g is tenth, c=x−gu ninth, d is eighth, and the unique reverse zero is the distinct fourth. They are 1,k,k on star and 1,k,−kJ/H on arithmetic, with k=1+2u−u², H=−2+u+4u²−u³, J=2+3u−12u²+4u³. All three have smooth forward values C. The true scaled affine line ρ_C has ρ_C(x)=C(x), ρ_C(c)=C(c)/k. No terminal C-value is assumed nonzero.

For star write σ=c+d=2(x−g), π=cd. The secant of C at c,d equals kρ_C, so its value at x is k C(x). Because (x−c)(x−d)=g²(k−1)≠0, the true second divided difference is C[x,c,d]=−C(x)/g². With cⱼ=[Xʲ]C and c₄=cL≠0 this fixes
```
π=x²+xσ+σ²+[c₃(x+σ)+c₂+C(x)/g²]/c₄ .
```
Both actual rear orders satisfy the monic u²−2u+(x²−σx+π)/g²=0. For arithmetic d=x−2gu and the line through x,c gives the original quintic [H C(d)+2J C(c)−kJ C(x)]/u²=0. Its leading u-coefficient is −8 c₄g⁴≠0. Thus the required rear roots, not merely prime-field points, are all represented.

Use D=(X−β)D₈ and D₈′(z)ωᵢ=t≠0 at unmarked sites. The [corrected Wronskian/calibration](../sdirk-eight-affine-quintic-shared-eighth-excluded/README.md#four-true-readings-of-a-second-quartic-including-zero-terminal-amplitudes) gives D₈ a nonzero scale of
```
C(X)V₄(X)−ρ_C(X)(X−β)L(X)
```
where V₄=−[DW(L)−LR]/t is a quartic. At gA,gB its value is (z−β)L(z)ρ_C(z)/C(z), using the two nonzero head readings. At the **three unmarked terminal clocks** the individual cardinal weights instead give V₄(z)=(z−β)L(z)/(ωᵢ/bᵢ), even if C(z)=0. These five distinct interpolation values uniquely recover V₄. After removing their five factors from the nodal expression, the missing cubic must vanish at the actual fifth gy. No weight equality or value 1/C(x), 1/C(c) or 1/C(d) is used.

## Original-to-residue coverage

Both 20353 and 28921 completely split 2v²−1 and both monic fourth cubics for **each** v, all roots simple. All rational coefficient denominators used at these places are units. The 30-degree g polynomials retain full degree and squarefree reduction, so each true g is integral at a place above the selected v,s. On each such section the calibration guards, C(β),g,L(β) are units; both true fifth parents retain cubic degree and have a common monic *linear* factor. A true fifth is integral and specializes to that root. The actual star quadratic or arithmetic quintic retains full grade, simple roots, and all individual donor/interpolation guards are units throughout the resulting finite extension. The reconstructed missing polynomial retains degree three and does not vanish at the true common-residue fifth. This eliminates all characteristic-zero lifts. For each v,s,front, the star rear contributes 30·2=60 and arithmetic 30·5=150 weighted sections: **2,520 per prime**. Each irreducible gap factor is evaluated at one root in a common finite field and its conjugates accounted for by the full finite norm, since its coefficients are defined over the chosen g-field.

With python-flint 0.9.0 run `python -Bu certify.py`, `python -Bu direct.py` and `python -Bu stock.py LEAN EMPTY_DIRECTORY`. At two disjoint split primes 3121 and 4919 the independent implementation uses raw four-row determinants on each smooth fifth trial. It recovers the two possible star gaps by direct quartic collinearity, not the divided-difference formula for π. Rather than solving for a missing monic cubic, it imposes a single six-row determinant at the actual candidate fifth and all five anchors, and takes its gcd with the entire gap polynomial without selecting a gap root. The [public stock Init module](../../lean/RKCert/ReviewedNative/SDIRK8AffineQuinticSharedFourth.lean) checks 48 complete finite-section Bézout receipts; the tableau, exact projections and specialization arguments are at source level.
