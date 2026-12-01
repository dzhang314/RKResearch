# Each true fourth clock differs from all three earlier local clocks on a full ten-stage chain

Let a characteristic-zero lower triangular RK tableau have a common nonzero diagonal γ, ordinary order at least eight, at most ten physical stages and a nine-edge active dependency path. At **each** of the true ordinary and normalized signed-reverse starts, the fourth chronological clock differs from all three preceding clocks on **that same side**. Thus each end starts with four distinct local clocks. The statement allows a fourth clock to meet an unrelated clock at the other end and does not classify the other two central sites. It remains valid at every lost calibration rank and does not resolve the unrestricted 10–11 real width interval.

Use the [complete clean-source exclusion](../sdirk-eight-depth-nine-clean-source-impossible/README.md) and the physical count split there: all defect entries are nonzero. The [all-dirty complete intersection](../clock-localized-tail/tied-stage-floor/SIMPLE-LEGENDRE-COMPLETE-INTERSECTION-AND-WEIGHTS.md) supplies the true quartic L(c)=z(A(c)+Bz), L(t)=70t⁴−140t³+90t²−20t+1, B≠0, in the normalized forward defect z=2δ/γ². The [equal-ratio exclusions](../sdirk-eight-depth-nine-equal-other-scales-impossible/README.md), including the [positive scale](../sdirk-eight-depth-nine-equal-positive-scale-impossible/README.md) and [lost component](../sdirk-eight-depth-nine-equal-lost-impossible/README.md), leave u≠v. These are the true ordinary and signed-reverse initial ratios, not weights. The [nonzero initial factors and opposite quartic Segre G](../sdirk-eight-depth-nine-unequal-ratios-finite-diagonals/README.md) apply including both lost ranks.

## A true fourth clock can be occupied only at one of three low-degree ratios

Take s=u or s=v, use its local dimensionless clock x=c/γ, and the corresponding local normalized defect z (divide the signed defect by the individual weight on the same stage). Put β=1+2s−s², k=4s−β(2−s), j=4s³−12s²+3s+2, τ=−βj/k. The three earlier sites are sᵢ=1+i s for i=0,1,2 with defect values 1,β,τ. They are distinct. β,k,j,s,s−1,s−2 are genuine units under the incoming physical hypotheses. Let D=d₀+d₁x+d₂x² interpolate those defects and let P interpolate L(γsᵢ) divided by their respective defects. The [true fourth-row identity](../sdirk-eight-depth-nine-equal-ratios-finite-diagonals/README.md#the-paid-early-cubic-for-either-actual-fourth-clock) is local and independent of equality between the two starting ratios:
```
zV(x)=U(x),       U=JD−D,
V=(x−1)/β−d₁/2−d₂[1+x+(x−1)/β]/3,
```
where J integrates from zero. The actual accelerator, divided by its common γ² (and by its own weight at a signed site), is k(D(x)−z). Indeed kD is the quadratic 2(3s−2)(x−1−s)(x−1)+k[1+2(x−1)−(x−1)²]. Both accelerators are [live at the true fourth](../sdirk-eight-depth-nine-both-heads-live/README.md). Therefore z−D(x)≠0 there regardless of the ranks of either scalar calibration. The polynomial identity is
```
U−DV = Kₛ∏ᵢ(x−sᵢ),   Kₛ=−2s³(s−2)(s−1)²/(3βk²)≠0.
```
Thus V(x)=0 **if and only if** x meets one of the preceding three sites. At site 0,1,2 its respective values are (s−2)f₀/(3k), (s−1)f₁/(3βk), −f₂/(3β), where
```
f₀=4s²+s−2,
f₁=s⁵−9s⁴+14s³+16s²−6s−4,
f₂=2s³−8s²+s+2.
```
They are irreducible of degrees 2,5,3 respectively. In particular an occupied site is not ruled out simply by incorrectly forcing the fourth defect to equal the earlier one at V=0. We test all three fields.

## Elimination at the actual occupied fourth, with no cofactor or opposite-slope division

In K=ℚ[s]/fᵢ set the **true** local fourth a=γ(1+i s). Use q for the other initial ratio as an indeterminate. The three [original fourth-clock bilinears](../sdirk-eight-depth-nine-first-ratios-algebraically-dependent/README.md) now have form Lⱼ(γ,q)d₀+Mⱼ(γ,q)d₁=0, with d the opposite fourth as a projective pair. Form all three LⱼMₖ−LₖMⱼ. The original ℤ[γ,s,q] divisions by γ⁴ q³(q−1)²(q−2) have zero remainders and the factors are physical units; retain their three quotients H₀,H₁,H₂ in K[γ,q]. Then H₀,H₁,H₂ and the independent quartic Segre G all vanish. This remains a necessary system if opposite slopes vanish simultaneously, if the carrier rank is lost, or if a specialized polynomial leading term drops. Neither d, a kernel coordinate nor a Legendre coefficient was solved for. Conversely no assertion is made that the wedges alone suffice.

The scalar proof applies to the signed fourth too: swapping the two local ratios and their fourths sends the raw three bilinears (P₀,P₁,P₂) to (P₀,P₁,P₁−P₂), with the two mixed columns exchanged. This is checked as an exact polynomial identity and by separately reading both literal orientations. G is symmetric as an original polynomial. Hence no equality of u and v, of raw forward/reverse weights or of defects across different stages is used.

All H's have q-degree 6 and G has q-degree 15. Use the six padded q-resultants of the four polynomials. A common true finite q kills every determinant, also at an original γ where degrees drop. For the first resultant (H₀,H₁) the entire original γ-projection is reconstructed over K:

| occupied site | input γ-degrees H₀,H₁ | nominal γ bound | exact degree | exact γ-order | strict degree | first and second good place (p,s) |
|---|---|---:|---:|---:|---:|---|
| 0 | 14,15 | 174 | 156 | 24 | 132 | (1019,913),(1021,871) |
| 1 | 16,17 | 198 | 174 | 24 | 150 | (1009,72),(1021,236) |
| 2 | 16,17 | 198 | 174 | 24 | 150 | (1009,50),(1013,929) |

Represent K coefficients in the power basis in s. For m=[K:ℚ], the padded first determinant has auxiliary s-degree ≤12(m−1) before reduction modulo fᵢ. Exact Lagrange weights in K, that many plus one auxiliary inputs, and the full nominal γ-bound plus one consecutive integer points reconstruct every rational coefficient, including the true original zero orders. Only rational numerical content is removed. The leading degree and nonzero constant of the γ²⁴-deflated original projection are separately preserved at **both** listed places. The fᵢ retain full degree and each cited s is a simple root with coefficient denominators units. All q-degrees of all four inputs survive. In particular a true γ and its reciprocal would be integral at each extension of the chosen K-place. Reduction would give a root of the strictly deflated first resultant and of the other five, whether or not a particular opposite fourth is itself integral. Their complete reduced gcd is 1 at each stated place. One place per abstract irreducible K eliminates every real and nonreal embedding. There is no division by an unearned γ-power or by a projected polynomial factor guessed from its reduction.

## Two-sided quartic fit now has no fourth pole

At either actual fourth, the theorem above and z≠0 yield V≠0, U≠0 and z=U/V. Because z−D≠0, the first three sites give A(γX)=P(X)−B D(X), and the fourth gives the unique local coefficient
```
B=[L(γx)−zP(x)]/[z(z−D(x))]
 =V(x)[L(γx)V(x)−U(x)P(x)]/[Kₛ U(x)∏ᵢ(x−sᵢ)].
```
All displayed denominators are now guaranteed on the true chain. Write A_f(t) for the forward fit in physical t and A_r(t) for the normalized reverse fit evaluated at its local x=(1−t)/γ. With the genuine nonzero same-site transport scale λ, A_r=λA_f and B_r=λ²B_f. In particular **B_f A_r(t)²=B_r A_f(t)²** as a degree-at-most-four polynomial in physical t; over ℝ the two B have the same sign. This supplies up to five necessary coefficient checks on the remaining unequal-ratio chart without choosing a cofactor row or dividing an A coefficient. It does not claim those checks alone exclude the remaining methods.

Run `python3 -Bu head.py` (SymPy 1.14.0), `python3 -Bu certify.py`, separately `python3 -Bu direct.py` and `python3 -Bu kernel.py` (python-flint 0.9.0). At each proof place the direct constructor uses both chronological rooted-word pencils and a separate physical three-node Legendre fit over 322 or 352 γ-probes, exceeding the complete nominal companion bounds. All six entire projections match up to their fixed nonzero numerical scales. The [stock Init certificate](../../lean/RKCert/ReviewedNative/SDIRK8DepthNineFourthsAvoidOwnTriples.lean) and `python3 -Bu stock.py LEAN EMPTY_DIRECTORY` check the six whole-field Bézout separators; the source/characteristic-zero theorem is not an end-to-end native HasOrder proof.
