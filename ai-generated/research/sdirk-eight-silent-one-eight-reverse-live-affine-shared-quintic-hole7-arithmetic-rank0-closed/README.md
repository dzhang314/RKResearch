# Corrected arithmetic-front actual seventh hole with early anchor rank loss

Over any characteristic-zero field this excludes the arithmetic-front \(\Delta_{ab}=0\) portion of the [corrected distinct nine-site shared-quintic chart](../sdirk-eight-silent-one-eight-reverse-live-affine-shared-quintic-hole-literal-closed/README.md) for a ten-stage strict SDIRK8. Physical one alone has a quadratic defect and is ordinarily and reversely silent. Among the other nine distinct clocks, the only ordinarily silent row \(\zeta\) is actually reverse-live. The common root is genuinely ordinary at **physical seven**, \(r=c_7\), with true \(h_7=0\) but \(H(r)\ne0\). Physical six has true \(h_6=H(c_6)\), even if \(\zeta=6\). Neither \(h_6=0\) nor \(c_6=r\) is substituted. This covers \(J\ne0\) and does not divide \(J\). No ordering is used.

## Exact alternate first-five anchor

The [arithmetic early-rank source](../sdirk-eight-silent-one-eight-reverse-live-affine-shared-quintic-hole6-arithmetic-early-rank-closed/README.md) through its first five stages applies unchanged, since these are all physical nonholes, regardless of their ordinary weights. The new bundled model contains only those stages. Put \(a=2+2t,\ b=3+4t,\ 2t^2=1,\ s=c_4/\gamma,\ y=c_5/\gamma,\ \rho=r/\gamma\). The old \(a,b\) anchor has zero determinant, making both \(h_bL_a-h_aL_b\) and \(h_aK_b-h_bK_a\) vanish, with \(L_i=L_4(\gamma i)\) and \(K_i=K_3(\gamma i,r)\).

The first equation has an exact irreducible absolute \(\gamma\) norm \(M\) of degree eight. The coefficient of \(t\) is a unit in \(\mathbb Q[\gamma]/M\), so \(t\) is reconstructed over that exact field. The second equation yields a relative \(\rho\) cubic \(R=0\), with unit leading and constant coefficients before taking its monic normalization. Its absolute norm in \(\rho\) is monic, irreducible and of degree \(24\). The model uses the complete exact coefficient field \(\mathbb Q[\gamma,\rho]/(M,R)\), not a numerical root or a chosen real embedding.

In the [physical clean graph](../sdirk-eight-silent-one-eight-reverse-live-affine-shared-quintic-hole67-clean-bridge/README.md), the actual fourth pivot \(D_s=D(s)\ne0\) and \(B_s=B_*(s)\) come from removing the genuine two-clock pad from \(L_4-(L_a/h_a)H_4\) and \(K_3-(K_a/h_a)H_4\) respectively (arguments normalized to \(c/\gamma\)). The true alternate anchor is
\[
 U=K_aD_s-L_a B_s,\qquad U\alpha=-h_aB_s,\quad U\beta=h_aD_s.
\]
Since \(\alpha,\beta,h_a,D_s\ne0\), both \(U,B_s\ne0\). There is no requirement that either \(L_a\) or \(K_a\) individually be nonzero. Use the exact scaled profile
\[
 \widehat H(X)=U H(X)=h_a\{-B_s L_4(X)+D_s K_3(X,r)\}.
\]
The replay checks its full first-four literal interpolation and its actual fifth-amplitude identity algebraically. With \(E_3(Y)=(Y-a)(Y-b)(Y-s)\) and \(d'=d_1+d_2(s+y)\), put
\[
 V=b_1D_s-B_s d',\quad V_*=L_ab_1-K_ad',\quad
 A_5=U\bar A+h_a a_1V+R_A V_*,\quad
 T_5=U\bar T+h_a t_1V+R_\tau V_*.
\]
These are the [actual fifth rows](../sdirk-eight-silent-one-eight-reverse-live-affine-shared-quintic-hole6-arithmetic-early-rank-closed/README.md) with the exact \(E_3(y)D_s\) pads removed, audited directly before any resultant. No division by \(V,J\), by a y-leading coefficient, or by a fifth-stage moment is used.

## Exact degree-loss split

Both \(A_5,T_5\) are nominal bidegree \((2,2)\) in \((s,y)\). Their padded \(y\)-resultant \(S\) has \(s\)-degree six. Over the exact degree-24 coefficient field the replay obtains and verifies
\[
 S=U\,\Lambda\,Z,\qquad
 \deg_s U=2,\quad \deg_s\Lambda=1,\quad \deg_s Z=3.
\]
Only the source-level true anchor \(U\ne0\) is discarded. The monic factor \(\Lambda\) is the exact gcd of the two \(y^2\) coefficients, each of \(s\)-degree one. It is **retained**. Both original forms specialize modulo exact \(\Lambda(s)=0\) to affine \(y\) forms, not to the nominal quadratic determinant. Each affine retains full degree and the pair has gcd one in all four base residue fields. Thus no fifth clock is lost because of a modulo-only degree drop or a putative root at infinity. The other branch \(Z=0\) retains the entire cubic and all its relative fibers; both original \(y\) parents retain degree two and have linear gcd in every fiber. The native scalar companions `signedSplit` and `linearLoss` separately check the guarded factor split and degree-loss necessity, without inverting the remaining linear slopes.

## True sixth and signed tail, all actual placements

Apply the [actual seventh J=0 affine-sixth/signed-rear gate](../sdirk-eight-silent-one-eight-reverse-live-affine-shared-quintic-hole7-arithmetic-j0-closed/README.md) with common scaling \(U\) in place of \(\Delta\). Its construction holds for any nonzero profile scale and never uses \(J=0\) after the early ingress. Indeed for \(h(Y)=U H(\gamma Y)\), the cubic \(P_3(Y)=h(Y)-[Y^4]h(Y)\prod_{\xi=a,b,s,y}(Y-\xi)\) interpolates the four genuine prior amplitudes. The padded literal sixth polynomial has degree at most five and vanishes at all four prior physical clocks. Its quotient is affine at the true \(v=c_6/\gamma\); [native literalAffine](../../lean/RKCert/ReviewedNative/SDIRK8HoleSevenLiteralSixthAffine.lean) checks the purely polynomial implication. No affine slope is assumed at source level. In the complete regular residue fibers its nominal leading coefficient is checked to be a unit, covering any putative exact slope loss.

Write \(x=c_{10}\) and \(U_5(X)=\prod_{i=2}^6(X-c_i)\), using actual sixth recovered by that affine gate, **not** the normalized hole \(\rho\). There are only these three rear tests:
* For ordinary star eighth, the paid symmetric pair \(c_8,c_9\) is reconstructed by the actual \(\eta^2\) relation. The two visibility-independent signed values are each nonzero in every field.
* For ordinary arithmetic eighth, the genuine quintic in the actual gap \(u=(x-c_9)/\gamma\) is unit-leading. The two visibility-independent signed quadratics, physical reverse terminal \(kU_5(c_9)+2U_5(x)\), and true quintic have gcd one.
* For actual silent eighth, the true ordinary nonhole product is \(U_5(X)(X-x)(X-c_9)\), with no \(c_8\) factor. The three linear signed necessities are full and gcd one. No ordinary rear shape is imposed here.

In each ordinary-eighth test the two signed conditions use the eight **physical** nonhole clocks, including the actual early \(\zeta\) if applicable. They simultaneously cover \(2,3,4,5,6\) as the ordinary-silent placement without identifying it with a virtual weight. The actual silent eighth is separate. All identities use ordinary precision seven and true reverse chronology only.

## Complete local receipt

The proof prime is \(1013\). The entire monic absolute \(\rho\)-parent retains degree 24 with simple factor degrees \(2,2,2,18\). For each absolute \(\rho\) residue, the gcd of the monic degree-eight \(\gamma\) parent and its relative \(\rho\) equation viewed in \(\gamma\) is linear, recovering all compatible reductions. The original relative \(\rho\) leading and constant coefficients are units. In these four base fields, \(U,\Lambda,Z,S\) all retain degrees \(2,1,3,6\). The degree-three \(Z\) branches retained have relative degrees \(1,2\) in one degree-two base, \(3\) in each other degree-two base, and \(1,2\) in the degree-18 base. A residue extension evaluates one root of each irreducible relative factor, sufficient by conjugacy over that base; the factors are multiplied back to check completeness. All six true regular \(y\) roots, true sixth affine gates, and all three rear tests pass the contradiction checks.

For a characteristic-zero candidate, choose a place over \(1013\). The monic parents give integral \(\gamma,\rho\). Exact \(\Lambda\) or the full \(Z\) gives integral \(s\); the exact linear pair or full \(A_5\) gives integral \(y\). In regular fibers the full affine sixth gives integral \(c_6/\gamma\), and the true paid parents give the indicated integral tail parameter as needed. Thus this finite replay needs no good reduction of the original tableau or weights. It neither removes a factor merely because \(U\) reduces to zero nor uses a degree that was lost in reduction.

Run `python3 check_rank_0_seventh.py` with `python-flint==0.9.0`. The exact source replay takes under a second and needs no archive, network, neighboring executable or saved coefficient dump. The generic scalar lemmas were checked with Lean `4.36.0` and matching Mathlib; the scalar arithmetic and its physical identification are source-level. The remaining corrected arithmetic-front actual seventh case is \(J\ne0,\Delta_{ab}\ne0\). The unrestricted strict SDIRK8 **10–11** interval is unchanged.
