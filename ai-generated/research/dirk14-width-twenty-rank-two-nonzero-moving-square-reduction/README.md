# Nonzero coupling at reverse rank two leaves only two square-moment residual geometries

**Theorem (real, scoped).** In the original ordinary real lower triangular 20-stage order-fourteen rank window \((e_6,e_7,e_{11})=(13,14,19)\), suppose \(\dim U_r=2\), \(\dim M_4=4\), and nonzero ordinary moving coupling. Then:
* At forward invariant dimension \(z=2\), necessarily \(F_3=U_f\), \(M_3=U_r\), \(f_4=3,f_5=4\). In the two-mask geometry of that invariant cubic, \(S(0)\ne0\), and all common roots of the exterior Legendre multiplier \(S\) and \(L_7\) have varying exterior head values.
* At \(z=3\), necessarily \(M_3=U_r\). The ordinary three-mask geometry is impossible; only the two-mask exceptional varying origin of the full-fourth-rank proof can survive. Its moving coupling polynomial is a nonzero multiple of \(x\) in original forward clock, its Legendre multiplier \(S\ne0\), and every common root of \(S,L_7\) has varying exterior heads.

In either surviving geometry there is at most one *polynomial residual* of a precisely specified top degree, described below. These are real exclusions and necessary conditions for the stated rank window, not a claim to close the remaining nonzero-coupling cases.

## 1. The actual fourth space gives an extra clock mark for constant moving numerators

Use original \(C=\operatorname{diag}(\mathbf c)\), \(B=\operatorname{diag}(\mathbf b)\), actual numerical and pure spaces \(E_j,F_j\), and \(M_j=\operatorname{Ann}E_{13-j}\), with grade equal to rooted tree size minus one. The [genuine band and coupling theorem](../dirk14-width-twenty-unmarked-forward-core-weighted-coupling/README.md) gives \(z=2\) or 3, forward bands \(F_6=U_f+\mathbf w\mathcal P_{5-z}(C)\), \(F_7=U_f+\mathbf w\mathcal P_{6-z}(C)\), and reverse bands
\[
 M_6=U_r+\boldsymbol\eta\mathcal P_3(C),\quad
 M_7=U_r+\boldsymbol\eta\mathcal P_4(C).
\]
The actual rank-four fourth adjoint saturates its degree-one cap:
\[
                           M_4=U_r+\boldsymbol\eta\mathcal P_1(C).
\]
In particular, for any \(\mathbf d=\mathbf u+\boldsymbol\eta Q(C)\) with \(\mathbf u\in U_r\) and constant \(Q\), both \(\mathbf d,C\mathbf d\in M_4\). This pays their annihilation of actual \(E_9\) vectors, even when \(\mathbf d\) is not in \(M_3\).

The earlier [coupling-independent small-core theorem](../dirk14-width-twenty-small-forward-coupling-independent/README.md) and [three-forward full-fourth theorem](../dirk14-width-twenty-three-forward-fourth-rank-four-coupling-independent/README.md) give the asserted \(F_3=U_f\) at \(z=2\) and \(M_3=U_r\) in both dimensions (strict true rank \(\dim M_3\ge2\)). We use their actual indicator masks, true cleared head, and local grade-nine transfer where stated. Writing
\[
                           B\mathbf w=\mathbf u'+\boldsymbol\eta p(C),
                  \qquad \mathbf u'\in U_r ,
\]
the actual moving polynomial \(p\) is nonzero of degree at most \(z-2\). Changes to the raw head by invariant clearing shifts change only \(\mathbf u'\), since \(BU_f\subset U_r\).

## 2. Forward invariant dimension two

Use the [actual invariant-cubic geometry and square argument](../dirk14-width-twenty-small-reverse-invariant-cubic-zero-moving-exclusion/README.md), whose square/count/locality proof was freed of ordinary Gauss assumptions in the cited small-core theorem. Thus the two disjoint grade-three indicator masks are genuine, \(\mathbf w\) is cleared on them, and the exterior relation is \(L_7(c_i)=w_i S(c_i)\), with \(S\ne0,\deg S\le4\). Put \(G=\gcd(L_7,S)\) monic, \(\delta=\deg G\), \(P_*=L_7/G,S_*=S/G\). The actual nonzero localized pole vectors, constant-pole zero heads, and at most \(k+1=3\) bad poles of that proof apply without an ordinary-pool premise, using the Gram clean-axis argument. The \(\theta_\xi\) on its \(n=16-\delta\) effective exterior labels are the corresponding nonzero barycentric coefficients. If \(s_p\) counts varying poles, the number of off-pole effective labels is \(16-s_p-\delta\ge16-2\delta\).

Here \(p\) is a nonzero constant. Take the literal \(\mathbf d=B\mathbf w\). By §1 both \(\mathbf d,C\mathbf d\in M_4\), since the head quotient of \(\mathbf d\) is the constant \(p\).

If \(f_4=4\), the true cleared \(\mathbf w,C\mathbf w\) are grade four. Their genuine products and a further mark of \((C\mathbf w)^{\odot2}\) put \(\mathbf w^{\odot2}\odot\mathbf c^{\odot j}\) in \(E_9\) for \(j=0,1,2,3\): use \(\mathbf w^2,\mathbf w\odot C\mathbf w,(C\mathbf w)^2\), and the mark of the last. Pairing with both \(\mathbf d,C\mathbf d\) gives all five square moments \(j=0,\ldots,4\) for \(\mathbf d\). The polynomial square interpolation and good-pole argument of the invariant-cubic proof needs exactly these actual moments and a constant moving numerator. It therefore forces \(p=0\): its full-degree identity gives \(Q=p=S_*T\) with \(\deg T\le\delta-4\), and more good poles than this degree force \(T=0\). Contradiction.

If \(f_4=3,f_5=5\), the true \(\mathbf w\in F_5,C\mathbf w\in F_4\); the earlier forward origin proof gives \(S(0)\ne0\). The genuine mixed square, \((C\mathbf w)^2\) and its first mark pay \(j=1,2,3\) in \(E_9\). Pairing with both \(\mathbf d,C\mathbf d\) now gives the four moments \(j=1,\ldots,4\) for \(\mathbf d\). The shifted interpolation \(Z_x\) of that same proof, with \(S_*(0)\ne0\), again forces \(p=0\). Hence only \(f_4=3,f_5=4\) survives.

In that remaining case \(C\mathbf w\in F_4\), \(S(0)\ne0\). We earn the actual exponent tests \(j=2,3\) in \(E_9\) from \((C\mathbf w)^2\) and its mark. Both true rank-four rows \(\mathbf d,C\mathbf d\) give \(j=2,3,4\) for \(\mathbf d\); the exponent \(j=1\) is **not** claimed. Interpolate \(Z_{x^2}\) at the actual effective labels by the samples
\[
       Z_{x^2}(\xi)=\xi^2\frac{\sum_{\mathrm{ext},\,c_i=\xi}d_iw_i^2}{\theta_\xi}.
\]
The three moments imply \(\deg Z_{x^2}\le n-4=12-\delta\). The off-pole identity is \(S_*Z_{x^2}=x^2 P_*^2p\) at every off-pole label, including zero, where the actual sample and right side are zero. The difference has degree at most \(16-2\delta\), and at least \(16-2\delta\) distinct off-pole roots.

If it vanishes identically, coprimality of \(S_*\) with \(P_*\) and \(x\) (the latter follows from \(S(0)\ne0\)) gives \(Q=p=S_*T\), \(Z_{x^2}=x^2P_*^2T\), now with \(\deg T\le\delta-4\). The earlier good-pole proof is unchanged: each good pole is proper and hence nonzero, so the extra factor \(x^2\) cancels at each such label, and \(T=0\), contradiction. If \(s_p<\delta\), the off-pole root count strictly exceeds the degree cap, giving that impossible identity. Thus in every survivor \(s_p=\delta\), and
\[
                 S_* Z_{x^2}-x^2 P_*^2p=\kappa V_{\mathrm{off}},
                  \qquad\kappa\ne0 ,
\]
where \(V_{\mathrm{off}}\) is the monic product of the actual \(16-2\delta\) off-pole factors. This formula includes \(\delta=0\); no genuine varying-pole premise is added for that empty set. The nonzero multiple is the unresolved residual, not a contradiction.

## 3. Forward invariant dimension three

Use the true ordinary three-mask and exceptional varying-origin geometries of the cited full-fourth theorem. Its actual head \(\mathbf w\) is a cleared raw grade-four head, with \(\mathbf w^2\in E_8\) and its first clock mark in \(E_9\). In the exceptional case there is the actual grade-six \(\mathbf u_0\), supported at original zero and clear on the two masks, with the genuine grade-ten \(\mathbf u_0\odot\mathbf w\in E_{10}\), and equation
\[
                     \lambda u_{0,i}+S(0)w_i=L_7(0)
\]
on the exterior origin; \(\lambda\ne0\). The square budgets use the numerical raw head square minus constant mask shifts, not a generic grade-six square.

If \(S=0\) in the actual full Legendre relation \(L_7(\mathbf c)=\mathbf u+\mathbf w S(C)\), then \(L_7(\mathbf c)\in U_f\) and hence \(B L_7(\mathbf c)\in U_r\). At each physical non-Gauss clock the entire raw ordinary weight block consequently belongs to its local \(U_r\), because the scalar \(L_7\) at that label is nonzero. Such pools are zero since every local member of \(U_r\) kills summation. Scalar moments then give exactly the seven Gauss ordinary pools. In the full causal reverse projection of \(U_r=M_3\), non-Gaussian raw weight blocks vanish and each Gauss pool survives. These are the only ordinary-pool consequences used by the [five-Gaussian-witness third-space exclusion](../dirk14-width-twenty-rank-nineteen-k2-third-contains-core-gaussian-exclusion/README.md); its projected primitive/commutator budgets use \(NU_r\subset M_4\) and the actual bands, both earned here. Thus that proof applies in this \(S=0\) case even though the original moving multiplier is nonzero. This excludes \(S=0\).

Suppose \(S\ne0\), \(\deg S\le3\), let \(G,\delta,P_*,S_*\) have their usual meanings, and use the actual effective coefficients and counts of the full-fourth theorem: \(n=15-\delta\), and \(15-s_p-\delta\) off-pole effective labels. In particular its exceptional varying origin is a genuine off-pole sample, not a root of \(G\).

Choose **the actual** \(\mathbf d=\boldsymbol\eta\in M_4\). Also \(C\mathbf d\in M_4\) by §1. Thus the actual \(E_9\) tests \(\mathbf w^2,C\mathbf w^2\) give square moments \(j=0,1,2\) for this \(\mathbf d\) by the extra clock advance. Its moving numerator is the nonzero constant 1. The true square interpolant \(Z(\xi)=\sum_{\rm ext,\xi}\eta_iw_i^2/\theta_\xi\) satisfies \(\deg Z\le n-4=11-\delta\). At every ordinary off-pole label \(S_*Z=P_*^2\) by its actual constant head.

When the exceptional origin is absent, this is all off-pole labels, so their count at least \(15-2\delta\) exceeds the degree \(14-2\delta\) of the difference. Thus \(S_*Z=P_*^2\) identically. The remainder of the prior full-fourth theorem applies verbatim to this nonzero constant numerator: it needs just the true square moments and global identity, since local \(U_r\subset M_4\) kills the numerical square, the nonformal head group has zero \(\eta\)-pool and hence vanishes through \(B\mathbf w-\eta p\in U_r\), and the true trace supplies a proper receiver. It rules out this identity and hence the ordinary geometry.

At an exceptional origin, if \(p(0)\ne0\), we can restore the same justified sample for this \(\mathbf d=\eta\) without claiming \(\eta\in M_3\). Indeed \(B\mathbf u_0\in U_r=M_3\), so
\[
       \langle B\mathbf w,\mathbf u_0\odot\mathbf w\rangle
          =\langle B\mathbf u_0,\mathbf w^{\odot2}\rangle=0 .
\]
Also the actual \(\mathbf u'\in U_r=M_3\) in the weighted head decomposition kills \(\mathbf u_0\odot\mathbf w\in E_{10}\). Its support is only at the exterior origin, so subtraction gives
\[
                         p(0)\langle\boldsymbol\eta,
                                      \mathbf u_0\odot\mathbf w\rangle=0 .
\]
The nonzero \(p(0)\) therefore pays exactly the grade-ten pairing needed at that sample. Multiplying the literal origin identity by \(\eta_i w_i\), summing and using the actual \(\theta_0\) relation gives \(S_*(0)Z(0)=P_*^2(0)\). The same global identity and prior receiver contradiction follow. Thus only \(p(0)=0\) survives; since \(\deg p\le1\), \(p\) is a nonzero multiple of \(x\).

In this final geometry, do not claim the missing exceptional origin pairing. The polynomial difference \(S_*Z-P_*^2\) is of degree at most \(14-2\delta\) and has its actual roots at all ordinary off-pole labels, now omitting zero. Their number is \(14-s_p-\delta\ge14-2\delta\). If it vanishes identically (whether or not it was earned at zero separately), the prior theorem's post-identity argument again contradicts the nonzero moving numerator, including the uniform polynomial head at the exceptional origin by its literal equation. Thus it is nonzero; \(s_p<\delta\) would give too many roots. Hence \(s_p=\delta\), and the unresolved residual is
\[
                 S_* Z-P_*^2=\kappa V_{\mathrm{off},\ne0},
                       \qquad\kappa\ne0 ,
\]
where \(V_{\mathrm{off},\ne0}\) is the monic product of the \(14-2\delta\) actual ordinary off-pole factors excluding the exceptional origin.

## Replay and scope

The replay checks the new true square exponent budgets, exact interpolation degree caps and off-pole excess/equality counts in both residuals. All inherited exact primitive and clean-axis checks are pinned. The two surviving true geometries are left open even if all their labels are distinct; no rank-three fourth space or unrestricted width-twenty exclusion is claimed.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
