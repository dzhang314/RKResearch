# Eight-clock strict SDIRK8, F=0: no all-singleton opening

**Claim.** A strict ten-stage SDIRK tableau over any characteristic-zero field, of ordinary order at least eight, with all literal quadratic defects nonzero and exactly eight distinct clock labels, cannot have its first three or its last three physical clock labels all singleton in the \(F=0\) chart below. No ordering, positive weights, or extra diagonal restrictions are assumed. This does not exclude eight clocks generally.

Use the [eight-clock double-fibre frame](../sdirk-eight-all-dirty-eight-clock-rank/README.md). In diagonal-one coordinates \(x=c/\gamma\), \(t=x-m\), \(2m=1/\gamma\), the complete intersection has
\[
 U=L_4-g(A_2+Bg),\qquad V=L_3-gD_3,\qquad B\ne0.
\]
Thus \(F=0\) means the \(g^2\) coefficient in the second equation is zero. Write \(D\) for the monic product of the two doubled-clock factors. The three Gaussian roots of \(L_3(t)=t^3-3m^2t/5\) are the two D labels and the unused root \(\rho\), at which no actual clock occurs. The singleton residual is a nonconstant Möbius function
\[
 g=L(t)/M(t),\quad L(t)=t-\rho,
 \qquad M\text{ linear},\quad M(\rho)\ne0 .
\]
Indeed \(Q=BL_3\) and \(P=D\pi\), so \(M=\pi/B\). All clock labels at Gaussian roots are therefore D, not S; the unused root is forbidden.

## The actual first three, terminal, and fourth

Assume the first three labels are S. The [physical first-three phases](../clock-localized-tail/tied-stage-floor/FIRST-THREE-ROWS-AND-PHYSICAL-LEVEL-OBSTRUCTIONS.md) are arithmetic and star. The star has equal second and third residuals at distinct labels, contrary to injectivity of \(L/M\). Use offsets \(y=x-1=t+m-1\), so the actual first three are \(0,u,2u\), with defects \(1/2,\kappa/2,q/2\). Write
\[
 \kappa=1+2u-u^2,\quad D_0=-2+u+4u^2-u^3,\quad
 r=\frac{2u(3u-2)}{D_0},\quad q=1+4u-4u^2+2ru .
\]
The true arithmetic phase and nonzero defects require \(u,3u-2,D_0,\kappa,q\ne0\). Injectivity gives \(u\ne2\): there \(\kappa=q=1\).

Directly fitting the three points gives
\[
 \begin{split}
  g(y)&=\frac{1+p y}{2(1+v y)}=\frac{y+1/p}{2(1+v y)/p},\\
  p&=-\frac{2u^2-6u+3}{3u-2},\qquad
  v=-\frac{(u-1)^2}{(3u-2)(u^2-2u-1)} .
 \end{split}
\]
The nonzero constant term and finite numerator root ensure \(p\ne0\); the nonconstant denominator and no common root give \(v\ne0,\ p-v\ne0\). With \(\rho=a m\), \(a=0\) or \(a^2=3/5\), the unused Gaussian root in offset coordinates is \(h=(1+a)m-1=-1/p\). Consequently
\[
 m=\frac{1+h}{1+a}=\frac{(u-1)(2u-1)}{(1+a)(2u^2-6u+3)}\ne0 .
\]
Thus \(u-1,2u-1\ne0\). The replay uses these true guards, including \(p-v\ne0\), and checks every cleared rational-function denominator.

The last normalized clock is \(x_R=2m-1\) by the genuine weighted mirror (all physical weights are nonzero). Its centered coordinate is the negative of the first. If the last clock were D then both endpoints would be Gaussian by reflection, impossible for the first singleton. Hence the last clock \(y_R=2m-2\) is S and cannot coincide with any of the first three.

Let \(T_2(y)\) interpolate the first three literal defect values, and \(JT_2(y)=\int_{-1}^{y}T_2(z)\,dz\). At each of those three points the paid \(U\) equation gives \(A_2=A_0-BT_2\), where \(A_0\) interpolates the three readings \(L_4(y_i+1-m)/g_i\); this identity holds as polynomials of degree at most two. For the polynomial \(g-T_2\) of weighted grade two, the [actual prefix integration](../clock-localized-tail/tied-stage-floor/EXACT-PREFIX-DIAGONAL-RECONSTRUCTION.md#proof-of-necessity-and-sufficiency) gives
\[
 A(\mathbf g-T_2(\mathbf y))
 =-(JT_2)(\mathbf y)+\mathbf g\odot Q_{\mathrm{aff}}(\mathbf y)
\]
for an affine \(Q_{\mathrm{aff}}\). The first two readings determine \(Q_{\mathrm{aff}}\) by \(g_i Q_{\mathrm{aff}}(y_i)=JT_2(y_i)\). The third identity is checked as well. For the actual fourth row, the earlier vector entries vanish and the physical diagonal is one, giving
\[
 \big(Q_{\mathrm{aff}}(y_4)-1\big)g_4=(JT_2-T_2)(y_4).       \tag{1}
\]
If the fourth clock is S, substituting \(g=L/M\) gives a polynomial with first factors \(y(y-u)(y-2u)\) and, up to a nonzero scalar, only the factor \((u-1)^2 y-4u^2+5u-2\). The replay verifies the factorization and the leading coefficient guard. Therefore the new fourth S must have \(y_4=(4u^2-5u+2)/(u-1)^2\), which must be distinct from the first three, both D, and the last S. If the fourth clock is D there are exactly the two known Gaussian choices.

## Uniform F=0 trace, retaining canceled doubled masses

All formulas below are algebraic identities over a characteristic-zero field. In the centered coordinate, the genuine normalized trace is
\[
             \sum_i \frac1{g_i}=m\sum_i\frac{b_i}{g_i}.
\]
Use \(H_3=I(L_3^2)=4m^6/175\) and put \(S=L_4 M^2-A_2 M L-BL^2\). Then \(S\) has degree six with roots the singleton clocks, and its values at the Gaussian clocks do not vanish. At \(\rho\) this uses \(S(\rho)=L_4(\rho)M(\rho)^2\). The first sum at a D label \(d\) is \(A_2(d)/L_4(d)\); at the six S together it is \(6M'-M(\rho)S'(\rho)/S(\rho)\) by differentiating the product of their linear factors. Therefore
\[
 \sum_i\frac1{g_i}
 =4M'-M(\rho)\frac{L_4'(\rho)}{L_4(\rho)}
            +\sum_{z:L_3(z)=0}\frac{A_2(z)}{L_4(z)} .           \tag{2}
\]

For the second sum, the rational function
\[
 \mathcal R(T)=\frac{H_3 M(T)^3}{D(T) S(T) L(T)^2}
\]
has the correct residues \(b_i/g_i\) at each S. At D label \(d\) let \(w_d=-H_3/[L_3'(d)L_4(d)]\). The difference between the actual doubled total and the residue of \(\mathcal R\) there is
\[
              w_d\left(\frac{M(d)}{L(d)}+\frac{A_2(d)}{L_4(d)}\right).
\]
Indeed insert the [actual grouped fibre masses](../sdirk-eight-all-dirty-eight-clock-rank/README.md#a-trace-expression-retaining-the-canceled-branch) and set \(z=M(d)/L(d)\). Their difference uses the factor
\[
 z(A_2^2+B L_4)+A_2B-z^3L_4^2
 =-(L_4z^2-A_2z-B)(L_4z+A_2).
\]
This does not require \(M(d)\ne0\). At the unused \(\rho\), the pole is double. Its negative residue is
\[
 w_\rho\left(M'+\frac{A_2(\rho)}{L_4(\rho)}
        -M(\rho)\left[\frac{L_4'(\rho)}{L_4(\rho)}
                     +\frac{D'(\rho)}{D(\rho)}\right]\right).
\]
The sum of all residues is zero because \(\mathcal R(T)\) vanishes to order at least seven at infinity. This also follows algebraically from partial fractions and the \(T^{-1}\) coefficient. Combining the pole corrections and evaluating the three Gaussian weights \(4/9,5/18,5/18\) gives
\[
 \sum_i\frac{b_i}{g_i}
 =M'+\frac{10\rho}{9m^2}M(\rho)
       +\sum_{z:L_3(z)=0} w_z\,\frac{A_2(z)}{L_4(z)} .          \tag{3}
\]
For the coefficient of \(M(\rho)\), the centered \(\rho=0\) sum is zero. Otherwise \(\sum_{d\ne\rho}w_d/(d-\rho)=-7/(12\rho)\), while \(L'_4/L_4+D'/D=-15\rho/(2m^2)\). Subtracting the latter times \(w_\rho=5/18\) produces \(2/(3\rho)=10\rho/(9m^2)\).

If \(A_2=a_0+a_1t+a_2t^2\), the Gaussian sums in (2) and (3) are \(-35(a_0+m^2a_2)/(2m^4)\) and \(-35(a_0+5m^2a_2/3)/(12m^4)\), respectively. Also \(L'_4(\rho)/L_4(\rho)=-10\rho/m^2\) including \(\rho=0\). Thus the necessary trace row is linear in \(B\) after the exact substitution \(A_2=A_0-BT_2\):
\[
 0=(4-m)M'+\frac{10a}{m}(1-m/9)M(\rho)
   -\frac{35}{12m^4}\left[(6-m)a_0+
                        m^2(6-5m/3)a_2\right]=:E_0+E_1B.     \tag{4}
\]

## Exact finite-degree projection, including zero linear fourth coefficients

At the terminal S and at a fourth S, use the \(S=0\) equation at its prescribed clock. Its constant and linear coefficients in \(B\) are
\[
  L_4 M^2-A_0 ML,\qquad T_2 ML-L^2.
\]
The second coefficient at any new S is nonzero: \(T_2 M-L\) has degree three and its exact three roots are the paid first S labels, and \(L\ne0\) at an S. The replay checks that the leading coefficient of that cubic is nonzero on the base guards.

For a fourth D put \(\alpha=Q_{\mathrm{aff}}(y)-1\), \(\beta=(JT_2-T_2)(y)\). Multiplying \(U=0\) by \(\alpha^2\) and substituting (1) gives the necessary \(B\)-row
\[
    0=L_4\alpha^2-A_0\alpha\beta+
                         B(T_2\alpha\beta-\beta^2).
\]
It remains necessary when \(\alpha=0\), even if \(\alpha=\beta=0\); there is no division by either. In this rank-zero case it is merely a vacuous necessary row, not a filtered candidate.

Let the terminal row be \(T_0+T_1B=0\) and fourth row \(Z_0+Z_1 B=0\). The genuine chart requires both scalar determinants \(E_0T_1-E_1T_0=0\) and \(Z_0T_1-Z_1T_0=0\). Their univariate numerators in \(u\) have constant GCD after stripping only factors of the nonzero base and role guards, in each of the three fourth choices and both unused Gaussian choices. The exact replay can certify a unit gcd at a degree-preserving split good place. It checks both polynomials have integral coefficients at the chosen place and that the first keeps its full nominal degree. Any monic characteristic-zero common divisor is then integral there by the monic/DVR Gauss lemma and preserves its positive degree under reduction, so coprime reductions rigorously certify a unit gcd over the quadratic field. Otherwise the replay uses the exact field gcd. No leading-coefficient fibre or exceptional branch is discarded. The two noncentral sign choices are conjugate under the automorphism of \(\mathbb Q(\sqrt{15})\); the check covers all algebraic extensions and all characteristic-zero coefficient fields in which the required Gaussian labels occur, not merely the rational numbers. The true weighted mirror preserves \(F=0\) and the singleton count, so it excludes three final S as well.

## Replay and scope

Run **SYMPY_GROUND_TYPES=flint python check_sss.py** with SymPy 1.14 and Python-FLINT 0.8; the calculation uses characteristic-zero polynomial arithmetic over \(\mathbb Q(\sqrt{15})\). The [Lean scalar companion](../../lean/RKCert/Research/SDIRKEightAllDirtyEightClockFZeroSSS.lean) states two affine-pair elimination identities and the trace cancellation; it passes Lean/Mathlib 4.36.0 (see the [audit transcript](lean-4.36.0-replay.txt)). The chronological, residue, and projection arguments are source proofs with exact replay, not an end-to-end Lean theorem. All other opening topologies in \(F=0\) and all \(F\ne0\) remain separate.
