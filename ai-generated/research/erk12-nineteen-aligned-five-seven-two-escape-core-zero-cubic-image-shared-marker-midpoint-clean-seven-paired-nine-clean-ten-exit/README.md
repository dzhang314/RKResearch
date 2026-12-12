# Midpoint marker: a clean tenth cannot follow the nonzero eighth/ninth pair

**Theorem.** In the actual real width-nineteen aligned full-spread two-escape multiclock six-quiet core with \(Bv=0,\lambda=\mu=0\), assume the nonzero shared affine terminal marker has its host at \(\eta=1/2\). If 7 and 9 are clean and the raw eighth shares a nonzero clock with 9 in the full-rank case, then physical 10 is not clean. This excludes only this status at the midpoint host. It does not cover a raw tenth or the other four fixed hosts. The unrestricted real ERK12 interval remains **19–20**. The certificate computes in characteristic zero and is not native Lean.

## 1. Reduce the original tenth row to two quadratic clock equations

Use the paired reconstruction of the [zero-advance proof](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-shared-marker-clean-seven-paired-nine-zero-W-exit/README.md#1-the-paired-original-ninth-row-forces-a-degree-eleven-scale). There \(t=c_3\), \(S=X_6=X_7\), \(r=X_8=X_9\), \(T(S)=3S^2-15S+20\), \(B_*=-3S^2+2Sr+11S-5r-10\). The grade-six \(D\) and two-component donor model \(E+V_8G\) are fit on the first five paid original columns, as in the [rigidity proof](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-shared-marker-clean-seven-clean-nine-rigidity/README.md). Here \(D,E,G\) are three-component columns in the equations for \(X^5,X^2V,W\). Write \(W_0(z,V)\) for the five-input base driver advance, and put
\[
 U(r)=-5r(r-1)(r-2)(r-S),\qquad
 \Delta=W_9-W_0(r,0).
\]
Both donors8 and9 have the same \(U(r)\) rebate, because the true input \((r-1)V\) minus its five-column interpolation is independent of \(V\). They are nevertheless distinct physical donor columns. In the third equation only, the clean ninth advance differs from the base donor value by \(\Delta\).

The [six-quiet core inventory](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image/README.md), using the [original reverse-placement theorem](../erk12-nineteen-aligned-five-seven-two-escape-six-dirty-marker-census/README.md#5-in-the-shared-marker-case-the-final-seven-physical-slots-are-clean), puts the only two clean host peers at physical 15 and 16. The [exact early-hull statement](../erk12-nineteen-aligned-five-seven-two-escape-six-dirty-marker-census/README.md#6-exact-early-hull-remainder-condition-for-the-shared-marker) explicitly makes the first twelve clean abscissae different from the host. In particular clean5, clean7, clean9, and the prospective clean10 are all nonhost. Thus their clean markers can be divided by the affine factor at their actual clocks; no clean host coincidence is being removed by polynomial cancellation.

At clean10 let \(\rho=\tau_8+\tau_9\), \(\sigma=V_8\tau_8\), where \(\tau_8,\tau_9\) are its actual two additional paid taps. After eliminating the original five paid columns, its three grade-six equations are
\[
 D+\rho E'+\sigma G'=0,\quad
 E'=E+\Delta(0,0,1)^\top,\quad
 G'=G-(\Delta/V_8)(0,0,1)^\top.
\]
This is an invertible change of the two additional unknowns because \(V_8\ne0\). The first component of \(G'\) is zero, and the second is \((r-S)(r-2)\ne0\). The actual driver is \(W_{10}=W_0(z,0)+\rho U(r)\), where \(z=X_{10}\). On a clean nonhost row, \(W_{10}=-2z P(tz)/(3P(2t))\), with \(P(Y)=D_5(Y)/(Y-\eta)\). The earlier clean5 forces \(P(2t)\ne0\), so the marker fixes \(\rho\) directly, without any grade-six pivot assumption. The second grade-six equation fixes \(\sigma\).

Use the first remaining equation, and the third multiplied by \(G'_1\) minus the second multiplied by \(G'_2\). If \((d,e)\) denote respectively \((D_0,E'_0)\) and \((D_2G'_1-D_1G'_2,E'_2G'_1-E'_1G'_2)\), each condition is exactly
\[
          (d\,U(r)-W_0(z,0)e)P(2t)-\frac23 ze P(tz)=0.
\]
The symbolic checker derives their rational coefficient pairs independently by inverting the five original paid inputs, reconstructing stages 8 and 9 with the true driver, and applying the two displayed combinations. It clears common denominators and removes a nonzero common factor in each pair. These factors use only \(r,z,r-1,r-2,r-S,S,T(S),B_*\), or the numerator of \(V_8\). None vanishes at the actual proposed fresh clean10. The normalized polynomial in \(z\) has degree at most five. At the distinct old clean values \(2,S,r\), the actual padded original row satisfies the same equations and the same true marker. Divide by the monic \((z-2)(z-S)(z-r)\) in the polynomial ring and keep its quotient. The remainder specializes to zero at an actual prefix, by the three old roots and its degree bound. The actual clean \(z\notin\{0,2,S,r\}\) must therefore satisfy the resulting pair \(Q_0(t,S,r,z)=Q_1(t,S,r,z)=0\), of \(z\)-degree at most two. No unsupported factor was deflated at a residue clock.

## 2. Two exact norm eliminations also impose the true Cauchy condition

Use the paired formula
\[
 W_9=-\frac{r^3 T(S)Z}{12SB_*},\qquad
 Z=r(r-2)(2r-5)-S T(r).
\]
The clean7 and clean9 marker equations give \(K=R_1=0\), with exact polynomial definitions
\[
 K=\frac{8P(tS)-S^2T(S)P(2t)}{S-2},\qquad
 R_1=\frac{[8SB_*P(tr)-r^2 T(S)ZP(2t)]/(r-2)-S B_*(S,S) K}{r-S}.
\]
Here \(B_*(S,S)\) means evaluate the second argument \(r\) at \(S\). The exact divisions follow by substitution; all three divided differences are nonzero on the actual prefix.

The first twelve rows have six distinct clean clocks. Write \(h\) for the reflected scalar variable, \(p_r=1-\eta\), \(\mathcal F(h)=F(1-h)\), \(\mathcal F_0=\mathcal F/(h-p_r)\), and take
\[
 \mathcal E_4(h)=(h-1)(h-1+2t)(h-1+tS)(h-1+tr).
\]
Let \(L(h)\) be the fixed scalar polynomial in the [early-hull Cauchy proof](../erk12-nineteen-aligned-five-seven-two-escape-six-dirty-marker-census/README.md#6-exact-early-hull-remainder-condition-for-the-shared-marker). Put \(H_i\) equal to the remainder of \(h^i h^2(h-p_r)L(h)\mathcal E_4(h)\) modulo \(\mathcal F_0(h)\), for \(i=0,1,2\). If the unknown reflected clean pair has hull \(h^2-u h+v\), the coefficients of \(h^3,h^4\) in \(H_2-uH_1+vH_0\) are zero. Denote the fraction-free Cramer values by \(D_c,N_c,M_c\): \(D_c u=N_c,\ D_c v=M_c\) (the replay checks them from the coefficients). In particular any actual clean10 clock satisfies
\[
       H(t,S,r,z) = D_c(1-tz)^2-N_c(1-tz)+M_c=0.
\]
This implication does not assume the Cauchy coefficient matrix is invertible: the fraction-free equations also hold when \(D_c=0\).

The exact replay makes two projections. Set \(A_1=\operatorname{Res}_z(Q_0,Q_1)\), \(A_2=\operatorname{Res}_z(Q_0,H)\), then \(B_i=\operatorname{Res}_r(R_1,A_i)\), \(J_i=\operatorname{Res}_S(K,B_i)\). Every actual finite \((t,S,r,z)\) gives \(J_1=J_2=0\), including cases where a leading coefficient vanishes: a common finite root makes the Sylvester determinant vanish before or after specialization. We do not infer an actual finite root from a resultant zero. For the midpoint \(P(Y)=132Y^4-264Y^3+168Y^2-36Y+2\); all projection and recovery arithmetic is over rational polynomials, with no need for bounds inferred from modular degree.

## 3. Exhaust the four exact scale factors

The exact rational polynomials \(J_1,J_2\) have degrees 633 and 502 and greatest common divisor of degree 272. The primitive irreducible factors have degrees and multiplicities \((4,12),(4,28),(8,6),(16,4)\). The replay exhausts their actual finite branches as follows.

| Exact scale factor | Exact specialized equations | Why no real original prefix remains |
|---|---|---|
| Degree four, multiplicity 12 | Factor is \(P(2t)\) up to scale | Nonzero actual clean5 marker has already made this a nonzero scalar. |
| Degree four, multiplicity 28 | Factor is the \(S^3\)-coefficient of \(K\). Over its quotient field the gcd of the **specialized** \(K,B_1,B_2\) in \(S\) is 1. | No common finite \(S\), regardless of the generic cubic degree loss. |
| Degree eight, multiplicity 6 | Over \(\mathbb Q[t]/(H_8)\) the exact \(K,B_1,B_2\) gcd is monic linear in \(S\). Its recovered \(\widehat S\) satisfies \(3\widehat S^2-15\widehat S+20=0\) *identically in that field*. | This quadratic has discriminant \(-15\) and has no real root. |
| Degree sixteen, multiplicity 4 | Over \(\mathbb Q[t]/(H_{16})\) the same gcd fixes \(S=\widehat S\). Its \(R_1\)-specialization has cubic coefficient exactly zero and quadratic coefficient nonzero. The specialized \(R_1,A_1,A_2\) gcd in \(r\) is 1. | No common finite \(r\); the true quadratic is used, not a residue-only degree drop. |

For the degree-eight and degree-sixteen entries the replay uses exact quotient operations, with inverses checked by Bézout modulo each fixed irreducible scale factor. These are identities holding for every field embedding, including literally real candidates. In exploratory reduction at 1697 the degree-eight factor produced 48 ordered apparent \((t,S,r,z)\) candidates; they are artifacts of reduction of the real guard \(T(S)>0\), not actual admissible tableaus. That census is not used to remove any factor or prove any exact degree. For the degree-sixteen piece, both the lower degree and the nonexistence of finite \(r\) are proved over the characteristic-zero quotient, independently of this reconnaissance.

This rules out an actual clean tenth in the stated real midpoint subchart only.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
