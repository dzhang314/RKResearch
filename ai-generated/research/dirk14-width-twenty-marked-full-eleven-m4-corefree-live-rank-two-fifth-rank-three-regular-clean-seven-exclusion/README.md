# M4-double live rank two: the regular seventh-predecessor clean is impossible

**Scoped theorem.** In the remaining real width-twenty order-fourteen M4-double live/core-free forward rank-two, \(C(2)\), \(f_5=3,\ U\not\subset F_5\) visible-fourth chart, keep the regular reflected factor \(L\) (constant, or affine with root not a root of \(P=D/(x-r)\), where \(r\) is the actual proper weighted clean clock). The proper clean cannot have exactly seven distinct retained dirty predecessors.

Together with the [regular five-to-seven restriction](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-two-fifth-rank-three-regular-clean-five-seven/README.md), this leaves only five or six such predecessors in every regular profile. Singular \(L\) at a root of \(P\), those two placements, and other rank cells are not excluded here. No unrestricted stage lower bound is asserted.

The new argument uses the actual proper-clean row itself, in addition to its actual grade-seven/eight column comparisons. A residue identity makes its marked-weight numerator divide a fixed quartic. For the seven-predecessor case it must be quadratic, and its two roots would have to share one fixed rational parameter. The exact resultant excludes this.

## 1. Actual clean-row quadrature and a fixed functional on the complementary quintic

By the regular census there are fifteen retained dirty labels, all distinct and base-live, no zero-base extras. At any dirty row the fixed numerical head is
\[
                                  g_i=P(c_i)/L(c_i)^2 .
\tag{1}
\]
All dirty predecessors of the proper clean are head-live by the true earlier column guard. Denote their distinct clocks by \(t_1,\ldots,t_7\), their monic hull by \(V_7\), and their taps in the actual projected causal row \(T=\pi AE\) at the proper clean by \(a_i\). No dirty predecessor is a root of \(P\) by (1) and nonzero head, nor a root of \(L\) by regularity. The literal origin tap in this same row is \(a_0\), and its actual diagonal is \(\delta\).

The full marked law \(T(g\mathcal P_3)\subset g\mathcal P_4\) makes this row annihilate the four full marked powers. The actual origin head and proper clean head are both zero. Thus
\[
                     \sum_{i=1}^7 a_i g_i t_i^k=0,\quad 0\le k\le3 .
\]
The distinct-node Vandermonde nullspace is spanned by the barycentric weights times quadratic-or-lower polynomials. In particular there is a polynomial \(S\in\mathcal P_2\) with \(a_i g_i=S(t_i)/V_7'(t_i)\). This is exactly the three-dimensional nullspace; it is not positivity of the taps.

At the actual proper clean, the full scalar primitive law is exact for \(\deg p\le6\), since its head is zero. Thus
\[
  a_0 p(0)+\delta p(r)+\sum_i a_i p(t_i)=Jp(r),\qquad
                         Jp(x)=\int_0^x p(t)\,dt,\quad\deg p\le6 .
\tag{2}
\]
A dirty predecessor sharing clock zero or \(r\) is still represented by its own earlier retained row in the sum. Equation (2) does not identify it with the clean tap.

For \(p=P\) the dirty sum is \(\sum_i S(t_i)L(t_i)^2/V_7'(t_i)=0\) by degree at most four and seven-node barycentric annihilation through degree five. For \(p=xP\) the same degree bound is at most five, again zero. Hence
\[
                   \delta=\frac{K_1(r)}{rP(r)},\qquad
                   a_0=\frac{JP(r)-\delta P(r)}{P(0)},
                         \qquad K_1=J(xP).
\tag{3}
\]
The first equality agrees with the actual column diagonal read in the preceding proof. All relevant endpoint quantities \(rP(r),P(0)\) are nonzero; exact quotient-ring guards are included in the replay.

Define the fixed scalar functional on degree-at-most-six polynomials
\[
                  \mathcal I(p)=Jp(r)-a_0p(0)-\delta p(r).
\tag{4}
\]
It annihilates \(P\mathcal P_1\) by (3). Thus it factors through the remainder modulo the degree-five \(P\) in that degree range. The five proper roots \(\zeta_j\) of \(P\) are distinct. There are fixed weights \(w_j\) realizing \(\mathcal I(p)=\sum_{j=1}^5w_j p(\zeta_j)\) for every such \(p\), by ordinary interpolation of its polynomial remainder.

Put
\[
               W(x)=\mathcal I_t\left(\frac{P(t)-P(x)}{t-x}\right).
\tag{5}
\]
Here \(\mathcal I_t\) acts on the \(t\)-polynomial, with \(x\) a parameter. The difference quotient is a genuine polynomial, degree at most four in each argument. Thus \(W\in\mathcal P_4\), and at a root \(\zeta_j\) of \(P\) its value is \(W(\zeta_j)=w_jP'(\zeta_j)\): its quotient vanishes at each other complementary root and is \(P'(\zeta_j)\) at that root.

## 2. Residue comparison with the actual dirty row

For every \(p\in\mathcal P_6\), the ordinary rational function
\[
                            \frac{S(x)L(x)^2 p(x)}{P(x)V_7(x)}
\]
has degree of numerator at most ten and denominator twelve, and hence no \(x^{-1}\) term at infinity. Its possible simple finite poles are the five distinct roots \(\zeta_j\) of \(P\) and seven distinct roots \(t_i\) of \(V_7\), disjoint by the head-live assertion. Summing its simple partial fraction coefficients gives
\[
 \sum_{i=1}^7 \frac{S(t_i)L(t_i)^2p(t_i)}{P(t_i)V_7'(t_i)}
          =-\sum_{j=1}^5
          \frac{S(\zeta_j)L(\zeta_j)^2p(\zeta_j)}{P'(\zeta_j)V_7(\zeta_j)}.
\tag{6}
\]
This is an elementary polynomial partial fraction identity; no contour or positivity premise is used. In view of (1) and the exact weights of §1, the left side is precisely the actual dirty part \(\sum a_i p(t_i)\). By (2), (4) and the fixed remainder representation it equals \(\sum_j w_jp(\zeta_j)\).

Use (6) on the five independent degree-four Lagrange polynomials of the fixed roots. With (5) it gives, at each such root,
\[
                     S(\zeta_j)L(\zeta_j)^2+W(\zeta_j)V_7(\zeta_j)=0 .
\]
Equivalently,
\[
                              S L^2+WV_7\equiv0\pmod P .
\tag{7}
\]
This comparison uses the exact scalar primitive budget six and the original nonzero base/head of every selected dirty, including a numeric-zero dirty predecessor if present.

## 3. Three polynomial factors with a fixed quartic numerator

The preceding regular clean result gives the actual grade-six vector \(v\) with scalar \(xP\) and genuine pure correction, supported at the actual proper clean and terminal, with amplitudes \(rP(r),P(1)\). Write \(K_2=J K_1,S_0=L_6+L_7\), and the actual scalar-line coefficient from its second physical primitive at that clean as
\[
                           a=\frac{K_2(r)-K_1(r)^2/[rP(r)]}{S_0(r)},
                          \qquad H=K_2-aS_0 .
\]
The original physical projected vectors \(\pi Av,\pi A^2v\) vanish at all seven earlier retained dirty rows. Their true full primitive laws, with quartic/quintic head powers as paid there, give two polynomials with the actual predecessor hull as factor:
\[
          L^2K_1+P Q_4=V_7 A_2,\qquad L^2H+P Q_5=V_7 B_3 ,
                     \quad \deg A_2\le2,\ \deg B_3\le3 .
\tag{8}
\]
The degrees on the left are at most nine and ten (respectively \(\deg Q_4\le4,\deg Q_5\le5\)). The scalar line \(a\) is already the specific value from the actual diagonal square, not an unspecified higher-grade scalar. The factorizations follow by ordinary evaluation at each of the seven actual distinct dirty labels.

Now multiply (7) by \(A_2\) and reduce modulo \(P\) using the first of (8). Since \(L\) is coprime to \(P\) in the regular profile, cancel \(L^2\). It gives \(S A_2+W K_1\equiv0\pmod P\). Its scalar product \(S A_2\) has degree at most four, hence is the exact degree-at-most-four remainder
\[
                        S A_2=Z,\qquad Z=-\operatorname{rem}_P(WK_1).
\tag{9}
\]
Similarly the second of (8) gives \(S B_3+W H\equiv0\pmod P\). Since its product degree is at most five, for some scalar \(\gamma\)
\[
                        S B_3=B+\gamma P,\qquad
                                  B=-\operatorname{rem}_P(WH).
\tag{10}
\]
The polynomials \(Z,B\) are fixed once the actual proper clean root \(r\) is fixed, through the explicit \(P,K_1,H,W\) of §§1–2. They do not depend on the seven dirty labels, unknown taps, or the regular factor \(L\) after cancellation.

The exact arithmetic below proves for every actual proper \(r\):
* \(Z\) has degree four, is squarefree, and is coprime to \(P\).
* The polynomial \(\mathcal R(y)=\operatorname{Res}_x(Z(x),B(x)+yP(x))\) has degree four and is squarefree in \(y\).

By (9), \(\deg S=\deg A_2=2\): their upper degrees are both two and their product is a genuine quartic. The quadratic \(S\) divides \(Z\), so it has two distinct complex roots. It also divides \(B+\gamma P\) by (10). Both these roots have nonzero \(P\)-value by coprimality. Thus in the product formula for \(\mathcal R(y)\) over the four distinct roots of \(Z\), at least two independent linear factors in \(y\) vanish at the same \(\gamma\). This would give a repeated root of \(\mathcal R\), contrary to its squarefreeness. No real seven-predecessor tableau can satisfy the actual row and both actual primitive comparisons.

## 4. Exact role arithmetic and lift

The replay constructs all fixed polynomials as rational coefficients in \(\mathbb Q[r]/(D(r))\). In particular symbolic division of \(D(x)\) by \(x-r\) has remainder \(D(r)\); it vanishes at the actual proper role. For \(W\) it uses the genuine difference quotient (5), and (3)–(4) with ordinary rational integral or symbolic integration. The needed scalar denominator inverses are checked by exact gcd against \(D(r)\).

At the two split primes \(1237,1361\), all symbolic rational coefficient denominators are invertible before specialization. The polynomial \(D(r)\) has full leading degree six and splits into six distinct roots at each prime. For each of these roots the reduction of \(P\) has degree five, that of \(Z\) has degree four, and their gcd, plus the gcd of \(Z\) with its derivative, is one. Compute the resultant polynomial in \(y\) by its at-most-four degree and five distinct **nonzero** values \(y=1,\ldots,5\), so every actual second argument \(B+yP\) has the full degree five. One mode uses exact field resultants and the other an independent modular Sylvester determinant elimination. In either mode interpolation gives degree four and gcd one with its derivative. The products over the six split roots of the leading coefficient of \(Z\), its derivative resultant, its resultant with \(P\), and the derivative resultant of \(\mathcal R\) are:
\[
       (415,295,911,1070)\pmod{1237},\qquad
                    (1053,357,1255,1309)\pmod{1361}.
\]
Every product is nonzero. Since all the determinant/resultant expressions commute with specialization when their leading degrees and denominators are preserved (as verified), these are exact nonzero norm certificates in the split reduction of \(\mathbb Q[r]/D\). In particular an element that is nonzero at all six split roots is invertible in the corresponding mod-prime quotient; its multiplication determinant is a nonzero reduction of the rational quotient multiplication determinant. It is therefore invertible over \(\mathbb Q[r]/D\), and its value cannot vanish at any characteristic-zero root of \(D\). This lifts the stated guards and squarefree resultant to every actual proper real role, without trusting floating roots or requiring irreducibility of \(D\).

Combining §§1–3 with this exact verification excludes seven dirty predecessors in the stipulated regular profile. The remaining five and six cases are not claimed.

## Replay

The actual degree-six quadrature, residue formula and fixed factor constraints are mathematical deductions. The two modes check the rational coefficient constructions and independent finite resultants for every split role, with full degrees and denominator guards. The preceding grade/diagonal/terminal profile manifest is checked by the shared verifier. No Lean-native whole-tableau or unrestricted bound increase is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
