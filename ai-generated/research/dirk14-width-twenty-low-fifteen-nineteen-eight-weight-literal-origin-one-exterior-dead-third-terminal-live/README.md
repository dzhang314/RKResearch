# Calibration of the terminal live row before a dead third debut

In the normalized real width-twenty DIRK14 seven-pair chart of ranks \((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\), assume eight ordinary nonzero weights, a weighted literal first class, and one ordinarily weighted exterior singleton. Suppose the third proper retained debut has zero sixth head and the second proper debut is physical stage \(8\).

The last two live ghost tap polynomials and the trimmed output weight at stage \(8\) are determined by the first three proper clocks. There are two separate necessary restrictions on the ordinary grid parameter: a nonzero norm of degree at most \(720\) when stage \(7\) is a ghost, and the union of two nonzero norm loci of degrees at most \(540,435\) when stage \(7\) is the first live proper raw. Neither restriction is asserted to exclude its branch. The unrestricted real DIRK14 stage bounds are unchanged.

## 1. A calibrated difference of the two actual ghost rows

The [calibrated head theorem](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-dead-third-calibrated/README.md) pays the actual dead weighted stage \(9\) at proper clock \(r\ne0\), with zero diagonal and a genuine order-seven width-eight trim after division by \(r\). Its output \(\boldsymbol\beta^{\mathsf T}\) is the original normalized row \(9\) with its zero last entry removed. The three non-ghost clocks in that trim are \(0,a,b\), where \(a,b,1\) are the first two live proper clocks and the dead third proper clock in these units. Write \(B\coloneqq\beta_8\), nonzero by the [physical second-tap theorem](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-dead-third-second-tap/README.md). The genuine first adjoint row \(D_1'\) is zero on the whole trim; its terminal column gives \(\delta_b\coloneqq A_{88}=1-b\).

Use the previously paid \(G=x(x-a)(x-b)\), \(J_s f=\int_0^s f(x)\,dx\), \(n_i=J_1(x^iG)\), and the quadratic \(R\) of the two-moment kernel. Scale the sixth head so that \(h_a=J_a(GR)\), \(h_b=J_b(GR)\); both are nonzero. Write \(z\coloneqq h_b/h_a\). The actual ghost taps of the two live rows have the forms \(\beta_i Q_a(c_i),\beta_i Q_b(c_i)\) on all five physical ghost axes. The polynomials have degree at most two by \(AF_4\subset F_5\) and the genuine ghost flag, with uniqueness since \(\alpha\) has at least four support clocks. The actual \(C(5)\) rows and the trimmed output on \(G,xG\) give \(\bigl(J_1(GQ_s),J_1(xGQ_s)\bigr)=\bigl(J_sG,J_s(xG)\bigr)\) for \(s=a,b\). Their right-hand determinant is \(a^3b^3(a-b)^3/120\ne0\).

The leading quadratic-coefficient pair of \(Q_a,Q_b\) belongs to the line \((h_a,h_b)\), even if both quadratic coefficients happen to be zero. Indeed choose an actual vector in \(F_5=\ker(\alpha,\alpha C)\) on which \(\alpha C^2\ne0\). Its \(A\)-advance lies in \(F_6\); at the two proper raws this is the head line. Thus the following difference is affine and nonzero by the independent moment rows:
\begin{equation}
                         L(x)\coloneqq Q_b(x)-zQ_a(x).
\tag{1}
\end{equation}
The same head combination kills the \(F_6\) scalar discrepancy on the degree-five input \((G^2)'\), whose values at \(0,a,b\) and primitives at \(a,b\) are all zero. The combined actual ghost tap applied to that input is zero. The corresponding ordinary scalar output integrates \(L(G^2)'\) (degree at most six) and has no non-ghost contribution. Thus \(J_1(L(G^2)')=0\). A nonzero constant \(L\) would give a nonzero multiple of \(G(1)^2\), so \(L\) has degree one. Integration by parts gives
\begin{equation}
  d_*\coloneqq 1-\frac{J_1(G^2)}{G(1)^2},\qquad
  L(x)\coloneqq\frac{\nu}{h_a}(x-d_*),\qquad
  \nu\coloneqq-\frac{a^3b^3(a-1)^2(a-b)^3(b-1)^2}{720}.
\tag{2}
\end{equation}
Here \(1-d_*>0\) follows from the square integral. The scalar \(d_*\) is **not** asserted to be a clock of any ghost or other actual stage. To verify the scale in (2), the two exact moment differences of \(h_aQ_b-h_bQ_a\) are \(\nu(n_{i+1}-d_* n_i)\), \(i=0,1\), by the coefficient identities in the replay. They cannot both be zero by independence of the two live moment rows and \(h_a,h_b\ne0\). This verifies the scale without assuming either individual moment nonzero in every case.

## 2. The terminal pivot is nonzero

Set \(P(x)\coloneqq x(x-a)\). The live row at \(a\) has no tap into the later raw at \(b\); at \(b\) the normalized diagonal is \(1-b\). Applying \(C(5)\) to \(P\) and using exact output moments gives
\begin{align}
 BQ_a(b)&=\frac{J_1(Q_aP)-J_aP}{P(b)},\tag{3}\\
 (1-b)-BQ_b(b)&=\frac{J_bP-J_1(Q_bP)}{P(b)}.\tag{4}
\end{align}
Here \(P(b)=b(b-a)\ne0\), and no old tap into \(a\) has been set to zero; its input \(P(a)\) is zero.

Suppose \(L(b)=0\). Then \(d_*=b\), and \(h_aL=\nu(x-b)\). Define \(E(a,b)\coloneqq210[(1-b)G(1)^2-J_1(G^2)]\), which vanishes by this equality. Let
\begin{equation}
 M\coloneqq h_a[J_bP-(1-b)P(b)]-h_bJ_aP,\qquad
 g_i\coloneqq h_aJ_b(x^iG)-h_bJ_a(x^iG)\quad(i=0,1).
\tag{5}
\end{equation}
Subtracting (3) from (4) in the head ratio gives \(M=\nu n_0\), and the two ghost moment differences give \(g_i=\nu(n_{i+1}-b n_i)\). Thus each of \((n_{i+1}-b n_i)M-n_0g_i\) is zero. For the corresponding integer polynomials \(C_i\), multiply by \(108864000/[a^3b(a-b)]\); its denominator is earned and divides the numerator polynomial exactly.

The two exact resultants \(\operatorname{Res}_b(C_i,E)\) have the forms
\begin{equation}
 \begin{split}
 12700800(a-1)^8(7a^2-7a+2)^2 A_7(a) C_{13}(a),\\
 2667168000(a-1)^{10}(7a^2-7a+2)^2 B_7(a) C_{13}(a),
 \end{split}
\tag{6}
\end{equation}
with the coefficients given in [the replay](replay.py). The degree-seven factors \(A_7,B_7\) are coprime, \(a\ne1\), and the quadratic is strictly positive over the reals. Thus \(C_{13}(a)=0\). It is irreducible by its degree-preserving irreducible reduction modulo \(41\). Modulo \(19\) it has the simple root \(3\). Lift this root \(19\)-adically and transport the place to the field of the actual \(a\) by irreducibility, then extend it to the field of the actual clocks, parameter, and tableau coefficients. No order-preserving map or real rearrangement is presumed.

At that place \(E(\bar a,b)\) still has degree three with unit leading coefficient, so \(b\) is integral. The reduced gcd of \(E,C_0,C_1\) is \(b-2\). The two polynomial hull-parameter equalities at \(r,ar,br\) reduce to polynomials in \(r\) with gcd exactly \(r\) at \((\bar a,\bar b)=(3,2)\). As in the [earlier precise place argument](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-dead-third-calibrated/README.md#3-excluding-the-stage-7-zero-pivot), the [projective theorem at \(19\)](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-projective-nineteen-complete/README.md) first excludes nonintegral \(\theta\) at this chosen place, making \(r\) integral by the \(19\)-unit leading hull coefficient. Its reduction must be zero, forcing \(\bar\theta=8/7=12\) since \(J_6(0)=7\) is a unit. This prime-field residue is also excluded. Hence \(L(b)\ne0\).

## 3. The two terminal rows now determine the mask polynomials

Subtract the live equations (3), (4) to obtain
\begin{equation}
        B=\frac{1-b+[J_1(LP)-J_bP+zJ_aP]/P(b)}{L(b)} .
\tag{7}
\end{equation}
This representation does not use the other live output weight or the clock of an interposed ghost.

Let \(Q_a^0\) be the unique polynomial divisible by \(x-1\), of degree at most two, with the two \(G,xG\) moments of \(J_a\). Its \(2\times2\) moment determinant is \(R(1)\ne0\), already paid on the proper triple. Every \(Q_a\) with these moments is \(Q_a^0+\lambda R\), since the kernel is one-dimensional. Write
\begin{equation}
 \boldsymbol\rho^{\mathsf T}\coloneqq
   \boldsymbol\beta^{\mathsf T}(I-C)A
             -\tfrac12\boldsymbol\beta^{\mathsf T}(I-C)^2 ,
 \qquad C_b\coloneqq B R(b)-\frac{J_1(RP)}{P(b)} .
\tag{8}
\end{equation}
As a true order-seven second adjoint, \(\boldsymbol\rho\) annihilates \(E_4\). Its ghost restriction is \(\eta\beta_i R(c_i)\) for a scalar \(\eta\), by the ghost flag and its two moment tests on \(G,xG\). Testing \(P\) gives \(\rho_b=\eta C_b\). The actual last column gives \(\rho_b=B(1-b)^2/2\ne0\). Thus \(C_b\ne0\) as well as \(\eta\ne0\): this is an earned normalization, not an assumption of full rank of the width-eight \(E_4\). Equation (3) now fixes \(\lambda\):
\begin{equation}
 \lambda=\frac{[J_1(Q_a^0P)-J_aP]/P(b)-B Q_a^0(b)}{C_b},\qquad
 \eta=\frac{B(1-b)^2}{2C_b},\qquad Q_b= z Q_a+L .
\tag{9}
\end{equation}
In particular the only inversions in this calibration are earned on the original proper clocks, plus the two explicit nonzero coefficients \(L(b),C_b\).

## 4. Two separate actual column-seven restrictions

**Stage \(7\) is a ghost.** Write its clock \(d\). It is active: if \(\beta_7=0\), the genuine flag would have four active ghost entries at distinct clocks, making \(F_3\) the seventh axis alone, contrary to the nonzero cubic defect at the first earlier nonzero clock. Thus the earlier live row at \(a\) cannot read its axis and \(Q_a(d)=0\). The only later retained receiver is stage \(8\), with physical tap \(A_{8,7}=\beta_7 Q_b(d)\). In column \(7\), \(D_1'=0\) gives \(\delta_d=1-d-BQ_b(d)\). The actual second adjoint row in that column is
\[
 \rho_7=\beta_7\bigl[(1-d)\delta_d-\tfrac12(1-d)^2
                                       +(1-b)B Q_b(d)\bigr].
\]
Substituting \(\delta_d\) and using the ghost profile of \(\boldsymbol\rho\) and \(Q_b(d)=L(d)\) yields
\begin{equation}
 \eta R(d)-\tfrac12(1-d)^2-(d-b)B L(d)=0 .
\tag{10}
\end{equation}
The sign \(d-b\) is from \((1-b)-(1-d)\), not a relation of numerical order between the two clocks. Thus \(Q_a\) and the quadratic on the left of (10) share an actual root. The homogeneous two-quadratic resultant is zero, including degree drops. Its rational numerator, up to a nonzero scalar, is
\[
                   a^6b^2(a-b)^2\,P_{12}(a,b)^2,
\]
where \(P_{12}\) is given by its exact monomials in [factors.json](factors.json). Hence \(P_{12}(a,b)=0\).

**Stage \(7\) is the first live raw.** Now \(a\) is its clock, \(A_0\coloneqq\beta_7\), and the only later tap into it is \(\tau\coloneqq A_{8,7}\). For \(P_0=x(x-b)\), put
\begin{equation}
 e_1\coloneqq\frac{J_aP_0-J_1(Q_aP_0)}{P_0(a)},\qquad
 e_2\coloneqq\frac{J_bP_0-J_1(Q_bP_0)}{P_0(a)} .
\tag{11}
\end{equation}
The two true \(C(5)\) rows give \(\delta_a=A_0 Q_a(a)+e_1\) and \(\tau=A_0 Q_b(a)+e_2\). In the same physical column \(7\), \(D_1'=0\) is \(A_0\delta_a+B\tau=A_0(1-a)\). Hence
\begin{equation}
  Q_a(a)A_0^2+[e_1+BQ_b(a)-(1-a)]A_0+B e_2=0 .
\tag{12}
\end{equation}
Using \(D_1'\), the actual second adjoint value is \(A_0(1-a)^2/2-(b-a)B\tau\). Testing the \(E_4\) annihilator on \(P_0\) gives the same value as \(\eta[A_0 R(a)-J_1(RP_0)/P_0(a)]\). Define
\begin{equation}
 K\coloneqq (1-a)^2/2-(b-a)B Q_b(a)-\eta R(a),\qquad
 T\coloneqq(b-a)B e_2-\eta J_1(RP_0)/P_0(a).
\tag{13}
\end{equation}
Thus \(K A_0=T\). Multiply (12) by \(K^2\) and substitute the product \(K A_0\), with no assertion that \(K\ne0\). The resulting rational expression has numerator, up to a nonzero scalar,
\[
            (a-1)^4(b-1)^3\,N_B(a,b)\,P_9(a,b)^2 P_{15}(a,b),
\]
where \(N_B\) is the numerator of (7) after removing \((a-1)^2(b-1)\) and scalar content. This factor is nonzero by \(B\ne0\) and the earned denominators. The two remaining polynomial factors are in [factors.json](factors.json), with \(P_{15}\) symmetric in \(a,b\). Thus \(P_9(a,b)P_{15}(a,b)=0\), still including \(K=0\).

For each polynomial, homogenize by the corresponding total degree in the original three proper clocks \(u=ra,v=rb,r\), as in the earlier norm. The replay verifies coordinate exponent bounds \((7,6,11),(4,6,8),(8,8,13)\) for \(P_{12},P_9,P_{15}\). In the first two norms use all 210 ordered roles; in the symmetric last factor use 105 roles unordered in the first two entries. Since only one root grows at infinity, the norm caps are respectively \(30(7+6+11)=720,\ 30(4+6+8)=540,\ 30\cdot8+15\cdot13=435\). All are nonzero: at \(\theta=0\) modulo \(397\), \(W_\theta\) is irreducible of degree seven, with seven distinct nonzero split roots and a unit leading coefficient. Exact homogeneous evaluations of all applicable roles give nonzero norm values \(23,33,11\), respectively. These are necessary finite restrictions, not an exclusion by a single good specialization.

## Replay

Both exact modes check the small pivot resultants and local obstructions, the normalized ordinary and adjoint algebra, the two primitive numerator factorizations, and the good norm witnesses. They do not enumerate roots of any of the characteristic-zero norms.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
