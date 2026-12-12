# Complete exclusion of the unshared affine fixed-cubic multiclock core

**Theorem.** No real strict nineteen-stage ordinary order-twelve tableau in the aligned full-spread two-escape multiclock core has \(\lambda=\mu=0\) and \(Bv=hP_1(c)\ne0\) with a genuinely affine \(P_1\) whose root is not a root of \(G_3\). This completes the [unshared affine inlet reduction](../erk12-nineteen-aligned-five-seven-two-escape-core-fixed-cubic-affine-unshared-inlet/README.md). Together with the [constant](../erk12-nineteen-aligned-five-seven-two-escape-core-fixed-cubic-constant-complete/README.md) and [shared affine](../erk12-nineteen-aligned-five-seven-two-escape-core-fixed-cubic-shared-affine-complete/README.md) exits, it excludes the **entire fixed-cubic multiclock \(\lambda=\mu=0,\ Bv\ne0\) branch**. Cases with \(Bv=0\), nonzero complementary coefficients, or other width-nineteen flags are outside this theorem. Unrestricted real ERK12 remains **19–20**. This is an actual-coordinate proof with exact arithmetic, not a native Lean certificate.

The proof uses two grade-six rows with fixed polynomial values on the six old donors and their next two receivers. This removes the moving inlet parameter from every final obstruction. All physical statements refer to the actual shear-normalized tableau proved admissible in the inlet reduction; no comparison deletion is used to manufacture a shorter order-twelve tableau.

## 1. Two original grade-six tests and their only new donor mismatch

Write \(\beta=b(I-C)\), and use reflected variable \(X\) for numeric evaluations at \(1-c_i\). The first six retained positions in reverse order are literal18–13, with five distinct active clocks \(t,u,p,a,b\) and a quiet score at \(p\). Literal12 is retained. The only unused nonterminal quiet score is the other fixed clock \(q\); the literal origin cannot occur at 12 or 11. The preceding theorem gives the complete paid data
\[
 \frac{\beta_i}{h_i}=\frac{X_i\ell(X_i)}{P(X_i)}\quad(h_i\ne0),\qquad
 VA=(I-C-pI)\bigl[\beta (I-C)(I-C-pI)/4+hQ(I-C)\bigr],
\]
where \(\ell,Q\) are affine, \(P=X^3-IX^2+JX-R\) has three fixed roots, and the affine root of \(\ell\) is not a root of \(P\). At active sites the denominator never vanishes, even if the ordinary weight is zero. Put
\[
 \mathcal R=X^2(X-p)\ell+4PQ,\qquad K=[X^4]\mathcal R,\qquad
 M=(X-a)(X-b),\qquad T_5=(X-p)\mathcal R/K .
\]
Here \(K\ne0,\ \mathcal R=K(X-t)(X-u)M\), and \(M\) is fixed independently of the moving \(t,u\).

For the first test set
\[
 \begin{split}
 A_*&=-(X-p)\operatorname{rem}_P(X^2(X-p))
       =-(X-p)((I-p)X^2-JX+R),\\
 C_*&=KX^3-X(X-p)(4Q+\ell),\\
 g&=\beta A_*(I-C)+h C_*(I-C),\qquad f=h(I-C)^3,\\
 B_1(X)&=\frac1X\int_0^X s A_*(s)\,ds,\qquad
 D_1=(K f-g)A+\beta B_1(I-C).
 \end{split}
\]
The displayed polynomial quotient in \(B_1\) has its polynomial meaning at zero. The leading coefficient of \(4Q+\ell\) is exactly \(K\), so \(C_*\) has degree at most two and \(g\) is genuinely grade four. The row \(f\) is pure grade five. The scalar model of \(g\) is \(X A_*(X)\), so \(D_1\) is pure grade six. It is zero at the literal terminal because every right advance is zero there and \(\beta_{19}=0\).

The exact input identity, evaluated at the original coordinates, is
\[
 K f-g=4(VA)(I-C)+(I-C-pI)\big[h(I-C)\ell(I-C)-\beta P(I-C)\big].
\]
At any active stage the term in brackets vanishes by the true ratio. At the old quiet \(p\) the second term also vanishes, and \(VA\) is zero on all six old places. Thus \(Kf-g\) is zero on those six donors and at the literal terminal. In particular \(D_1\) reads exactly \(\beta B_1\) at the old six and at literal12. On literal11 the only possible extra term in \(D_1\) is the actual tap to 12 times the read of \(Kf-g\) there. If the clock of 12 is \(x\), and \(k=(VA^2)_{11}=(VA)_{12}A_{12,11}\), then this contribution is \(\delta_1 k\), with
\[
 \delta_1=
 \begin{cases}
     4x & \text{if 12 is active},\\[2pt]
     -4 A_*(q)/[q(q-p)^2] & \text{if 12 is the quiet score at }q.
 \end{cases}
\]
In the second line \((K f-g)_{12}=-\beta_{12}A_*(q)\), while \((VA)_{12}=\beta_{12}q(q-p)^2/4\ne0\). This derivation uses only original stage reads; no normalization by an unknown tap is made.

For the second test use the true accessory formula
\[
 VA^2=\beta\phi(I-C)+hT_3(I-C)+\eta\sigma,\quad
 \phi(X)=X^2(6X^2-15pX+10p^2)/120,\qquad
 \eta=-\frac{p^2}{10t(p-2u)}\ne0 ,
\]
with \(T_3\) of degree at most three. The scalar primitive gives
\[
 B_2(X)=-\frac1X\int_0^X s\phi(s)\,ds
       =-X^5/120+pX^4/40-p^2X^3/48,\qquad
 D_2=VA^3+\beta B_2(I-C).
\]
This too is pure grade six and terminal-zero. Since \(VA\) is zero up to physical13 in reverse, \(VA^2\) is zero up to physical12. Consequently \(VA^3\) is still zero on physical11, by strictness. Thus \(D_2\) reads \(\beta B_2\) everywhere under comparison and has \(\delta_2=0\) in the preceding mismatch convention. These two \(B_i\) are fixed polynomials, independent of \(t,u\) and of the affine multiplier scale.

## 2. Calibration by the five old active clocks

The true terminal-zero grade-six room is \(W+W(I-C)=hP_4^{\rm space}+\sigma P_1^{\rm space}\), by the [terminal dimension argument](../erk12-nineteen-aligned-five-seven-two-escape-core-fixed-cubic-honest-shared-second-transport-raw-eleven/README.md#1-the-terminal-zero-adjoint-room). For either test use \(B=B_i,\ D=D_i\) and write \(D=hH+\sigma L\) with \(H\) degree at most four and \(L\) affine. The actual quiet \(p\)-read fixes \(L(p)/\eta=-b_0\), where \(b_0=B(p)/\phi(p)\): at that site \(VA^2=0\), \(h=0\), and \(\phi(p)\ne0\).

Let \(Q_B\) be the quadratic interpolating
\[
                  \frac{B(z)-b_0\phi(z)}{z(z-p)^2}
                  \quad\text{at the three roots }z\text{ of }P .
\]
Let \(\Lambda_2\) interpolate \(\phi(z)/[z(z-p)]\) at the same roots. Both are fixed. For \(F=B-b_0\phi\), let \(I_F\) be interpolation of \(X\ell F/P\) at the five old active clocks. Then the polynomial \(P I_F-X\ell F\) is divisible by \(T_5\) and has degree at most seven. At denominator root \(z\) its quotient is \(-K F(z)/[z(z-p)^2]\) because \(\mathcal R(z)=z^2(z-p)\ell(z)\), with \(\ell(z)\ne0\). Hence its quotient is \(-K Q_B\). The same proof with \(F=(X-p)\phi\) gives the quotient \(-K\Lambda_2\). No actual moving clock is reduced while performing this calculation.

For any new read \(X=x\), set \(U=L(x)/\eta\) and define
\[
          T_B(x,U)=Q_B(x)+\frac{U+b_0}{x-p}\Lambda_2(x).
\]
Let \(k_i=(VA^2)_i\), and \(r_i=(D)_i-\beta_iB(x)\) denote the extra read for the chosen test at that site (zero except the first test at physical11). At a new active site the necessary equation is
\[
              \frac{K T_5(x)}{P(x)}T_B(x,U)
                       +\frac{r_i-k_i U}{h_i}=0 .
\]
Indeed \(D=hH+\sigma L\) and the formula for \(VA^2\) show that the function on the old five readouts to be interpolated is \(H-T_3 L/\eta\), of degree at most four. The just-computed two quotients give the difference between the active read and this interpolation. At a quiet living read its direct counterpart is
\[
                    \beta_i[B(x)+\phi(x)U]+r_i-k_i U=0.
\]
For any new active clock \(K T_5(x)/P(x)\ne0\), since its label differs from all of \(t,u,p,a,b\) and \(P(x)\ne0\). The identities allow arbitrary actual signed amplitudes.

## 3. Raw physical11

The only unretained living site is the literal terminal, so a nonretained 11 is quiet raw. The inlet proof already excludes quiet12 if 11 is raw. For active12, the corresponding raw11 clock matches \(x\), and \(k=(VA^2)_{11}\ne0\) by the nonzero tap proved there. Since \(h_{11}=\beta_{11}=0\), the first test at raw11 is \(\delta_1 k=k U\), so \(U=4x\); here its affine multiplier is at the same clock \(x\) as 12. The first test at active12, with \(k_{12}=r_{12}=0\), therefore gives a second fixed cubic equation
\[
                   (4X+b_0)\Lambda_2(X)+(X-p)Q_{B_1}(X)=0 .
\]
At split 787 this and the inlet raw matching cubic have unit cubic leaders and constant gcd on every one of the twenty fixtures (resultant product 119). This proves they have no common characteristic-zero root. In particular no solution for the moving inlet parameter needs to be selected or excluded.

## 4. Retained physical11 at a different clock

By the inlet transport \((VA)\mathcal D=0\), the tap \(A_{12,11}\) is zero whenever 11 and 12 have different clocks. Thus both new sites have \(k_i=r_i=0\) in the two tests. If both are active, all \(Q_{B_i}+(\nu_i/\eta)\Lambda_2\), where \(\nu_i\) is the slope of \(L\), would vanish at two different values. They would be multiples of the same degree-two polynomial. This forces \(\{\Lambda_2,Q_{B_1},Q_{B_2}\}\) to span at most a plane, whereas the exact fixed coefficient determinant is nonzero at all twenty tuples (product 219).

If exactly one site is quiet, it must be at \(q\) and it gives \(U_q=-B(q)/\phi(q)\). This fixes each \(\nu_i/\eta=(U_q+b_{0,i})/(q-p)\). The two adjusted quadratics then have constant gcd, with both quadratic leaders units (resultant product 397). In particular a prospective characteristic-zero common root is integral at an extension of the given place before taking its residue, so it cannot avoid the exact residue gcd. Both sites cannot be distinct quiet sites because only \(q\) remains.

## 5. Retained physical11 at the same clock

The statuses at a common clock must be one active and one quiet, hence the clock is \(q\). The only unknown advance term is \(k=(VA^2)_{11}\), possibly zero, and each test has \(r_{11}=\delta_i k\). Consider the two actual physical orders.

* **Quiet12, active11.** Quiet12 first gives \(U_i=-B_i(q)/\phi(q)\). The active equation at 11 then reads \(T_{B_i}(q,U_i)+z(\delta_i-U_i)=0\), where \(z=k P(q)/(h_{11}K T_5(q))\) is the same actual variable for both tests. Here \(\delta_1=-4 A_*(q)/[q(q-p)^2]\), \(\delta_2=0\). The fixed affine consistency determinant formed from these two equations is nonzero on all fixtures (product 1).
* **Active12, quiet11.** Active12 first gives \(T_{B_i}(q,U_i)=0\); the fixed \(\Lambda_2(q)\) is a unit at the given place, so \(U_i=-b_{0,i}-(q-p)Q_{B_i}(q)/\Lambda_2(q)\). The quiet equation at 11 is \(B_i(q)+\phi(q)U_i+z(\delta_i-U_i)=0\), with common actual \(z=k/\beta_{11}\). Here \(\delta_1=4q,\ d_2=0\). Its two affine equations again have nonzero consistency determinant at each fixture (product 382).

In both orders the nonzero determinant rules out any \(z\); it is not assumed integral. If \(q\) were an old active clock, there could be no new active at \(q\) at all, since active labels are distinct. Hence the division by \(T_5(q)\) in the quiet-first order is legitimate. All cases for physical11 have now been excluded.

## Replay and lifting

At prime 787 the degree-five \(D_5\) has unit leader and splits into five distinct simple roots \(21,253,394,535,767\). The complete list of twenty fixtures chooses any three for \(P\) and orders the remaining two as \(p,q\). Each fixed coefficient test reaches this list at any extended place of the characteristic-zero splitting field. The replay explicitly checks all denominators, quadratic and cubic leading degrees, the two coprimalities and the five products of the fixed determinants/resultants. For the raw cubics a unit leader likewise gives integrality of any common root before reduction. The aggregate nonzero products certify every individual fixed tuple. No unknown tableau weights, taps, or moving inlet have been passed to the residue field. Cold replay took 0.570 s.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
