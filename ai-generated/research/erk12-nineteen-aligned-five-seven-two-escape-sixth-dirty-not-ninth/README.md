# The sixth noncore dirty site cannot occur at physical stage nine

**Theorem.** In the aligned real ordinary ERK12 full-spread two-escape multiclock chart, retain the six distinct raw quiet dirties of the [six-dirty census](../erk12-nineteen-aligned-five-seven-two-escape-six-dirty-marker-census/README.md). The sixth dirty cannot be physical stage 9. Consequently stage 9 is clean, with the same numerical clock as dirty stage 8. In the normalization \(\tau=c_5\ne0,\ r=c_7/\tau,\ s=c_8/\tau\), the actual first nine labels have the genuine form
\[
                       (0,t,u,1,1,r,r,s,s)
\]
with dirty positions \(2,3,4,6,8\), and the first three nonzero clean clocks \(1,r,s\) satisfy the original [uniform ninth clean-clock equation](../erk12-three-layer-uniform-ninth-clean-clock/README.md):
\[
 (6r^2-4r-4)s^2+(-18r^3+29r^2-14r+5)s
                           +18r^3-33r^2+15r=0 .
\]
The sixth dirty is later; in the shared-marker branch it must occur at one of physical 10,11,12. This proof includes the linear dirty fit, all real signed/zero earlier dirty clocks, and every marker choice. It does not assume that \(dP_4(C)\) is invariant, nor does it exclude the full six-dirty chart. The unrestricted real ERK12 interval remains **19–20**.

Use the actual first-eight profiles and normalization of the [uniform first-eight proof](../erk12-three-layer-uniform-first-eight/README.md), as transferred to the genuine noncore six-dirty case by the census theorem. All polynomials and clocks below are in those normalized forward units, and \(d\) is scaled alongside its polynomial fit. Write \(D_*(X)=(4-2r)X^2-3X+r\), and
\[
 \begin{gathered}
 H_2(X)=(X-t)(X-u)=X^2+\ell X+k,\quad
           \ell=-1/2-(r+1)k/r,\\
 H_4(X)=(X-1)(X-r)H_2(X),\quad H(X)=X(X-1)(X-r),\\
 M(X)=X^3(6X^2-15X+10),\quad
 \rho=\frac{r}{2kr-4k+r},\quad
 \lambda=\frac{\rho}{r-1}.
 \end{gathered}
\]
The actual dirty labels \(t,u,1,r,s\) are distinct, with all corresponding nonzero \(D_*\)-values. Here \(r,s\ne0,1,\ r\ne s,\ 2kr-4k+r\ne0\) are genuine guards from that first-eight proof. The exclusion \(r=1/2\) in the first section of the old [uniform ninth theorem](../erk12-three-layer-uniform-ninth-clean-clock/README.md#a-varying-peer-is-impossible) is independent of the old dirty inventory: its first input vanishes on *all* dirty positions, and at the first third distinct nonzero clean clock gives the nonzero primitive \(H^2/2\) with no accessory coefficient. That third clean exists here as in the census theorem. Thus \(r\ne1/2\) is also true here.

## 1. Three actual grade-five inputs and their extrapolated dirty remainders

Use the true grade-five head \(\omega\) constructed by equation (2) of the [old uniform ninth proof](../erk12-three-layer-uniform-ninth-clean-clock/README.md#three-actual-inputs-vanishing-on-all-eight-physical-predecessor-rows). This construction and all its first-eight read computations use only the true \(F_4,F_5\) spaces and the original first-eight taps, not exhaustiveness of the original five-dirty inventory. Namely, \(\omega=M(c)\) on the first seven positions, \(\omega_5=1,\ \omega_7=M(r)\ne0\), and at dirty 8,
\[
                     \omega_8-M(s)=\kappa H_4(s),
             \qquad \kappa=-30\lambda(s-r).
\]
The last equality substitutes the literal tap \(A_{87}\) of that proof into \(-A_{87}M'(r)\), using \(M'(r)=30r^2(r-1)^2\).

The three scalar inputs of its equation (4) are
\[
 P_A=H D_*,\qquad
 P_B=H(X-1/2)(X-s),\qquad
 P_C=-M+\frac{30(s-r)}{r-1}H(X-1/2).
\]
With the true dirty and head corrections specified in that proof, all three actual inputs have grade at most five and vanish on the entire first eight physical rows. Their pure correction arguments only use the five actually already revealed dirty labels, not the absent sixth. Write \(J_i=JP_i,\ Jf(X)=\int_0^X f(T)dT\), and define the genuine affine head multiplier \(L_i\) by
\[
                    L_i(1)=J_i(1),\qquad
                    L_i(r)=J_i(r)/M(r).
\]
Indeed the literal advances vanish on these clean rows, and the genuine pure space is \(F_6=dP_4+\omega P_1\) also here. On the actual original tableau the three advances have the exact form
\[
               J_i(c)+dV_i(c)-\omega L_i(c),
                            \qquad \deg V_i\le4 .
\]
In particular they vanish at all preceding receivers through physical 9, by strictness of the input prefix.

Define three scalar polynomials of degree at most two,
\[
          U_i(X)=\frac{J_i(X)+D_*(X)V_i(X)-M(X)L_i(X)}{H_4(X)}.
\]
This is a polynomial quotient: at the actual first four distinct dirty labels the true advances are zero and \(\omega=M(c)\), so all four roots of \(H_4\) are zeros of the numerator. Both \(J_i\) and \(D_*V_i\) have degree at most six, as does \(M L_i\). At dirty 8 the true zero advance and actual \(\omega_8-M(s)=\kappa H_4(s)\) give
\[
                        U_i(s)=\kappa L_i(s).                \tag{1}
\]
Also their exact polynomial congruences are
\[
                   H_4 U_i\equiv J_i-M L_i\pmod{D_*}.        \tag{2}
\]
The inverse of \(H_4\) modulo \(D_*\) is legitimate since all four original dirty fitted values at its distinct roots are nonzero.

Suppose physical 9 were the sixth dirty. Write its normalized clock as \(x\), distinct from all earlier dirty labels, with \(D_*(x)\ne0\). The true zero advances at this row give
\[
                        H_4(x)U_i(x)
                             =(\omega_9-M(x))L_i(x)
                         \quad (i=A,B,C).
\]
Thus every pair determinant of the three \(U_i(x),L_i(x)\) reads is zero. The same pair determinants vanish at \(s\) by (1). Consequently the three actual equations at \(x\ne s\) include
\[
                  N_{ij}(x)=0,\quad
 N_{ij}\text{ is the primitive numerator of }
         \frac{U_i(X)L_j(X)-U_j(X)L_i(X)}{X-s}.                \tag{3}
\]
Here the coefficients are rational expressions in \(r,s,k\), and all denominators are independent of \(X\); integer content is removed only by a nonzero constant. Because (1) is an exact polynomial root identity, \(X-s\) is divided as a polynomial factor, not divided at the original fifth dirty. The residuals have degree at most two.

## 2. Linear fit: both exceptional specialisations are impossible

If \(r=2\), then \(D_*=-3X+2\). The congruence (2) and value (1) together with the coefficient of \(X^2\) of \(U_i\) determine \(U_i\) uniquely. Indeed that leading coefficient is the coefficient of \(X^6\) of \(J_i-M L_i\): \(D_*V_i\) has degree at most five. After this coefficient is removed, the affine remainder is fixed by its read at \(2/3\) via (2) and at \(s\) via (1). Both \(H_4(2/3)\ne0\) and \(s\ne2/3\) follow from actual dirty nonzero fitted values. This provides the following exact computations without treating the linear case as a limit of the quadratic.

The attached checker constructs these three \(U_i\) by that interpolation, then the three quadratic-or-lower primitive residuals in (3). The determinant of their coefficient matrix (constant, linear, quadratic columns) is, up to a nonzero sign,
\[
                          384(s-2)(s+2)(3s-7)(3s-2).
\]
Since a common actual root \(x\) would make this determinant zero, and \(s\ne2,2/3\), only \(s=-2\) or \(s=7/3\) could remain. At these two exact rational specialisations, the monic gcd of all three residual polynomials is \(X-s\). This is checked by exact rational polynomial Euclidean arithmetic in the replay. Thus no common root \(x\ne s\) exists. Linear \(D_*\) is covered without any quadratic leading coefficient division.

## 3. Quadratic fit: an actual coefficient determinant forces a double root

Now \(r\ne2\) and \(D_*\) is quadratic. The actual congruence (2) determines the degree-at-most-one remainder of each \(U_i\) modulo \(D_*\). Its free quadratic term is a scalar multiple of \(D_*\), fixed by the actual read (1) since \(D_*(s)\ne0\). The checker evaluates these polynomials symbolically by
\[
 \begin{split}
 U_{i,0}&=\operatorname{rem}_{D_*}\bigl[H_4^{-1}(J_i-M L_i)\bigr],\\
 U_i&=U_{i,0}+
           \frac{\kappa L_i(s)-U_{i,0}(s)}{D_*(s)}D_* .
 \end{split}
\]
For reproducibility the displayed inverse in the checker has denominator only \(r(r-1)^3(2kr-4k+r)\), all genuine units here; its exact modular identity is independently checked. Polynomial remainder division uses the nonzero quadratic leader \(4-2r\). The other actual rational denominators in \(L_i,\kappa\) are \(r,r-1,2kr-4k+r,D_*(s)\) and \(Q_0=6r^2-15r+10>0\) (the last discriminant is negative). These all follow from the original first-eight guards. Thus this symbolic recipe specialises to every actual quadratic-fit parameter set, including \(D_*(0)\ne0\) and a possible dirty clock zero.

Take the cross product \(v\) of the vectors of constant and linear coefficients of \(L_A,L_B,L_C\). These two vectors are independent: the old uniform ninth proof's determinant of \(L_A,L_B\) has only factors \(r-1,r-s,2r-1\) and nonzero fixed denominators. We have \(\sum_i v_i L_i=0\). Put \(U_*=\sum_i v_i U_i\), of degree at most two. Equation (1) gives \(U_*(s)=0\); equation (3) at actual \(x\) gives \(U_*(x)=0\) because the three \(U_i(x)\) are proportional to the three \(L_i(x)\) by their actual zero advances.

Define integer polynomials \(C(r,s),A(r,s)\) via the following exact coefficient identities (the checker constructs them from the displayed \(U_*\)):
\[
 \begin{split}
 D_0&=360(r-1)(6r^2-15r+10)(2kr-4k+r)(-D_*(s)),\\
 U_*'(s)&=-r(r-s)C(r,s)/D_0,\qquad
 [X^2]U_* = r A(r,s)/D_0 .
 \end{split}
\]
In particular \(C,A\) are independent of the earlier dirty product \(k\). The three residuals \(N_{ij}\) in (3) have a common actual zero \(x\), so their \(3\times3\) coefficient matrix is singular. Exact expansion of this determinant is, up to a nonzero sign,
\[
     48 r^5(r-1)^5(r-s)(6r^2-15r+10)
                     (6r^2-13r+8)(-D_*(s))\,C(r,s).
\]
The quadratic \(6r^2-13r+8\) is strictly positive on \(\mathbb R\) (discriminant \(-23\)). All the other shown factors are actual nonzero guards. Hence \(C=0\), so \(U_*'(s)=0\). Since \(U_*\) has degree at most two, its actual root \(s\) of multiplicity at least two plus the distinct actual root \(x\) forces \(U_*=0\). Therefore \(A=0\).

This extra step is necessary: merely computing a generic gcd of the residuals over \(\mathbb Q(r,s)\) would not cover their real parameter specialisations.

## 4. Exact sextic guard and the impossible sixth dirty fitted value

The two coefficient polynomials satisfy the exact difference identity
\[
 A-C=r(r-1)^2
       [18r^3-31r^2+14r-2r^2s-6rs+8s].
\]
Thus their true common zeros give
\[
                     s=\frac{r(18r^2-31r+14)}{2(r+4)(r-1)}.
\]
Here \(r=0,1\) are already forbidden, and \(r=-4\) makes the constant term of the square bracket nonzero while its \(s\)-coefficient is zero, so is also forbidden. No unguarded degree drop is left. Substitute this value into \(C\). Exact division yields
\[
 C\left(r,\frac{r(18r^2-31r+14)}{2(r+4)(r-1)}\right)
 =\frac{r^2(2r-1)(6r^2-13r+8)}
              {4(r-1)^2(r+4)^2}\,f_6(r),
\]
where
\[
 f_6(r)=324r^6-1764r^5+3749r^4-3741r^3+1477r^2+154r-200.
\]
The prefactor is nonzero by the guards already earned (including \(r\ne1/2\) as explained at the start). Thus the actual \(r\) satisfies \(f_6(r)=0\). No particular algebraic embedding or real root selection is assumed.

The residual \(N_{AB}\) also satisfies the exact identity \(N_{AB}(s)=\pm r(r-s)C(r,s)=0\). Write its coefficients after substituting the displayed rational \(s(r)\) as \(a_2,a_1,a_0\). The numerator and denominator of \(a_2\) are both exactly coprime to \(f_6\), as verified by rational polynomial gcd in the replay. Therefore \(a_2\ne0\) at every actual candidate root. The residual has the root \(s\), and its other root, forced by \(N_{AB}(x)=0,\ x\ne s\), must be
\[
                              x=-a_1/a_2-s .
\]
The exact rational substitution of this expression into \(D_*(x)=(4-2r)x^2-3x+r\) has numerator divisible by the full sextic \(f_6\) and denominator coprime to it. (The checker generates the coefficients of \(a_2,a_1\) and verifies the two gcd and remainder statements directly; storing their expanded rational expressions is unnecessary.) Thus **every** actual resulting \(x\) has \(D_*(x)=0\). This contradicts the nonzero fitted value of the supposed sixth dirty. The entire quadratic case is covered in characteristic zero, including any specialised residual degree drop, with no modular inference from an arbitrary real parameter.

Together with §2 this proves the sixth dirty cannot be physical 9.

## 5. Transfer of the old ninth clean-clock equation

The original [uniform ninth proof](../erk12-three-layer-uniform-ninth-clean-clock/README.md) rules out a varying same-status peer at 9 by its independent affine \(L_A,L_B\) evaluations, and an equal same-status peer by literal no-duplicate using the full first-eight rank. These precise inputs remain true here. Its sole inventory shortcut was that there were no other dirty labels. That shortcut has now been replaced by §§1–4: a new sixth dirty at 9 is impossible. Therefore physical 9 is a new nonzero clean label. The rest of the old proof's exact three clean read equations uses only \(J_i(y)=\omega_9 L_i(y)\), their positive denominators and first-eight data; it gives \(y=s\) and the displayed scalar quadratic \(P(r,s)=0\). No invariant five-dirty hypothesis is used in this remaining step.

The attached checker verifies the newly needed linear and quadratic extrapolation arithmetic, actual coefficient determinants, exceptional substitutions, sextic divisibility and all claimed rational gcds. Its exact replay needs no modular sampling, no numeric stage search and no Lean compiler. No native Lean certificate is asserted.

    sha256sum -c SHA256SUMS
    sha256sum -c PINNED.sha256
    set -o pipefail
    SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u replay.expected.txt -
