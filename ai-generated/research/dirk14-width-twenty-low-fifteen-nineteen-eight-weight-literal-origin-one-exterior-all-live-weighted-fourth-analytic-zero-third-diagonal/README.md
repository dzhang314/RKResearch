# The third proper diagonal is zero at a first weighted fourth debut

**Theorem.** In the [earlier-ghost, noninvariant, one-exterior weighted-fourth placement](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-third-tap-elimination/README.md) of the real normalized width-twenty chart, all five ghosts precede the third proper raw, the third proper raw is physical stage \(9\), and the first physically weighted nonorigin raw is the fourth proper debut at stage \(10\). Assume the first three proper heads are live. Then the actual third proper diagonal is zero. The actual tap into that third raw is the single Hermite expression \(\zeta_c\). A necessary real cubic equation in the weighted-fourth diagonal is given below using only the four proper clocks.

This strengthens the [zero weighted-fourth diagonal exclusion](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-analytic-nonzero-diagonal/README.md) and does not assume a zero diagonal at the fourth row. It holds in both physical placements of the second proper raw and at either value of the earlier scalar recovery pivot. It does not exclude this earlier-ghost chart or change the unrestricted stage interval.

## 1. The shifted Hermite identity

Use the actual normalized order-seven prefix output \(\boldsymbol\beta^{\mathsf T}\), with proper clocks \(a,b,c,1\). Keep \(\delta=A_{10,10}=\beta_{10}\), \(z=\beta_9\ne0\), \(\eta=A_{99}\), \(G=x(x-a)(x-b)(x-c)\), and \(P_c=x(x-a)(x-b)(x-1)\) from the earlier-tap proof. In particular \(\Delta\ne0\) has already been earned. The genuine marked equation and normal of the [weighted-fourth calibration](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-calibration/README.md) give
\(\sum_s \zeta_s h_s=\sum_s \omega_s h_s=\sum_s s\omega_s h_s=0\), where \(s\in\{a,b,c\}\) and
\begin{equation}
   \omega_s\coloneqq H_s(1)-\delta H_s'(1),\qquad
   \zeta_s\coloneqq K_s(1)-\delta K_s'(1).
\tag{1}
\end{equation}
The two covectors \((\omega_s)_s,(s\omega_s)_s\) are independent because all \(\omega_s\) are nonzero and the early clocks are distinct. Consequently the ratios \(w(s)=\zeta_s/\omega_s\) agree on those three clocks with an affine function of slope \(q\). Use the notation
\begin{equation}
    \xi_s\coloneqq(s-c)\omega_s,\qquad
    \mu(f)\coloneqq J_1 f-\delta f(1),\qquad
    w(s)=w(c)+q(s-c),
\tag{2}
\end{equation}
where \(J_s f=\int_0^s f(x)\,dx\) as before.

For \(f\) equal to \(G,xG\), or \(P_c\), each of the primitives \(J_x f\) and \((x-c)J_x f\) has degree at most seven and a double zero at \(0\). At \(s=a,b,c\), the derivative of the latter is \(J_s f\) because \((s-c)f(s)=0\). Applying the Hermite evaluation \(F\mapsto F(1)-\delta F'(1)\) to the two primitives gives
\begin{equation}
 \begin{split}
       \mu(f)&=\sum_s\omega_s J_s f+\sum_s\zeta_s f(s),\\
 (1-c)\mu(f)-\delta J_1 f
                       &=\sum_s\xi_s J_s f+\sum_s\zeta_s J_s f .
 \end{split}
\tag{3}
\end{equation}
Following the signs of the derivative term and using \(J_1 f=\mu(f)+\delta f(1)\), this gives the shifted comparison
\begin{equation}
      (1+q)\sum_s\xi_s J_s f
             =[1-c-w(c)-\delta]\mu(f)-\delta^2 f(1)
                                      +w(c)\sum_s\zeta_s f(s).
\tag{4}
\end{equation}
There will be no division by \(1+q\).

## 2. Price the same shift in the actual affine ghost row

Use the true affine row \(L_\xi\) of the parent: the actual combined ghost tap at coordinate \(i\) is \(\beta_iL_\xi(c_i)\). Its physical scalar tests on \(G,xG\) give
\(\sum_s\xi_sJ_s f=\mu(L_\xi f)\) for those two inputs, because their old proper values vanish and their degrees, after multiplication by the affine row, are at most six. Write
\begin{equation}
       B_j\coloneqq\mu(x^jG)\ (j=0,1,2),\qquad
       \Delta\coloneqq B_0B_2-B_1^2,\qquad
       \ell_0(x)\coloneqq (B_2-B_1)-(B_1-B_0)x .
\tag{5}
\end{equation}
This is the same \(\ell_0=M_1-M_0x\) as in the actual first-adjoint normal: the common terminal correction cancels in \(B_{j+1}-B_j\). Direct application of the two moment rows yields
\[
 \mu(\ell_0G)=(B_2-B_1)B_0-(B_1-B_0)B_1=\Delta,\qquad
 \mu(\ell_0 xG)=(B_2-B_1)B_1-(B_1-B_0)B_2=\Delta .
\]
For \(f=G,xG\) the last term in (4) is zero and \(f(1)=G(1)\). The moment matrix on \(1,x\) has determinant \(\Delta\ne0\). Thus (4) determines the affine polynomial itself:
\begin{equation}
           (1+q)L_\xi(x)=m+\lambda\ell_0(x),\qquad
           m\coloneqq1-c-w(c)-\delta,\qquad
           \lambda=-\frac{\delta^2G(1)}{\Delta}.
\tag{6}
\end{equation}
This holds also at \(q=-1\): then the left hand side is zero and the right hand side vanishes as an affine polynomial, with no exceptional division. The coefficient \(\lambda\) is precisely the actual first-adjoint multiplier from the parent.

## 3. The physical column forces the third proper diagonal to vanish

For \(P_c\) the physical combination uses only the first two proper rows since \(\xi_c=0\). Its values at \(0,a,b,1\) vanish, and the later proper input at \(c\) has no physical tap into those two rows. The weighted ghost sum therefore gives
\begin{equation}
         \sum_s\xi_s J_s P_c
            =\mu(L_\xi P_c)-zL_\xi(c)P_c(c).
\tag{7}
\end{equation}
This uses only the actual scalar output through degree five and keeps the **negative** omitted contribution from the actual third output \(z\).

Put \(S_c\coloneqq J_1(\ell_0P_c)/P_c(c)\), with \(P_c(c)\ne0\). Since \(P_c(1)=0\), the integral of \(\ell_0P_c\) in (7) has no extra \(\delta\)-term. Multiply (7) by \(1+q\), use (6) and compare with (4) on \(P_c\). The common \(m\mu(P_c)\) cancels, leaving
\begin{equation}
       \lambda S_c-z[m+\lambda\ell_0(c)]=w(c)\zeta_c .
\tag{8}
\end{equation}
There is still no division by \(1+q\), \(L_\xi\), or its evaluation at \(c\).

The actual first-adjoint column \(9\) and the earlier column identity from the Hermite probe give, respectively,
\begin{equation}
        \lambda S_c=-z[\eta+\delta+c-1-\lambda\ell_0(c)],
              \qquad z=\omega_c\eta+\zeta_c .
\tag{9}
\end{equation}
The first equation retains the actual later-terminal term \(\delta z\); there is no exterior ghost after the proper raw at \(c\). Insert (9) in (8). Since \(m=1-c-w(c)-\delta\), the \(\delta\) and \(\lambda\ell_0(c)\) terms cancel, giving
\[
            -z[\eta-w(c)]=w(c)\zeta_c .
\]
With \(z=\omega_c[\eta+w(c)]\) and \(\zeta_c=\omega_c w(c)\), the equation is \(-\omega_c(\eta^2-w(c)^2)=\omega_c w(c)^2\). Thus \(\omega_c\eta^2=0\). The actual \(\omega_c\ne0\) forces \(\eta=0\) over the reals. Equation (9) now gives the exact output tap \(z=\zeta_c\), nonzero by the separately earned actual tap result.

In particular the true first-adjoint column \(9\), with its known multiplier substituted and only the earned \(\Delta\) cleared, yields the necessary equation
\begin{equation}
       \zeta_c\Delta(\delta+c-1)
                 +\delta^2G(1)\,[\,\zeta_c\ell_0(c)-S_c\,]=0 .
\tag{10}
\end{equation}
For fixed proper roles \(\zeta_c\) and \(\Delta\) are affine in \(\delta\), while the other quantities are independent of \(\delta\). Hence (10) has degree at most three. Its coefficients are not assumed to avoid a degree loss. It uses no inversion of the earlier pivot \(N(c)\) and supersedes the larger degree bound for this particular first-adjoint constraint, not any additional scalar or later-row constraints.

## Replay

Source-only dependency and checksum verification; no new modular test, p307 companion, or Lean compilation is invoked.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
~~~
