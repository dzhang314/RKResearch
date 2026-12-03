# Original real DIRK14 M6 (2,2): the actual cubic compensation at first headless clean

**Exact scope.** Original real width-19 lower triangular order-14 RK, full \(E_{11}\), original M6 double gain and \(k=z=2\), actual live numerical \(q,bw\), and eleven head labels. Assume a genuine \(v=w+u\in F_4\), \(u\in U_f\), with \(e(v^2)\ne0\), and a headless proper formal clock \(\rho\). This packet applies the separately proved [grade-eight two-term identity](../dirk14-m6-two-two-live-bw-grade-eight-detector-identity/README.md) to the genuine [first headless proper visibility](../dirk14-m6-two-two-live-bw-headless-proper-first-visibility/README.md). It gives a conditional stricter count and an actual terminal/square read if the minimum low count is attained, not a width exclusion. At an off-\(e\) headless block the square term vanishes as paid in that identity. To conclude five total visible labels (four besides the companion \(a\)) additionally requires the literal terminal read of \(A(C^3w)\) to vanish.

## 1. The actual prefix and its unique cubic matching source

Let \(a\) be the other proper formal clock. Use the known scalar leakage \(T\) and the genuine pure \(Z_3=A(C^3w)\) as in the separately proved detector identity. Work at the actual first failed match \(i\) of \(1_\rho\) against \(U_f\), with detector \(\Lambda_\rho\) on its true prefix. That theorem earned \(\kappa\ne0\) such that the actual seen formal \(Z_a\) agrees with \(\kappa w\) up to a local core, and at least three other distinct visible labels. If exactly three are visible other than \(a\), denote their *actual labels* by \(S\). The unique cubic fitting the \(\kappa\) read at \(a\) and killing those other reads is
\[
    p(X)=\kappa\prod_{s\in S}\frac{X-s}{a-s},\qquad
    \nu\coloneqq[X^3]p=\frac{\kappa}{\prod_{s\in S}(a-s)}\ne0 .
\]
Exactly the same actual supported core corrections as in the visibility proof match \(w p(c)+u'\) to \(Z_a+P_a(1)e_s\) through the literal row \(i\). Here the matching source is **grade seven**, not grade six. After one actual advance causality gives equality through \(i\). The true \(A(Z_a+P_a(1)e_s)\) has scalar \(I P_a\) plus \(F_7\), and \(\Lambda_\rho\) kills the grade-seven error. The low part of \(p\) and the true \(u'\) have advance in \(F_7\). The remaining read is thus exactly
\[
 \boxed{\displaystyle
    I P_a(\rho)=\nu\left(
       \frac{T(\rho)}{T(1)}(Z_3)_s
          +\frac{\Lambda_\rho(v^2)}{e(v^2)}e(Z_3)\right).}
 \tag{4}
\]
No grade-eight scalar detector has been set to zero. In the off-\(e\) headless case, (4) gives the literal nonzero terminal tap
\[
       A_{s,*}(C^3 w)
           =\frac{T(1) I P_a(\rho)}{T(\rho)}
                        \frac{\prod_{s\in S}(a-s)}{\kappa}\ne0 .
\]
All factors here are earned: the fixed cross primitive, the fixed proper \(T\) residue, the distinct visible labels, and the true prefix coefficient. In particular under the extra actual condition \(A_{s,*}(C^3w)=0\), an off-\(e\) headless mismatch requires **at least four** other visible heads (five including \(a\)); the unconditional low count remains at least three others. Formula (3) makes the terminal condition a precise check of the actual cubic reverse row and not a putative consequence of pure grade eight.

## 2. Which detector terms actually vanish

If the \(\rho\) clock is instead the physical \(e\) clock, (4) explicitly retains the square term. One can regard the equation in the raw prefix quotient by the actual local \(U_f\), whose unit is nonzero by first mismatch: if the square class and the unit there are independent, equality additionally forces \(e(Z_3)=0\); if they are dependent, the second term must be read with its actual coefficient. For a one-dimensional local core with \(v\) nonzero there, the first mismatch has either one zero amplitude or a first change from an earlier common nonzero value \(p_0\) to a distinct \(p_1\); then the normalized square value is respectively 0 or \(-p_0p_1\) by the actual two-value identity. This is a read formula in the stated guard, not a claim that this shared headless chronology survives the other exclusions.

## 3. Replay

Both stdlib modes verify the two canonical antecedents and independently check exact cubic interpolation in nonmonotone assignments by product and direct Vandermonde coefficients. The original causal prefix equation is proved above; the zero terminal condition for the stronger count must be checked separately in any application.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~
