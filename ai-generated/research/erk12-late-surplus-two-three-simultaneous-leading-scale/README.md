# The original inlet quartic cannot drop degree when stages 10 and 11 have the same available donors

**Theorem.** Work on the real nineteen-stage aligned ERK12 late-surplus full-spread \((2,3)\) chart. If \(A_{11,10}=0\), the [original inlet polynomial](../erk12-late-surplus-two-three-one-free-clock/README.md#reduce-the-question-to-three-genuine-equations-in-zrt) \(f_r(z,R,t)\), viewed as a polynomial in the independent eighth-stage parameter \(R\), retains degree four at the actual \((z,t)\). Equivalently,
\[
                H(z,t)\coloneqq\operatorname{primitive}
                    \big([R^4]f_r(z,R,t)\big)\ne0.                 \tag{1}
\]
Here \(t=c_3,\ z=c_6/t,\ r=c_8/t\); \(\operatorname{primitive}\) removes only a nonzero integer content. In fact the proof uses only the simultaneous two-distinct-root inlet equations and the established regular guards. It eliminates a whole degree-drop case without assuming a shared pole, a special value of the eleventh or twelfth abscissa, or rational inlet data. It does not settle the regular \(H\ne0\) branch or the unrestricted stage bound.

## Retain the actual roots of the two tenth-row equations

When \(A_{11,10}=0\), the actual stages 10 and 11 can be interchanged. Hence their distinct normalized abscissae are both roots of the same quadratic \(A_2=aX^2+bX+c\), with \(a\ne0\), and the same cubic \(Z_q=\sum_{i=0}^3Z_iX^i\). This is the zero-coefficient case of the [original inlet grid reduction](../erk12-late-surplus-two-three-inlet-grid-dispatch/README.md#1-the-original-coefficient-connecting-stages-10-and-11). Division gives the necessary remainder coefficients
\[
       a^2 Z_0-acZ_2+bcZ_3,\qquad
       a^2 Z_1-abZ_2-acZ_3+b^2Z_3.                              \tag{2}
\]
Remove their separate integer contents and their common factor \(z-2\), a forbidden collision, obtaining \(s_0,s_1\). The genuine equations \(f_r=s_0=s_1=0\) have respective degrees \((4,4,5),(20,11,5),(20,10,5)\) in \((z,r,t)\).

Suppose \(H(z,t)=0\). Delete only those coefficient polynomials in \(r\) that are exactly divisible by \(H\). The resulting three polynomials \(\tilde f_r,\tilde s_0,\tilde s_1\) give the same actual equations and have \(r\)-degrees \(3,10,9\). For \(i=0,1\) compute \(S_i=\operatorname{primitive}\operatorname{Res}_r(\tilde f_r,\tilde s_i)\), then \(U_i=\operatorname{primitive}\operatorname{Res}_t(S_i,H)\), of degrees 680 and 660. A further specialized degree loss does not invalidate the necessary implication: a common finite root kills the padded determinant. The [earlier shared-root calculation](../erk12-late-surplus-two-three-one-free-clock/README.md#project-the-two-cubic-remainder-coefficients-without-losing-a-degree-drop-case) used these two resultants together with an additional fixed-pole polynomial; we do **not** impose that equation. Instead their exact integer gcd, up to a constant, is
\[
 \begin{split}
 z^{180}(z-1)^3(z-2)^{25}(z-3)^{20}(3z-5)^{20}
  (9z^2-46z+60)^{20}\\
 {}\cdot(3z^2-6z-4)^3 H_{25}(z),                                \tag{3}
 \end{split}
\]
where \(H_{25}\) is primitive and irreducible of degree 25. The gcd has degree 319. The replay constructs the original polynomials, recomputes the two resultants and gcd in characteristic zero, and multiplies the full factorization back. The original real inlet excludes \(z=0,1,2\); the [nodal obstruction](../erk12-late-surplus-two-three-nodal-moment-obstruction/README.md) excludes \(3,5/3\). The first displayed quadratic has negative discriminant. Two number fields remain.

## The two remaining fields

* If \(3z^2-6z-4=0\), specialize \(H\) first in the exact quadratic field. Its constant coefficient in \(t\) is zero and its coefficient of \(t\) is 160. The scale is nonzero, so use \(H/t\), whose constant is the unit 160 in the field and at the chosen place. At the simple place \(z=7\bmod101\), \(H\) retains degree five in \(t\), and the three polynomials \(H,S_0,S_1\) have gcd exactly \(t\). The deflated \(H/t,S_0,S_1\) thus have gcd one. Any proposed scale is integral by the unit leading coefficient of \(H/t\); this rules out all lifts, including those of positive valuation. It rules out both real embeddings of the quadratic, not just integer clocks reducing to 7.
* At the simple place \(z=96\bmod107\) of \(H_{25}\), the same three scale equations retain the full leader of \(H\) and have gcd \(t-85\). Thus \(t\) is integral and reduces to 85 in every extension of the chosen valuation. The original \(r\)-equations at this place have degrees only **\(2,9,8\)**: none of the three retains its generic leader \(3,10,9\). Their gcd is one, but by itself this would not rule out a nonintegral \(r\). Independently, every actual inlet lies on the [characteristic-zero component](../erk12-late-surplus-two-three-formal-root-exclusion/README.md) \(M_{135}(z,r)=0\). Its \(r^{85}\) coefficient at this place is 29, so any such \(r\) is integral after all. The reduced gcd of one now contradicts existence. No free tableau coefficient was specialized.

The two fields exhaust (3), proving (1). The 23.115-second cold replay was `PYTHONDONTWRITEBYTECODE=1 python3 check.py` with python-flint and SymPy. The result is a mathematical proof with an exact arithmetic replay, not a native Lean theorem.
