# 2026-11-28: asymmetric D/S endpoints, front count one and rear count two

At the all-dirty strict ten-stage SDIRK8 floor with exactly eight distinct clocks, orient the D physical endpoint first and the S endpoint last. The original centered endpoint labels are \(-h,h\), \(h=m-1\ne0\). This packet excludes **(front count 1, rear count 2)** over every characteristic-zero field, for either permitted degree of \(M\), without assuming the affine ratio \(f=F/B\) is odd or nonconstant. It does not reflect a (2,1) chart back into the same orientation; that is a separate count. See [both counts two](../sdirk-eight-all-dirty-eight-clock-asymmetric-endpoints-two-two/README.md) and the [previous endpoint ledger](../sdirk-eight-all-dirty-eight-clock-odd-affine-shared-d/ENDPOINT-LEDGER.md).

Use the genuine rear phase with both D at its two later labels. As in the (2,2) proof, if the D \(-h\) is third in rear arithmetic, the other D is zero, which forces \(f(0)=0\), \(q=L_3-fL_4\) odd, and \(q(h)=0\) at the endpoint singleton. This is impossible. The remaining true rear roles are arithmetic with \(-h\) second (other D \(d=-3h\)) or star (other D \(d=3h-2\), either literal order). Let \(r_a,r_d\) be the measured rear defects at \(a=-h,d\). The known shared D pair fixes \(J=B\lambda=-2L_4(a)/r_a\); the spare copy at \(d\) is not assumed to be in the front triple. The two D values of \(f\) uniquely fit its at-most-affine polynomial, so \(N=(L_3-fL_4)/[(t-a)(t-d)]\) is determined.

## True affine rows before any fourth

The front starts at D \(a\), with two later S. They are true arithmetic at offsets \(u,2u\), or a true star at offsets \(w,2-w\). The arithmetic case uses the two measured nonzero defects \(\kappa(u)/2,q_{\rm tap}(u)/2\) to interpolate \(M=N/g\) there. The star case uses product \(U=w(2-w)\), both actual defects \((1+U)/2\), and the exact polynomial quotient by
\[
                    P(t)=(t-a)^2-2(t-a)+U.
\]
Thus \(M=2(N\bmod P)/(1+U)\), with only genuine dirty and clock guards. A norm of the affine remainder verifies the two actual star roots individually avoid \(N=0\). No unrelated root splitting or choice of literal star order is presumed.

Use \(\bar A=\lambda A_2\). Its true D read at \(a\) is \(-J(1/2+\lambda r_a)\), and at the two measured front S it is \(\lambda L_4/g-Jg\). This gives the unique quadratic affine fit \(A^{(0)}+\lambda A^{(1)}\). For a star one can obtain it independently by reducing the S read modulo \(P\), then adding the unique scalar multiple of \(P\) that enforces the measured D value at \(a\); the genuine pivot is \(P(a)=U\ne0\). This is a scalar clock pivot, not an assumption on an affine multiplier rank.

There are four necessary affine-in-\(\lambda\) rows:

1. The endpoint graph \(\lambda M(h)-2N(h)=0\).
2. The rear S endpoint U, \(\bar A(h)-2L_4(h)+J\lambda/2=0\).
3. The true rear paid read at the other D, \(\bar A(d)-L_4(d)/r_d+J\lambda r_d=0\). This uses its measured copy and makes no assertion about the unobserved copy's location or residual.
4. The [uniform trace](../sdirk-eight-all-dirty-uniform-trace/README.md) with \(\bar D_3=f\bar A+\lambda(t-a)(t-d)M\).

All two-by-two minors vanish, including those with the trace row, even when their affine slopes drop rank. No division by a trace or read coefficient is used. The exact replay checks every coefficient denominator. It strips only true nonzero phase factors, literal differences, \(N\) on S, and the genuine endpoint \(M(h)\ne0\), not \(M\) on D.

## Exact exclusion of all remaining phase pairs

* **Arithmetic front**: for rear arithmetic the three exact nominal projections in \(h\) have degrees 147, 146, 164 and unit gcd. For rear star the corresponding degrees are 144, 108, 163, again with unit gcd. The actual nominal eliminated variable has positive degree for these projected pairs; a leading drop is retained as a necessary resultant zero.
* **Star front**: several determinant rows are \(h\)-only. Use their actual polynomial gcd, **not** the vacuous degree-zero resultant. The rear arithmetic common factors are \(h-1\) and the irreducible \(h^4-6h^3+16h^2-16h-4\); rear star has only that quartic. Over every such exact \(h\) coefficient field the original six affine-minor polynomials in the star product have unit gcd before removing any guards. This includes true rank loss and every splitting extension.

Run **`python check_one_two.py`** with SymPy 1.14 and Python-FLINT 0.8. These are exact univariate coefficient-field calculations and a source tableau transfer; the [native affine-minor gate](../../lean/RKCert/Research/SDIRKEightAsymmetricTwoTwo.lean) was stock-checked in the count-two/two packet. No fourth-row condition, coefficient ordering or bound outside this chart is claimed.
