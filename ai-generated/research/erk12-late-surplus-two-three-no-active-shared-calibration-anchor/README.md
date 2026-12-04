# Neither calibration anchor can be a shared root

**Theorem.** In the real nineteen-stage late-surplus, full-spread, one-adjoint-escape ERK12 chart \((2,3)\), no root shared by the affine marker and \(F(X)=XD_5(X)\) can equal \(2t\) or \(zt\), the clean abscissae of physical stages 5 and 7. Here \(t=c_3,\ z=c_6/t\). This removes both anchors for the remaining active measured labels \(a,b\), not just for the previously studied reverse half and double. An off-anchor shared root and the coprime case remain outside this statement.

The two anchors have a useful advantage: their **actual** early head readings are known even when the marker vanishes there. After determining the inlet field, the one remaining unknown new clean and the reverse half can again be eliminated by a moment determinant. Using the derivative of \(F\) in place of the genuine early reading would give a different determinant.

## 1. Find the possible inlet fields without dividing at a pole

Write \(r=c_8/t,\ x=c_{10}/t\), and let \(e=2\) or \(e=z\), so that the physical shared root is \(\xi=et\ne0\). The [original calibration](../erk12-late-surplus-two-layer-q-first-both-fits-regular/README.md) in normalized units gives
\[
 \begin{split}
 P_z&\coloneqq3z^2-15z+20,\qquad
 \lambda\coloneqq[8D_5(zt)/(z^2P_z)-D_5(2t)]/(z-2),\\
 W_2&=-4/3,\qquad W_z=-z^3P_z/12 .
 \end{split}                                                         \tag{1}
\]
The affine marker has normalized root \(e\) and nonzero slope \(\lambda\). Its normalized head is a polynomial on every *other* clean:
\[
 \overline W(Y)\coloneqq\frac{-2Y D_5(tY)}{3\lambda (Y-e)} .
                                                                         \tag{2}
\]
The division in \(Y\) is exact, since \(D_5(\xi)=0\). On the genuine early clean at \(e\) use \(W_e\) from (1), not (2). In the monic physical convention the difference from the continued value is
\[
 \kappa\coloneqq -3\lambda W_e/2-F'(\xi).                              \tag{3}
\]
The conversion follows by comparing (2) with \(F(tY)/(tY-\xi)\), as in the [anchor reading calculation](../erk12-late-surplus-two-three-no-shared-measured-anchor/README.md).

Use \(N(z,t)\) from the [origin projection](../erk12-late-surplus-two-three-shared-origin-complete/README.md#1-only-four-scale-fields-need-examination). Its three purely \(z\)-dependent factors are excluded by the same prior real results. For each mixed factor \(N_i\) of \(t\)-degree \(n\), clear denominators in \(N_i(z,\xi/e)\) by multiplying by \(e^n\), then eliminate \(\xi\) with either \(2\xi-1\) or \(66\xi^4-132\xi^3+84\xi^2-18\xi+1\). Rational factorization gives exactly the following degree of the single remaining \(z\)-field in each cell:

| root and anchor | \(N_i\) of bidegree \((3,5)\) | \((26,10)\) | \((81,85)\) |
|---|---:|---:|---:|
| midpoint, \(2t\) | 3 | 26 | 81 |
| midpoint, \(zt\) | 6 | 30 | 120 |
| quartic root, \(2t\) | 12 | 104 | 324 |
| quartic root, \(zt\) | 24 | 120 | 480 |

Only powers of \(z\) are removed, and only when \(e=z\); physically \(z\ne0\). The two displayed degree-120 polynomials arise from different substitutions and are checked separately.

For every entry the replay takes an explicit simple factor at 109 of its true irreducible \(z\)-polynomial. In that residue field solve for \(t\) using *both* \(N(z,t)\) and the scaled midpoint or quartic equation, retaining that equation's unit leader. Their gcd is linear in every case. This checks all lifts of \(\xi\), including all embeddings of the quartic, rather than imposing a chosen residue of \(\xi\) by hand. Each reconstructed \(z,t\) then has a unit-leading \(M_{135}(z,r)\) of degree 85 in \(r\). In the first two columns, the three-way \(r\)-gcd with \(f_r,R_3\) is one. For the first column these other two degrees drop to 3 and 16; for the second they are 4 and 18. The leader of \(M_{135}\) at the chosen place prevents roots escaping through either drop. In the last column the \(r\)-gcd and the next \(x\)-gcd are linear; at least one original \(x\)-equation retains its leader. It remains to check four actual inlet fields.

## 2. Compare the physical stage-11 advance with the corrected moment line

Let \(y=c_{11}/t\) and \(k=c_{12}\). Both clocks are new and nonshared in this case, by the seven-label census; no assumption about their order in value is made. In the [original zero-through-10 charge formula](../erk12-late-surplus-two-layer-q-first-both-fits-regular/README.md#2-use-the-fifth-independent-seventh-grade-direction), the inherited \(M(r),M(x)\) are obtained from the nonshared polynomial (2). Divide
\[
 \Psi(Y)[\overline W(Y)-5B_r(Y)]-K(Y)^2/2-\delta B_*(Y)                 \tag{4}
\]
by the monic hull of the four **nonshared** old normalized clean labels. These are \(0,z,r,x\) when \(e=2\), or \(0,2,r,x\) when \(e=z\). The true advance vanishes there and on physical 11 by strict triangularity. All four inlet fields have unit \(\lambda,M(r),E(x),D(r),D(x)\) at their chosen places. The quotient in (4) retains full degree two; its unit leader makes the actual \(y\) integral. We never require (4) to vanish at the old shared anchor itself.

Let \(B_4(X)\) be the monic hull of those four **physical** nonshared old clean abscissae and \(B_y(X)=B_4(X)(X-ty)\). The primary interpolant has the exact form
\[
 P(X)=\frac{F(X)}{X-\xi}
       +\frac{\kappa\,B_y(X)(X-k)}{B_y(\xi)(\xi-k)} .                 \tag{5}
\]
The six nonshared values agree with the continuation, while (3) supplies the seventh. Both divisors in (5) are nonzero by physical distinctness. Let \(\omega_\xi\) be the fixed Lobatto mass; write \(m_j(T)=\int_0^1(1-X)^jT(X)\,dX\). Lobatto exactness gives \(m_j(F/(X-\xi))=\omega_\xi F'(\xi)(1-\xi)^j\), \(2\le j\le5\). Thus with
\[
 s_j(y)\coloneqq \kappa m_j(B_y)+
         \omega_\xi F'(\xi)B_y(\xi)(1-\xi)^j,\qquad 2\le j\le6,       \tag{6}
\]
we get \(B_y(\xi)(\xi-k)m_j(P)=(1-k)s_j-s_{j+1}\). In particular **no division by \(\kappa\)** is necessary. The coefficient \(\omega_\xi F'(\xi)=m_2(F/(X-\xi))/(1-\xi)^2\) is integral at the chosen places.

The [nonzero primary Hermite vector](../erk12-late-surplus-two-three-primary-clock-recovery/README.md) forces the line spanned by \((s_2,s_3/3,s_4/8,s_5/20)\) and \((s_3,s_4/3,s_5/8,s_6/20)\) to contain \((1,d,d^2,d^3)\) up to scale. The [three-by-three determinant](../erk12-late-surplus-two-three-unmarked-shared-complete/README.md#a-sixth-clean-abscissa-would-force-a-line-to-meet-a-cubic) is therefore zero. Since (6) is affine in \(y\), its determinant has degree at most six. In all four fields in the last column the second polynomial retains degree six and has gcd one with the stage-11 quadratic. This contradicts their common integral root. No undetermined incoming coefficient or choice of actual quadratic root has been reduced.

This is an exact polynomial certificate, not a Lean-native proof or a change to the unrestricted lower bound. Run `python3 check.py` and compare with `check.expected.txt`.
