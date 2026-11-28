# Opposite-D fourth: the exact first-front scale coefficient cannot vanish

Keep the balanced arithmetic/arithmetic linear-denominator hypotheses, with opposite doubled endpoints, actual fourth \(+h\), and the nonzero endpoint/trace pivot. This packet excludes the **zero first front affine scale coefficient** after the actual opposite-D fourth pins \(T\). It does not exclude the ordinary nonzero-coefficient value branch.

Use the exact normalization and fourth equation of [the regular fourth packet](REGULAR-FOURTH.md). For the actual opposite D row the primitive coefficient of \(T=J z_-z_+\) is nonzero. Thus the physical fourth pins \(T\) explicitly as a rational function of \(h,u\), with neither an extra stage coordinate nor an unhandled rank-zero primitive.

## Two affine front rows after the fourth

The normalized measured front \(z=z_-\) is fixed by \(h,u\) and is nonzero; write \(w=z_+\) for the unknown scaled rear endpoint. For \(d(t)=t^2-h^2\), \(D=c_2-h^2c_0\ne0\), the scaled quadratic \(Y=z w X\) has the explicit value
\[
 Y(t)=P(t)(z+w)+Q(t)(z-w)-\frac C D\,z w\,d(t),\quad
 P(t)=\frac{(L-T)(D-c_0d(t))}{2D},\quad Q(t)=\frac{(L+T)t}{2h}.
\]
All trace coefficients here have the meanings in [the endpoint pivot](../ENDPOINT-PIVOT.md). At each of the two known front singletons, whose scaled defect is \(\chi z\), the paid U equation is \(Y(t)+T\chi z-L_4(t)w/\chi=0\). Thus the two rows are affine in \(w\); after true denominator clearing denote them
\[
                   Q_0+Q_1 w=0,\qquad P_0+P_1 w=0 .
\]
No coefficient in either row is presumed generic. In particular the first coefficient-loss case \(Q_1=0\) implies \(Q_0=0\).

If \(Q_1=P_1=0\) then \(Q_0=P_0=0\) as well. The exact three \(u\)-resultants of \(Q_0\) with \(Q_1,P_0,P_1\), stripping only actual nonzero factors, have common \(h\) polynomial of degree five, supported on two rational \(h\) values. Each exact \(u\) fibre is linear and is killed by \(u=0\) or \(x_u=h\), both genuinely forbidden. Thus on \(Q_1=0\) the other coefficient \(P_1\) is a true nonzero pivot, and \(w=-P_0/P_1\ne0\). This is proved on the actual chart, not obtained by discarding rank zero.

## Exact projection of the first coefficient loss

Project \(Q_0=Q_1=0\) using the full nominal \(u\)-resultant and remove only \(h\)-only genuine factors. Its irreducible \(h\) factors have degrees \(3,111,1,1\), with multiplicities \(1,1,2,3\). In the degree-three and the two rational coefficient fields, the exact linear common \(u\) gcd forces \(n(x_u)=0,\ x_u=h,\) or \(u=0\), respectively; these contradict the actual front S role or literal gap.

The remaining irreducible degree-111 coefficient field has a simple good place at prime 23 with \(h=20\). Its polynomial retains degree and the displayed reduction is simple. At least one nominal \(u\) degree of the two exact coefficient-loss polys is preserved, so any actual \(u\) is integral above that place. Their finite reduction has the sole common root \(u=5\); the script checks that it accounts for every residue-field root, not just one chosen point. Every true front guard, including both alternative pivot factors \(P_1,P_0\), is a unit there.

With that pivot the exact rear arithmetic graph reads can be used in low degree. Let \(\rho=-\alpha_u/\beta_u\) be the original pole, so the true normalized rear graph has pole \(-\rho\) and mode \(K_{\rm rear}=1/(2w)\). In its local centered clocks \(x_v,y_v\), the actual first and second S read exactly
\[
 n(x_v)-w\kappa(v)(x_v+\rho)=0,\qquad
 D_0(v)n(y_v)+w\kappa(v)C(v)(y_v+\rho)=0 .
\]
Use these and the first actual rear singleton U from the endpoint reconstruction above. They are polynomials in \(v\) of nominal small degree (3,6,3 after supported clearing); the residue test checks that at least one retains its full degree. Consequently any actual \(v\) is integral above the same place. The three degree-stable reduced tests have joint unit gcd, proving there is no possible \(v\), even in an algebraic residue extension. No zero guard residue was discarded to reach that result.

This excludes the complete \(Q_1=0\) branch while retaining the valid \(Q_1\ne0\) value constraints. The physical phases and all canceled or repeated-root cases in the coefficient chart are preserved unless they violate a true actual paid condition. Run **SYMPY_GROUND_TYPES=flint python check_other_d_front_rank.py** and **SYMPY_GROUND_TYPES=flint python check_other_d_pivot_drop.py** (SymPy 1.14, Python-FLINT 0.8) for exact replay. This is not a full opposite-D-fourth exclusion or a new stage-floor theorem.
