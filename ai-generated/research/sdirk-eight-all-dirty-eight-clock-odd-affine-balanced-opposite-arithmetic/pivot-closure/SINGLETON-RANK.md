# A fourth singleton has a nonzero quadratic clock gate

Keep the opposite doubled endpoints and linear \(M\) assumptions of [the regular fourth proof](REGULAR-FOURTH.md), with true front arithmetic first three. The following result strengthens the **new singleton** branch independently of the trace pivot. It does not exclude the actual roots of that branch.

Let \(R_4=(Q_{\rm aff}-1)N-(JT_2-T_2)M\) be the polynomial form of the actual fourth singleton read. It has degree at most four and the two known front singleton factors by the earlier genuine reads. In fact \(R_4\ne0\) on the actual chart. If \(R_4=0\), coprimality of \(M,N\) gives \(JT_2-T_2=\tau N\) for a scalar \(\tau\), since \(N\) has degree three. The primitive difference cannot be zero: \(JT_2=T_2\) would imply \(T_2=T'_2\) as polynomials of characteristic zero, hence \(T_2=0\), contradicting the physical first \(1/2\). So \(\tau\ne0\).

In offset \(y=t+h\), let \(T_2=1/2+a y+b y^2\), with exact measured arithmetic coefficients
\[
 a=-\frac{(u-2)(u^2+u-1)}{D_0(u)},\qquad
 b=\frac{(u-2)(u-1)^2}{2D_0(u)} .
\]
If \(u=1\) or \(2\), its primitive difference has degree at most two, contradicting \(\tau N\) of degree three. Otherwise \(b\ne0\). Since \(N=-\sigma(t^3-Rt)\) is odd, the even quadratic coefficient of \(JT_2-T_2\) in centered \(t\) must be zero. It is \(b(h-1)+a/2\), so necessarily \(h=u(2u-1)/(u-1)^2\). Evaluating the constant coefficient there gives \(V_0=0\); comparing the centered linear coefficient to \(-R\) times the cubic coefficient gives \(V_1=0\), with
\[
\begin{split}
 V_0&=(1/2-a)h+(a/2-b)h^2+(b/3)h^3-a/2+b/3,\\
 V_1&=b h^2+(a-2b)h+1/2-a+b R/3 .
\end{split}
\]
After substituting the forced \(h\), the exact univariate numerators have degrees 7 and 9 and unit gcd; all denominator factors are genuine. This is independently checked in the replay. So \(R_4\ne0\). It follows that the quotient after the two literal front singleton factors is a **nonzero polynomial of degree at most two**, with its leading-degree losses retained, and it can have at most two possible true fourth singleton clocks.

For each such unobserved singleton that satisfied the phase/label guards, combine it with the three measured singleton heads (two front, first rear). There are four actual distinct S, and their paid equation determines the degree-at-most-three polynomial \(\Gamma=A_2 M+B N\) uniquely by interpolation:
\[
                   \Gamma(t_i)=\frac{L_4(t_i)M(t_i)^2}{N(t_i)}.
\]
No such \(N(t_i)\) vanishes. At the pole \(\rho\) of the nonconstant linear \(M\), true coprimality gives \(N(\rho)\ne0\), so \(B=\Gamma(\rho)/N(\rho)\) and \(A_2=(\Gamma-BN)/M\) by exact polynomial division. This yields a rank-free coefficient fit before testing both outer D and the uniform trace, not an assumption that those latter conditions hold. It allows a quadratic coefficient tower for the paid fourth instead of an arbitrary extra stage parameter.

Run **python check_singleton_rank.py** (SymPy 1.14) for the exact singleton polynomial nonzero check. The proof is a scoped stage gate, not an exclusion of the remaining fourth-S case.
