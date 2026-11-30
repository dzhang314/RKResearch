# Complete residual decomposition of the mixed rough-twin order-eleven tableau

This separately analyzes all ordinary size-twelve failures of the adjacent exact order-eleven construction. Its first small failure is a genuine \(W_3\) read, **not** the new twin or any \(W_2\) response. There are four separated physical coordinates on two graded quotient layers.

## True original quotient coordinates

Put \(W_j=pC^jA-pT_{j+1}\), using the adjacent original profiles and paid rows. The actual 19-row prefix ranks V6/V7/V8 are exactly \(12,14,16\): original-column pivots verify the lower bounds, while the effective polynomial model has degrees at most six/seven at V7/V8, the same seven explicitly separate old rough and e-hole axes, and one genuinely new rough-twin coordinate at V8. The final endpoint coordinate is zero in all \(W_j\). The two-dimensional V8/V7 quotient has one pure scalar degree-seven direction and one actual twin distinction.

For any input \(\Phi_\tau\) through size eight, let \(L_\tau\) be the degree-seven coefficient of its effective scalar polynomial and \(D_\tau=\Phi_\tau(d_2')-\Phi_\tau(d_2)\) its true equal-clock contrast. With the exact actual \(W_2=S_2\) row,
\[
 W_2\Phi_\tau=R_{\mathrm{scalar}}L_\tau+\chi D_\tau,\qquad
 R_{\mathrm{scalar}}=W_2C^7,\quad \chi=(W_2)_{d_2'} .
\]
The two old rough/e directions are separately accounted for by the exact zero support in \(S_2\), not a clock substitution. The pure eight-bush isolates the first coordinate. The verified actual size-eight unary twin has nonzero contrast and supplies the second independent direction. The checker evaluates the identity on all 200 actual through-eight profiles.

\(W_3\) kills V6 and reads two truly independent V7 coordinates, the two original V6-null unit taps \(\tau_{d_2},\tau_{d_3}\). This follows from the genuinely full first fourteen V7 columns and first twelve V6 columns. It cannot see the rough copy because the actual twins agree through V7. The independent original checker confirms the resulting \(W_3\) formula on all 85 through-seven profiles. Outward guarded coordinate values, rounded:

| Actual coordinate | Value |
|---|---:|
| \(R_{\mathrm{scalar}}\) | \(+9.2670008774\cdot10^{-7}\) |
| \(\chi\) | \(+3.4026202181\cdot10^{-5}\) |
| \(W_3\) coefficient of the \(d_2\) unit | \(-4.4889250679\cdot10^{-5}\) |
| \(W_3\) coefficient of the \(d_3\) unit | \(+1.5304388009\cdot10^{-7}\) |
| \(W_3 C^6\) | \(-3.4078436290\cdot10^{-8}\) |

## Complete actual recurrence

Let \(r_p\) be the first-Beta residual at size eleven, and \(r_b\) ordinary size twelve. Flat roots, including two size-five children, are already exact due to the paid \(H\) and \(H^2\) moments. In a nonflat root there is a single child of size \(k\ge6\); other children normally contribute their honest joint clock power. The exceptional ordinary root with children of sizes six and five is also covered: the size-five child may carry the true \(H\) mode. But \(A\Phi_\tau\) for the size-six child is degree at most six on the effective scalar sites; all later source changes are V6-null and the rough copy agrees on this read. Thus its product with \(H\) has degree at most eleven. The actual ordinary reference kills it since \(H\) is zero at the reference roots and its physical value at the e hole and final endpoint is zero. This justifies using the pure clock factor even in this exceptional mixed pair.

Let \(G_j(\tau)\) adjoin \(j\) leaves to the root of \(\tau\). For first-Beta size eleven let \(j=10-k\). The top coefficient \(-1/(j+2)\) of \(T_{j+1}\), the true lower p moments and \(Q_j=pC^jA\) give
\[
 r_p(t)=k W_j\Phi_\tau-\frac{k}{j+2}r_p(G_{j+1}(\tau)).
\]
The inner tree has strictly smaller largest child, so this terminates at the paid flat base. For ordinary size twelve use \(j=11-k\) and \(bC^jA=p-\sum_{i<j}Q_i\):
\[
 r_b(t)=\frac{k}{j+1}r_p(G_j(\tau))-k\sum_{i<j}W_i\Phi_\tau .
\]
This includes \(j=0\) (unary case). The exact source ranges leave only \(W_2\) on size eight and \(W_3\) on size seven; the actual \(W_4|_{V_6}=0\) comes from the virtual B6 prefix.

The independent original census checked the four-coordinate recurrence on all **4,766** size-twelve roots. The selected modes separate on 1,495, 624, 1,680 and 1,680 trees, with max absolute individual contributions approximately \(0.7158102844,\ 0.3260527683,\ 0.09249356845,\ 0.03446771190\), respectively. These are maxima in the declared normalization, not shares of a total; modes can cancel. There are 2,551 separated total residuals. The first size-twelve failure (seven-bush with four leaves) is exactly \(-7W_3C^6\), with no W2 or twin term; its two \(W_3\) modes contribute approximately \(+1.9190750\cdot10^{-6}\) and \(-1.6805259\cdot10^{-6}\). The eight-bush with three leaves isolates \(-8R_{\mathrm{scalar}}\), without a physical twin term.

## Scalar obstruction in the regular four-tail chart

The scalar degree-seven read has the exact factor
\[
 R_{\mathrm{scalar}}=\xi\,\frac{3\lambda^2(v-a)}{2D},
 \qquad D=(1-v)(1+2\lambda)-3\lambda(1-a)
\]
in the guarded adjacent barycentric two-echo family. This is the effective cubic coefficient of \(S_2/\nu\), namely \(\xi[\rho_2-\rho B_2(v)-1/2-\gamma(1/3+(v+a)/2)]\). Use its exact three-site barycentric formula \(\rho_2=\rho-2\mu[1+\gamma(1+a)]\), with \(\gamma=(1+3\lambda)/(1-a)\), \(\mu=\lambda(1-a)/D\) and \(\rho=\gamma(1+3\mu)/(1-v)\). The factor simplifies exactly over the rationals. A split change or the free late quadratic value cannot make it zero: a pure bush has identical values at coincident clocks. Thus the next constructive change needs to alter the scalar tail geometry as well as address the genuine W3 quotient, not only retune the actual twin.

## Replay

~~~sh
python3 -B decompose.py
sha256sum -c MANIFEST.sha256
~~~

Keep the adjacent mixed-twin eleven packet and its dependencies. The replay builds actual original leaf-graft profiles and checks the recurrence and rational factor independently of the positive order-eleven freeze.
