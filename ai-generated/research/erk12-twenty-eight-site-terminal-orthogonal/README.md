# The last-clock obstruction excludes both exterior exits off the exceptional forward clock

This completes the **regular \(d\ne d_*\)** branch of the [8-forward / 5-reverse / 8-site real order-twelve splice](../erk12-twenty-eight-site-eight-front-five-reverse/README.md), including arbitrary signed scalar weights and exterior scalar clocks. The remaining special forward clock is the unique real root \(d_*\in(1.175,1.176)\) of \(P(X)=24X^3-55X^2+40X-10\). This result is not a general 20-stage obstruction and gives no construction at \(d=d_*\). All structural hypotheses and real guards from the preceding result are unchanged.

## The proportionality multiplier is not free

Use that result's notation. The scalar degree-eleven rule has endpoints \(0,1\) and six other sites \(J\); all eight masses are nonzero. Let \(M(Y)=\prod_{i\in J}(Y-y_i)\), \(y_i=1-x_i\), and \(e\) be the site \(x_e=1\). The preceding proof gives, on the two-dimensional exact defect space \(N\), the coupled identity
\[
 \ell'(h)b+\theta_h\chi+a_hc_e=0,\qquad
 \chi(\delta)=\sum_{i\in J}\frac{\delta_i}{y_iM'(y_i)},\qquad c_e(\delta)=\delta_e .
\]
Here \(L_d\) annihilates the rank-five forward \(U\), while \(b\) is defined by \(\sum_i\lambda_i f(x_i)\delta_i=L_d(f)b(\delta)\) for \(f\in X\mathbb R[X]_{\le5}\). The two covectors \(b,c_e\) are independent: the nonzero barycentric element in \(\ker b\) has nonzero \(e\)-entry. So there is a unique \(\delta\in N\) with \(b(\delta)=1,c_e(\delta)=0\). If \(\mathsf P_i\in X\mathbb R[X]_{\le5}\) are the cardinal polynomials on the six \(x_i\), \(i\in J\), its coordinates are \(\delta_i=L_d(\mathsf P_i)/\lambda_i\).

Interpolate the prescribed values \(1/(\lambda_i y_iM'(y_i))\) in that six-dimensional space and write the answer \(K(X)=Xg(X)\). Thus \(\chi(\delta)=L_d(K)\). For every \(q\) of degree at most four,
\[
 \int_0^1 X(1-X)g(X)q(X)\,dX
  =\sum_{i\in J} \lambda_i x_i y_i g(x_i)q(x_i)
  =\sum_{i\in J}\frac{q(x_i)}{M'(y_i)}=0 .
\]
The first equality uses degree-eleven scalar exactness, including the vanishing endpoint contributions; the last uses top-coefficient interpolation (the reflected derivatives have a uniform minus sign). The interpolated \(g\) is nonzero. Hence \(g=cR_5\) for some nonzero \(c\), where \(R_5\) is the **fixed** monic degree-five orthogonal polynomial of the positive continuous measure \(X(1-X)dX\):
\[
 R_5(X)=X^5-\tfrac52X^4+\tfrac{25}{11}X^3-\tfrac{10}{11}X^2+\tfrac5{33}X-\tfrac1{132}.
\]
This also directly proves that no live eight-site degree-eleven rule with both endpoints can share any of the five nonendpoint seven-site Lobatto clocks: every interpolated value at \(i\in J\) was nonzero.

The previous terminal result already excludes \(l=e\). At the last active site \(l\in J\), \(\theta_h=-\lambda_l I_{x_l}h\,y_lM'(y_l)\). Use the interpolated value at \(l\) to determine \(c=1/(\lambda_l x_l y_l M'(y_l)R_5(x_l))\). Applying the coupled identity to the chosen \(\delta\) now gives the exact stronger requirement
\[
        x_lR_5(x_l)\,\ell'(h)=L_d(XR_5)\,I_{x_l}h .
\]
No sign of \(\lambda_l\) was used. In the fixed polynomial normalization of \(L_d\) used in the prior exact packets,
\[
 L_d(XR_5)=\frac{980d^3-1191d^2+392d-17}{44}.
\]

## Two exact polynomial exits, both excluded

Let \(H_j\) be the three scaled actual size-six source rows from the preceding proof. Denote the three exact expressions of the last displayed equality moved to the left by
\[
 F_j(x,d)=xR_5(x)\ell'(H_j)-L_d(XR_5)I_xH_j .
\]
Off the guard \(d=d_*\), the preceding proof leaves only \(x=d_*\) or \(x=d=d_\#\), where \(d_\#\) is the unique real root of \(Q(X)=48X^3-123X^2+100X-29\).

* For \(x=d_*\), use the exact cubic field \(\mathbb Q[X]/(P)\). The monic gcd in \(d\) of \(F_0,F_1\) is exactly \(d-X\); it contradicts the present \(d\ne d_*\) guard.
* For \(x=d=d_\#\), the remainder of \(F_0(X,X)\) modulo \(Q\) is
\[
 \frac{50075689785X^2-60673390364X+22360658191}{19931332608}.
\]
Its gcd with \(Q\) is one. Thus there is no simultaneous root, real or complex, in this branch.

Run **python3 -B check.py** with SymPy next to the previous forward splice packets. It verifies the fixed real polynomial moments, forms the expressions from the actual source coefficient data, and replays both exact gcds. All elimination is over rational or cubic number-field coefficients; no numerical root or tableau search is used.
