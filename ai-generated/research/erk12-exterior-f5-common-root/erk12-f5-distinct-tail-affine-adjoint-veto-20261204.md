# Distinct moving F5 tail cannot merge the third adjoint with the second

This is a moving-mesh statement about one proposed simplification, not an order-eleven or order-twelve exclusion. Keep the ordinary last three nonendpoint donor clocks \(t,z,v\), followed by the zero reflected endpoint, all distinct and nonzero except the endpoint. The scores of \(t,z,v\) are nonzero. Keep \(D_0=-\nu,\ D_1=-a\nu,\ D_2=-2av\nu/3\), and insist on \(N=\nu B=\eta(T-v)\nu\) with a scalar \(\eta\). No early mesh, early coefficients, or exactness degree of scalar quadrature is fixed.

Write \(p_x=\nu_x/\lambda_x,\ r_x=D_{3,x}/\lambda_x\) at a late donor \(x\). Its normalized weighted future taps \(w_i\) must obey
\[
 \sum_i T_i^j w_i=\frac{x^{j+1}}{j+1}-(1,a,2av/3)_j p_x
 \quad (j=0,1,2),\qquad
 \sum_i p_{T_i}w_i=\eta(x-v)p_x.
\]
Here the endpoint has \(p_0=0\). The one-future-receiver \(v\) column forces \(p_v=v^2/(2a)\) and \(r_v=-v^4/4\). The next literal \(z\) column forces
\[
 p_z=\frac{z^2(3v-2z)}{2av},\quad r_z=-\frac{z^2(z-2v)^2}{4},\quad
 \eta=\frac v{3v-2z}.
\]
If \(3v=2z\), then \(p_z=0\) but the left side of the \(N\) equation at \(z\) is \(9v^3/(16a)\ne0\); that case is inconsistent.

The next column \(t\) solves three pure moment equations on \(z,v,0\) and the normalized \(N\) identity above. Its remaining denominator is proportional to \(D=-3tv-vz+2z^2\). If \(D=0\), substituting \(t=z(2z-v)/(3v)\) into the \(N\) identity leaves a numerator proportional to \(z^3(z-2v)(z+v)(2z-v)^2\). Each zero gives \(z=0\), \(t=z\), \(t=v\), or \(t=0\); hence there is no distinct nonzero resonant exception.

Now let \(\ell\) be the unique affine function with \(\ell(v)=r_v/p_v,\ \ell(z)=r_z/p_z\). The literally solved \(t\)-column has the residual
\[
       r_t-\ell(t)p_t=\frac{3t^2 v(t-z)^2(t-v)}{4(-3tv-vz+2z^2)}\ne0.
\]
So the real \(D_3\) cannot collapse into the affine \(T\)-span of \(\nu\) in this chart, even by moving all the clocks and scores. This does not forbid a quadratic cofactor relation or the distinct \(N=(\beta(T-v)-\gamma\rho_v)\nu+\gamma D_3\) chart, with \(\rho_v=-av^2/2\); the latter actually adds a genuine late-shape control.

The companion SymPy calculation gives the exact identities including both singular cases, using only the three actual causal columns. No untested optimized residual is used.