# Centered cubic and incoming-pole composition for two late nonzero doubles

**Theorem.** In a six-stage explicit tableau of scalar homogeneous order six over an ordered field with clocks \((0,\operatorname{perm}(r,q,z),d,x)\), where the distinct nonzero \(r,q\) are the doubled clocks \(\{d,x\}\) and \(z\) is singleton, \(z\) must be the last of the three early nonzero clocks. This proof excludes a first or middle singleton without distinguishing which repeat is terminal. It does not exclude a last singleton or a penultimate singleton.

Let \(W_{uw}\) be the sum of \(b_j a_{ji}\) over chronological edges \(i<j\) with unordered endpoint clocks \(u,w\). Let \(m_w\) be the sum of the output weights of stages at clock \(w\). Use the [pair Gram formula](../ERK-SCALAR-FIXED-CLOCK-POLE-TEST.md) with singletons \(0,z\). In particular \(U_z=a_{\mathrm{stage}(z),1}=W_{0z}/m_z\). For a formal rate \(\tau(t-q)\), both copies of \(q\) vanish identically, so only four stages contribute to the cubic coefficient in \(\tau\). Write \(\rho_w=w-q\) for the surviving clock values in the rate. If the retained order is \((0,z,r,r)\), with first \(r\) at stage \(i\), the cubic coefficient is
\[
 \rho_0\rho_z\rho_r\,U_z W_{rz}+
   \rho_r^2 W_{rr}\bigl((A\mathbf c)_i-q r\bigr).
 \tag{1}
\]
Indeed the two paths \(0\to z\to r\) combine with total pair weight \(W_{rz}\); the two paths through the repeated \(r\)-edge combine by the row sum. If the retained order is \((0,r,z,r)\), put \(U=a_{\mathrm{first}(r),1}\) and \(V=a_{\mathrm{stage}(z),\mathrm{first}(r)}\). The four paths give
\[
 \rho_0\rho_r\rho_z\,m_z UV+\rho_0\rho_r^2W_{rr}U+
   (W_{rz}-m_zV)(\rho_0\rho_z\rho_r U_z+\rho_r^2\rho_z V).
 \tag{2}
\]
The right-hand value in either comparison is \((1/2-q)^3/6\). These formulas do not require a gauge or nonzero outputs at either repeated clock.

Write \(s=r+q+z\). Quadrature gives \(q+z=S(r)=(12r^2-15r+4)/\Delta\), \(qz=T(r)=(15r^2-20r+6)/(5\Delta)\), where \(\Delta=10r^2-12r+3\ne0\). This is the same distinct four-clock elimination: if \(\Delta=0\), Cramer's relation gives \(12r^2-15r+4=0\), and their linear combination gives \(r=2/3\), contrary to \(\Delta=-5/9\). For either repeated clock \(w\), let \(v\) be the other double. At the \(w\)-pole the monic residual cubic is
\[
 f_v(u)=u^3+(14-6s-6v)u^2+(30sv-18s-54v+35)u+6sv-12s-12v+22.
 \tag{3}
\]
This is \(720Q_w(u)/u\): its complement polynomial is \((1-vZ)\prod_{j\in\{r,q,z\}}(1-jZ)\). Its factors divide into the normalized incoming quotient, the transfer with its initial \(u\) removed, and the tail. All highest coefficients have the full adjacent path as a nonzero term. In particular the incoming roots cannot be zero.

## Singleton first

Name the early order \((z,r,q)\). The singleton is stage 2, so \(W_{0z}=m_z z\). This will be the first clock-only equation. Center at \(q\) and use (1) for the first \(r\) at stage 3. Put \(D=(r-q)^2W_{rr}\) and \(M=(1/2-q)^3/6-\rho_0\rho_z\rho_r z W_{rz}\). Then \(D(A\mathbf c)_3=D q r+M\). The normalized incoming quotient at the \(r\)-pole has one root \(\eta\) of \(f_q\), and the incoming quadratic coefficient is \((A\mathbf c)_3/[r(r-z)]=-1/\eta\). Therefore
\[
 (Dqr+M)\eta+D r(r-z)=0. \tag{4}
\]
No division by \(D\) is needed.

## Singleton middle

Name the early order \((r,z,q)\). The singleton fixes \(G=a_{32}=z-U_z\), and the first \(r\) has origin tap \(r\). Center at \(q\) and use (2) with \(U=r,V=G\); this is a clock-only condition. Next center at \(r\), and put \(\sigma_j=j-r\), \(D=\sigma_q^2W_{qq}\), \(M=(1/2-r)^3/6-\sigma_0\sigma_z\sigma_q U_z W_{qz}\). Equation (1) fixes \(D(A\mathbf c)_4=U_0=D r q+M\). If \(\eta,\nu\) are the two normalized incoming roots of the \(q\)-pole, the incoming linear and cubic coefficients give
\[
 \frac{(A\mathbf c)_4}{q(q-r)}
   =\frac{z(r-z)/(Gr)-(\eta+\nu)}{\eta\nu}.
\]
For instance the cubic coefficient is \(a_{43}G r/[q(q-r)(q-z)]\), and the linear one is \(1+r a_{42}/[q(q-r)]+z a_{43}/[q(q-z)]\); eliminating the two taps gives the displayed relation. Let \(\lambda\) be the remaining root of \(f_r=u^3+\alpha u^2+\beta u+\gamma\), so \(\eta+\nu=-\alpha-\lambda\) and \(\eta\nu=\lambda^2+\alpha\lambda+\beta\). The two comparisons give a quadratic that must vanish:
\[
 G r U_0(\lambda^2+\alpha\lambda+\beta)
 -D q(q-r)\,[z(r-z)+Gr(\alpha+\lambda)]=0 . \tag{5}
\]
This is independent of whether the remaining root belongs to the transfer or the tail, and again does not divide by \(D\).

## Audited denominator guards and exact comparison

Take the norm of (4) or (5) in its monic cubic algebra by the determinant of multiplication on \(1,u,u^2\). Then take the norm in the rational quadratic algebra \(q^2-Sq+T=0,\ z=S-q\), which exchanges \(q,z\). This second norm also converts the clock-only equation for each chronology to a rational function of \(r\). Each denominator is regular at both conjugate assignments: \(\Delta\ne0\), all clocks and pairwise differences used in the denominators are nonzero, and the simple node derivatives \(N'(j)\) are nonzero. The singleton mass is nonzero in both assignments: both \(q m_q,z m_z>0\) follow by quadrature of \(t\) times a squared quadratic cardinal polynomial. The incoming leading-coefficient algebra uses \(G\ne0\) at the actual tableau by the tall path, but (5) clears \(Gr\) before taking any norm, so it does not assume the conjugate value of \(G\) is nonzero. Neither norm inverts a possibly zero weight, pairing, or residual. The monic cubic norm detects a root even when the roots are repeated.

The exact checker computes the two rational numerator degrees \((10,40)\) for singleton first and \((20,100)\) for singleton middle. In each case their polynomial gcd over \(\mathbb Q\) is 1. Consequently neither placement can satisfy both necessary equations. The checker does not enumerate clock values, root assignments, or numerical approximations.
