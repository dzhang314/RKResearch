# Centered cubic and incoming-pole composition for two late nonzero doubles

**Theorem.** In a six-stage explicit tableau of scalar homogeneous order six over an ordered field with clocks \((0,\operatorname{perm}(r,q,z),d,x)\), where the distinct nonzero \(r,q\) are the doubled clocks \(\{d,x\}\) and \(z\) is singleton, \(z\) cannot occupy any of the three early nonzero positions. This rules out two different nonzero repeated clocks in the last two stages. It does not exclude a penultimate singleton.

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

The exact checker computes the two rational numerator degrees \((10,40)\) for singleton first and \((20,100)\) for singleton middle. In each case their polynomial gcd over \(\mathbb Q\) is 1. Consequently neither placement can satisfy both necessary equations. The checker does not enumerate clock values, root assignments, or numerical approximations. It uses the same exact arithmetic for the last position below.

## Singleton last

The remaining early order is \((r,q,z)\), so the clocks are \((0,r,q,z,d,x)\) with \(\{d,x\}=\{r,q\}\). The calculation treats both orders of the terminal doubles, including \(b_5=0\).

Use the centered cubic formulas and the polynomial \(f_v\) above. They use the existing pair weights \(W_{ij}\) and clock masses \(m_j\) with singleton clocks \(0,z\). Write \(U_z=W_{0z}/m_z,\ J=a_{42},\ H=a_{43}=z-U_z-J,\ G=a_{32}\). Gauge the two equal-clock fibers to set \(b_6=a_{65}=1\), and write \(t=b_5\). This is possible by the full adjacent tall path even when \(t=0\). It does not change the first four rows.

### A quadratic and a linear relation from the same centered cubic

Center at \(q\). The surviving order is \((0,r,z,r)\), with first origin tap \(a_{21}=r\) and singleton tap \(J\). Formula (2) above is quadratic in \(J\), with leading coefficient \(-m_z(r-q)^2(z-q)\ne0\). Use its monic quotient; this is a two-dimensional algebra over the clock algebra.

Center at \(r\) instead. The surviving order \((0,q,z,q)\) gives, with \(\sigma_j=j-r\),
\[
 A(q-G)+B=0,\quad
 \begin{cases}
 A=\sigma_0\sigma_q\sigma_z m_z H+\sigma_0\sigma_q^2 W_{qq},\\
 B=(W_{qz}-m_zH)
      (\sigma_0\sigma_z\sigma_q U_z+\sigma_q^2\sigma_z H)-(1/2-r)^3/6 .
 \end{cases}
\]
The first \(q\) is stage 3, so the normalized incoming root \(\eta\) there satisfies \(f_r(\eta)=0\) and \(G=-q(q-r)/(r\eta)\). Multiplying the centered equation by \(\eta\) gives
\[
 P_0+P_1\eta=0,\qquad P_0=Aq(q-r)/r,\quad P_1=Aq+B .
 \tag{6}
\]
No division by \(A,P_1,W_{qq}\), or a weight split is made.

### The terminal tail and the same variables

The \(d\)-pole tail has root \(\lambda=(x-d)t\) of \(f_x\). The tall path gives \(t=720rGHV\), where \(V=t a_{54}\) is fixed by the singleton pair:
\[
 V=W_{qz}-m_z H\quad\text{if }d=q,\qquad
 V=W_{rz}-m_z J\quad\text{if }d=r .
\]
Therefore \(\eta\lambda=\Omega=-720(x-d)q(q-r)HV\). In particular this is valid when \(t=\lambda=0\).

Write \(f_j(u)=u^3+\alpha_j u^2+\beta_j u+\gamma_j\). Multiply \(f_x(\lambda)=0\) through by \(\eta^3\) and reduce by \(f_r(\eta)=0\). The result is \(Q_0+Q_1\eta+Q_2\eta^2=0\), with
\[
 Q_0=\Omega^3-\gamma_x\gamma_r,\qquad
 Q_1=\alpha_x\Omega^2-\gamma_x\beta_r,\qquad
 Q_2=\beta_x\Omega-\gamma_x\alpha_r .
\]
Combining this with (6) gives the necessary expression
\[
 Q_0P_1^2-Q_1P_1P_0+Q_2P_0^2=0. \tag{7}
\]
It holds even when \(P_1=0\), since then the actual root forces \(P_0=0\). This uses the two centered cubics and one scalar tail, not a search over pole-root allocations.

### Exact norms

First take the monic cubic norm of (6) modulo \(f_r\). For this linear element it is \(P_0^3-\alpha_r P_0^2P_1+\beta_r P_0P_1^2-\gamma_rP_1^3\). For this norm and for (7), take the norm in the monic \(J\)-quadratic, then the norm interchanging \(q,z\) in \(q^2-S(r)q+T(r)\). No norm assumes irreducibility: at the actual clock and tap values a zero element under evaluation makes the multiplication determinant zero. In particular the \(J\)-quadratic leading coefficient is nonzero also after \(q,z\) are exchanged, by distinct clocks and the shifted Gram nonzero singleton mass. All other clock denominators are the same paid \(\Delta,N',r\), clock differences, and the singleton mass as above. Neither late output weight nor a cubic root is inverted in the calculation.

The two rational numerators have degrees \((104,148)\) when \(x=r\), with gcd 1, and degrees \((104,140)\) when \(x=q\), with monic gcd
\[
 (50r^4-120r^3+105r^2-40r+6)/50 .
\]
The latter quartic is \(5\Delta(r-q)(r-z)\ne0\), so both cases are impossible. The checker reuses the same pair weights and the same exact rational quadratic and cubic norm code.
