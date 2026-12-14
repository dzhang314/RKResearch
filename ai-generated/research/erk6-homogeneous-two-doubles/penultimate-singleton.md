# The final two-double branch: a penultimate singleton

**Theorem.** Over an ordered field, a six-stage explicit tableau of scalar time-dependent homogeneous order six with four clocks, two doubled, and no clock 1 cannot end at a nonzero repeated clock \(x\) preceded by a singleton \(a\). Together with the [other two-double exclusions](README.md), this rules out four clocks with two doubles. The independent tripled-clock exclusion then leaves at least five distinct abscissae. Neither result rules out six stages.

Let \(d\) be the other double (possibly zero) and \(b\) the other singleton. Use \(W_{ij}\) for unordered pair-path weights and \(m_i\) for clock masses. They are known by the pair Gram formula with singleton clocks \(a,b\). At the penultimate singleton,
\[
 b_5=m_a,\qquad b_6a_{65}=m_a(1-a),\qquad
 m_a a_{5,\operatorname{first}(x)}=W_{ax}-m_a(1-a),\qquad
 m_a a_{5,\operatorname{stage}(b)}=W_{ab}.
 \tag{1}
\]
The first two identities are quadrature and the vanishing singleton residual \(r_5=0\). The pair \(a,x\) has exactly the early \(x\) tap and the terminal outgoing contribution, giving the third. The adjacent tall path makes \(m_a(1-a)\ne0\).

## One centered cubic on the retained four stages

Center the scalar test at \(d\), writing \(\rho_j=j-d,\ T_a=W_{ax}-m_a(1-a)\), and
\[
 C=\rho_a\rho_x(1-a)(W_{ab}\rho_b+T_a\rho_x).
\]
Both copies of \(d\) vanish from the test. The retained order is \((b,x,a,x)\) or \((x,b,a,x)\). If \(b\) is first, let \(U=a_{\mathrm{first}(x),b}\); if \(x\) is first, let \(U=a_{b,\mathrm{first}(x)}\). The exact cubic coefficient in the rate amplitude is
\[
 C+
 \begin{cases}
 U\rho_b\rho_x(\rho_a T_a+\rho_x W_{xx}),&b\prec x,\\
 U\rho_b\rho_x\{\rho_a W_{ab}+\rho_x(W_{xb}-m_b U)\},&x\prec b .
 \end{cases}
 =(1/2-d)^3/6 . \tag{2}
\]
Indeed the two paths through \(a\) and the final \(x\) give \(C\). Of the other two paths, the repeated \(x\) edge carries \(W_{xx}\) in the first order. In the second order, the late \(x\)-edge from \(b\) carries \(W_{xb}-m_bU\). Thus (2) is linear or quadratic in one visible early tap and does not require a late gauge.

## The same finite clock calculation

The simple pole at \(a\) has tail root \((x-a)/(1-a)\). Write \(S=(12x^2-15x+4)/\Delta,\ T=(15x^2-20x+6)/(5\Delta)\), with \(\Delta=10x^2-12x+3\ne0\) from four-clock quadrature. The remaining two nonzero clocks are \(a,B=S-a\) and \(a^2-Sa+T=0\); if \(d=0\), \(B=b\), otherwise \(B=d\). The complement polynomial at \(a\) is \((1-xZ)^2(1-BZ)^e\), with \(e=1\) for \(d=0\) and \(e=2\) otherwise. The checker forms the exact resultant in \(a\) of \(5\Delta(a^2-Sa+T)\) and \(\Delta^e(1-a)^4\,720Q_a((x-a)/(1-a))\). It is
\[
\begin{cases}
 -5(x-1)^2\Delta^2 D_4 P_4P_8,&e=1,\\
 -25(x-1)^2\Delta^4 D_4 P_{14},&e=2,
\end{cases}
\qquad D_4=50x^4-120x^3+105x^2-40x+6 .
\]
The common factors are nonzero: \(x\ne1\) by hypothesis, \(\Delta\) is paid, and \(D_4=5\Delta(x-a)(x-B)\) by the node formulas. The explicit primitive factors \(P_4,P_8,P_{14}\) are recorded in the checker, which establishes irreducible reductions of their stated degrees at primes \(11,61,47\), respectively. In each characteristic-zero field \(\mathbb Q[x]/P_j\), reduce the tail equation in the monic clock quadratic. Its linear coefficient is a unit at the selected prime (see the exact lifting justification below), so it determines \(a\) uniquely as minus constant divided by linear coefficient.

At the \(a\)-pole the normalized incoming polynomial is
\[
 Y_5(u)=\frac{(1+u)Q_a(u)}
 {Q_a(0)\,[1+(1-a)u/(a-x)]}, \qquad f_3=[u^3]Y_5 .
 \tag{3}
\]
Its cubic coefficient supplies one common check whenever stage 3 is \(x\) or \(b\), because (1) then fixes \(a_{53}\). Let \(u_0,v_0,w_0\) denote the early clocks \(c_2,c_3,c_4\), and \(G=a_{32},J=a_{42},H=a_{43}\). At the \(a\)-pole, the squared-term coefficients of stages 3 and 4 are
\[
 Y_{32}=\frac{G u_0}{a(a-u_0)},\qquad
 Y_{42}=\frac{J u_0}{a(a-u_0)}
       +\frac{H}{a-v_0}\left(\frac{v_0-G}{a}+\frac{G}{a-u_0}\right).
\]
By the full tall path, \(720m_a(1-a)u_0 G H a_{54}=1\). Therefore the incoming cubic condition, with \(a_{54}\) eliminated, is the one equation
\[
 720m_a(1-a)u_0 G H
   \left(f_3-\frac{a_{53}Y_{32}}{a-v_0}\right)-\frac{Y_{42}}{a-w_0}=0 .
 \tag{4}
\]
This is an equation in the first four rows only; the checker uses (4) without dividing by an early tap.

## The residual tests, with no tableau solve

Use the equal-clock affine similarity on the early \(d\)-fiber to set its earlier-to-later tap to 1 when needed. Its pair weight \(W_{dd}\) is nonzero in the clock field by the checked unit reductions. Thus the later \(d\)-row has weight \(W_{dd}\).

If \(d\ne0\), \(b=0\) is the initial singleton and (2) determines the early \(x\)-to-origin tap \(U\) linearly:
- If the first \(x\) is stage 2, \(U=x\), contradicted by the clock calculation.
- Put \(D_{\rm col}=W_{xd}-m_d(1-d)+W_{dd}+W_{ad}\). Aggregating the \(d\)-columns shows \(D_{\rm col}\) is exactly the weight of edges from an early \(x\) to a later \(d\), not the reverse. If the first \(x\) is stage 4, this must be zero and is not.
- If the first \(x\) is stage 3, the early order is \(d,x,d\). The gauge gives \(J=1\), and \(G=x-U,\ H=D_{\rm col}/W_{dd}\). This violates (4) with \(a_{53}=(W_{ax}-m_a(1-a))/m_a\).

If \(d=0\), the second origin is stage 3 or 4, because the tall path makes \(c_2\ne0\). If it is stage 3, gauge \(a_{31}=1\) so \(G=-1\). In early order \(x,0,b\), the singleton-origin pair fixes \(a_{42}=b-W_{0b}/m_b\), violating the quadratic form of (2). In order \(b,0,x\), the same pair requires \(W_{0b}=m_b b-W_{00}\), and fails.

If the second origin is stage 4, gauge \(a_{41}=1\) so \(J+H=-1\). In early order \(b,x,0\), the linear form of (2) gives \(G=U\), and \(J=(W_{0b}-m_b b)/W_{00}\); the common check (4) fails with the fixed early-\(x\) tap from (1). In order \(x,b,0\), the quadratic form of (2) is a monic equation after division by its nonzero leading coefficient \(-m_b b x^2\) in \(G\). The pair \(W_{0b}=m_b(b-G)+W_{00}H\) gives \(H=(W_{0b}-m_b(b-G))/W_{00}\) and \(J=-1-H\). The residual of (4) with \(a_{53}=W_{ab}/m_a\) has nonzero norm in that quadratic algebra. Thus every placement fails, using a single cubic coefficient check when the simple pairs alone do not suffice.

## Why the finite reductions certify characteristic zero

For each \(P_j\) the script checks polynomial content 1 and an irreducible reduction of the **same degree**. The leading coefficient is a unit at its selected prime, so make \(P_j\) monic over \(\mathbb Z_{(p)}\). Gauss' lemma gives irreducibility over \(\mathbb Q\). The monic quotient over \(\mathbb Z_{(p)}\) is finite free and has the indicated finite residue field. Whenever a denominator has a nonzero residue there, its multiplication determinant is a unit in \(\mathbb Z_{(p)}\), so the denominator is already a unit in this finite free algebra. For inverses in the monic clock quadratic, the script uses the multiplication norm in that quadratic; checking this norm in the finite residue field proves the same unit statement even if the quadratic splits. The only further algebra is the monic early-tap quadratic; its leading coefficient is checked invertible and the residual's nonzero reduced norm proves its exact characteristic-zero norm is nonzero. Thus a claimed root, in any ordered field, cannot turn the residual into zero. No global unit or rational integrality assumption on a tableau is made, and no identity is inferred merely from reducing to zero at one prime.

All divisions used in the checks go through these unit checks, including clock reconstruction, \(Q_a(0)\), masses, \(W_{dd}\), the coefficient solving the linear form of (2), and the leading coefficient of its quadratic form. The symbolic resultant equalities are checked over \(\mathbb Q\), while finite reduction is used only to certify nonvanishing and irreducibility. The checker reuses the already exact field/pair helpers in the consecutive-repeat script. This is a characteristic-zero argument with ordered-field scope as stated, not a claim that the tableau equations fail in the selected finite characteristics.
