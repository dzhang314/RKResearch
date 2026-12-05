# Improved quadratic leading constant while retaining exact order four

Let \(\delta_4(R)\) be the minimum of the largest factorial-cleared order-five residual over real five-stage explicit tableaux with **all eight order conditions through order four exact**, and coefficient cap \(R\ge1\). Thus the residual is
\[
 \delta\coloneqq\max_{|t|=5}|t!\,\mathbf b^T\boldsymbol\Phi_t(A)-1|
\]
and the actual coefficient size \(M\) is the maximum of 1 and the absolute values of the entries of \(A,\mathbf b\).

The universal quadratic lower proof gives \(\delta_4(R)\ge K R^{-2}\) for some \(K>0\). The previously optimized exact-H subfamily (twelve exact conditions) had sharp leading constant \(7/96+17\sqrt6/576\approx0.1452106\). Relaxing its extra four conditions, but still requiring exact order four, gives a much smaller constant.

**Theorem.**
\[
 \boxed{\displaystyle
 \limsup_{R\to\infty}R^2\delta_4(R)
       \le\frac{41}{4176}+\frac{\sqrt6}{261}
       =0.0192030258344183\ldots .}                               \tag{1}
\]
This is achieved by an explicit algebraic one-parameter family. Eight lower-order identities and one order-five identity are exact on the family. Its other eight order-five residuals have specified leading rates; the four unary-root ones need no longer vanish.

The constant in (1) is an upper bound for the whole exact-order-four class (and hence also for the unrestricted class). It is not yet proved optimal in those larger classes. We prove a restricted minimax property of the perturbation parameters on this particular limiting branch.

## 1. Parametrizing exact order four and the additional moments

We first give a rational reconstruction from seven parameters, in a region where its displayed denominators are nonzero. This is used only to construct examples, not to assume genericity in a global lower proof.

Let
\[
 \mathbf c=A\mathbf1=(0,u,v,k,w)^T,\quad C=\operatorname{diag}(\mathbf c),
 \quad\mathbf d=A\mathbf c=(0,0,D,E,F)^T.
\]
Throughout, vector powers are entrywise. Choose parameters \(u,v,k,w,a,s_2,\chi\), and define
\[
\begin{gathered}
 U\coloneqq2-4u-a,\quad D\coloneqq v(v-u)/a,\\
 B\coloneqq\frac{a(s_2-v/24)+(k-v)U/24}{k(k-u)(k-v)},\quad
 E\coloneqq\frac{s_2-v/24}{B(k-v)},\quad z\coloneqq\frac{\chi}{BD},\\
 p_0\coloneqq(U+u)/6,\quad q_0\coloneqq(3U+4u)/24,\quad
 T\coloneqq1/4-(u+v)/3+uv/2,\\
 \rho\coloneqq\frac{3U+4u-4w(U+u)}{U}.
\end{gathered}
\tag{2}
\]
The roles of these parameters are \(\chi=\mathbf b^T A^2\mathbf d\), \(s_2=\mathbf b^T AC\mathbf d\), \(B=b_5a_{54}\), \(z=a_{43}\). The other symbols parameterize the two-stage-support vector from the preceding quadratic proof.

Set the weights and remaining entries as follows:
\[
\begin{aligned}
 b_4&=\frac{B\rho}{k-w},\\
 b_3&=\frac{1/8-w/6-\rho BE}{(v-w)D},\\
 b_5&=\frac{T-b_4 k(k-u)(k-v)}{w(w-u)(w-v)},\\
 b_2&=\frac{1/2-b_3v-b_4 k-b_5 w}{u},\qquad
 b_1=1-b_2-b_3-b_4-b_5,\\
 F&=\frac{1/6-b_3D-b_4E}{b_5}.
\end{aligned}
\tag{3}
\]
Write \(\ell_3=(k/24-s_2)/[(k-v)D]\), and put
\[
\begin{gathered}
 a_{21}=u,\quad a_{32}=D/u,\quad a_{31}=v-a_{32},\\
 a_{43}=z,\quad a_{42}=(E-zv)/u,\quad a_{41}=k-a_{42}-z,\\
 a_{54}=B/b_5,\quad a_{53}=(\ell_3-b_4 z)/b_5,\quad
 a_{52}=(F-a_{53}v-a_{54}k)/u,\quad
 a_{51}=w-a_{52}-a_{53}-a_{54}.
\end{gathered}
\tag{4}
\]
All other entries are zero. In particular the row sums are \(0,u,v,k,w\), and the entries of \(\mathbf d\) are indeed \(0,0,D,E,F\).

### Lower-order identities

We show that every reconstruction (2)–(4) with its denominators nonzero has exact order four.

By (3), \(\mathbf b^T\mathbf1=1\), \(\mathbf b^T\mathbf c=1/2\), \(\mathbf b^T\mathbf d=1/6\), \(\mathbf b^T C\mathbf d=1/8\). For the remaining pure-power moments, use
\[
                 \mathbf P=\mathbf c^2-u\mathbf c-a\mathbf d .
\]
Since \(v(v-u)=aD\), this vector is supported only at stages four and five. Its fourth component \(J=k(k-u)-aE\) satisfies \(BJ=U/24\) by (2). Also \(A\mathbf P=a_{54}J\mathbf e_5\). Write \(p=\mathbf b^T\mathbf P,\ q=\mathbf b^T C\mathbf P\). The formula for \(b_4\) in (3) gives
\[
 q-wp=(k-w)b_4J=q_0-wp_0.
\]
The polynomial \(f(x)=x(x-u)(x-v)\) has \(\mathbf b^T f(\mathbf c)=T\) by the formula for \(b_5\). Since \(f(\mathbf c)=(C-vI)(a\mathbf d+\mathbf P)\),
\[
 T=a(1/8-v/6)+q-vp
   =a(1/8-v/6)+q_0-vp_0 .
\]
The last equality follows directly from (2). Subtracting, and using \(w\ne v\), gives \(p=p_0,q=q_0\). Consequently
\[
\begin{aligned}
 \mathbf b^T\mathbf c^2
   &=u/2+a/6+p_0=1/3,\\
 \mathbf b^T\mathbf c^3
   &=u/3+a/8+q_0=1/4.
\end{aligned}
\]

The row \(\boldsymbol\ell^T=\mathbf b^TA\) has \(\ell_5=0,\ \ell_4=B,\ \ell_3=(k/24-s_2)/[(k-v)D]\). By (2),
\[
 \boldsymbol\ell^T\mathbf d=\ell_3D+BE=1/24,\qquad
 \boldsymbol\ell^T C\mathbf d=v\ell_3D+kBE=s_2 .
\]
Finally \(\boldsymbol\ell^T\mathbf P=BJ=U/24\) and \(\boldsymbol\ell^T\mathbf c=\mathbf b^T\mathbf d=1/6\) give
\[
 \boldsymbol\ell^T\mathbf c^2=u/6+a/24+U/24=1/12 .
\]
This proves all eight lower-order conditions. The unique tall chain also gives
\(\boldsymbol\ell^T A\mathbf d=BzD=\chi\) exactly.

### Order-five moments

The other seven (besides the prescribed \(s_2,\chi\)) are determined as follows, except that we will separately impose the square moment. For the two remaining unary-root ones, put
\[
\begin{aligned}
 s_1=\mathbf b^T A\mathbf c^3
    &=(u+v)/12-uv/6+a(s_2-v/24)+(k-v)U/24,\\
 s_3=\mathbf b^T A^2\mathbf c^2
    &=u/24+a\chi.
\end{aligned}
\tag{5}
\]
The first formula follows by applying the polynomial \(f\) to the row \(\boldsymbol\ell\); \(A^2\mathbf P=0\) gives the second.

For the other nonsquare order-five moments define
\[
\begin{aligned}
 m_{AD}=\mathbf b^T CA\mathbf d&=w/24+\rho\chi,\\
 m_{A2}=\mathbf b^T CA\mathbf c^2&=u/8+a m_{AD}+wU/24,\\
 m_{2D}=\mathbf b^T C^2\mathbf d&=(v+w)/8-vw/6+\rho(s_2-v/24),\\
 m_4=\mathbf b^T\mathbf c^4&=u/4+a m_{2D}+(k+w)q_0-kw p_0 .
\end{aligned}
\tag{6}
\]
For the first use the two-stage support of \(A\mathbf d\); for the second use \(A\mathbf P=a_{54}J\mathbf e_5\). The third follows by pairing \((C-vI)(C-wI)\mathbf d\), supported only at stage four. The last uses \(C^2\mathbf P=(k+w)C\mathbf P-kw\mathbf P\).

These are exact rational identities on the reconstructed tableaus. Importantly, their right sides remain analytic near \(k=w=1,\ B=0\), even though (3)–(4) individually have singular coefficients there.

## 2. Impose the square moment by a nonsingular scalar equation

The remaining moment is \(\mathbf b^T\mathbf d^2\), whose order-five target is \(1/20\). We choose the parameters so it holds exactly too.

The two-stage square identity from the universal quadratic proof gives this conveniently without expanding a large rational tableau expression. Set
\[
\begin{gathered}
 j=q_0-wp_0,\qquad S=(k-w)T-24B j f(k)/U,\\
 H=\frac{(kp_0-q_0)^2 f(w)-(q_0-wp_0)^2 f(k)}{k-w},\\
 m^\ast=m_4-u/2+u^2/3-2a m_{2D}+u a/4+a^2/20 .
\end{gathered}
\tag{7}
\]
Here \(H\) is a polynomial in \(u,v,k,w,p_0,q_0\): the numerator vanishes identically at \(k=w\), and the quotient is taken as the polynomial extension. Thus it can also be evaluated at \(k=w=1\).

In the actual tableau, the two-stage identity (from the support of \(\mathbf P\)) is
\[
 UjT/24=B\bigl((\mathbf b^T\mathbf P^2)S-H\bigr).
\]
Also \(S=(k-w)b_5 f(w)\ne0\) whenever its indicated factors are nonzero. It follows that imposing the scalar equation
\[
                       UjT/24-B(m^\ast S-H)=0                    \tag{8}
\]
gives \(\mathbf b^T\mathbf P^2=m^\ast\) for the reconstructed tableau. Expanding \(\mathbf P^2=(\mathbf c^2-u\mathbf c-a\mathbf d)^2\) and using (5)–(6) and the lower identities shows that this is equivalent to \(\mathbf b^T\mathbf d^2=1/20\), as long as \(a\ne0\). Equation (8) is analytic at the limiting singularity because it has no \(B\) or \(k-w\) in its denominator.

We now specify the approaching branch. Let
\[
 u_0=(6+\sqrt6)/10,\qquad v_0=(6-\sqrt6)/10,\qquad
 Z=10uv-5u-5v+3 .
\]
For a small parameter \(\varepsilon>0\), put
\[
 \begin{gathered}
 Z=\varepsilon,\qquad
 u=(\varepsilon+5v-3)/(10v-5),\qquad h=\lambda\varepsilon^2,\\
 k=1+\kappa h,\quad w=1+(\kappa+1)h,\quad
 a=2-5u+\alpha h,\quad s_2=1/40+\varphi h,\quad
 \chi=1/120+\psi h ,
 \end{gathered}
 \tag{9}
\]
where \(\lambda>0,\kappa,\alpha,\varphi,\psi\) are fixed scalars to be chosen below. The only remaining unknown is \(v\).

At \(\varepsilon=0\), \(B=Z/[60(1-u)(1-v)]=0\) along \(Z=0\), \(U=u\), and \(j=-u/24\). Thus the limiting equation (8) is \(-u^2T/576=0\), with
\[
 T\big|_{u=(5v-3)/(10v-5)}
       =-\frac{10v^2-12v+3}{60(2v-1)} .
\]
It has a simple zero at \(v=v_0\), and \(u_0\ne0\), \(v_0\ne1/2\). All the analytic denominators in (8)–(9) are nonzero near this root. The real implicit function theorem supplies an analytic branch \(v(\varepsilon)\) near zero satisfying (8) exactly and \(v(0)=v_0\). It is algebraic (equation (8) becomes a polynomial after clearing its nonvanishing denominators).

We check that this branch reconstructs genuine tableaux for small positive \(\varepsilon\). We have \(k-w=-h\ne0\), all clock differences appearing in (2)–(4) other than this tend to nonzero limits, and \(u,a,D,U\) also have nonzero limits. From (2), (9),
\[
 B=\frac{Z/60+O(h)}{(1-u)(1-v)+O(h)},\qquad B/\varepsilon\to1/6 ,
 \tag{10}
\]
using \((1-u_0)(1-v_0)=1/10\). Hence \(B\ne0\). Also \(\rho\to-1\), so
\(\varepsilon b_4\to1/(6\lambda)\). The formula for \(b_5\) in (3) gives
\(\varepsilon b_5\to-1/(6\lambda)\), thus \(b_5\ne0\). Finally \(f(w)\to1/10\ne0\), so \(S=(k-w)b_5 f(w)\ne0\). All divisions in (2)–(4) and the square-condition argument are justified. In particular the reconstruction satisfies exact order four and \(\mathbf b^T\mathbf d^2=1/20\) on the actual algebraic family, not just to leading order.

## 3. Optimize the eight remaining leading residuals

Let \(r_1,\ldots,r_8\) denote the leading rates of the factorial-cleared residuals after division by \(h\), in the order
\[
 20s_1-1,\quad40s_2-1,\quad60s_3-1,\quad120\chi-1,\quad
 30m_{AD}-1,\quad15m_{A2}-1,\quad10m_{2D}-1,\quad5m_4-1 .
\]
At \(h=0\), the analytic right sides of (5)–(6) have zero residuals identically in \(u,v\), not just at \(u_0,v_0\). Therefore their leading rates on (9) are obtained by differentiating in \(h\) at fixed \(u,v\), and then substituting \(u_0,v_0\). This is unaffected by the \(O(\varepsilon)\) motion of the clocks along the implicit branch.

For example the first six leading rates are
\[
\begin{aligned}
 r_1&=-(2\alpha+(600u_0-240)\varphi-5\kappa u_0)/6,\\
 r_2&=40\varphi,\\
 r_3&=(\alpha-(600u_0-240)\psi)/2,\qquad r_4=120\psi,\\
 r_5&=-3(40\psi+\kappa+1)/4,\\
 r_6&=(-\alpha+(600u_0-240)\psi+(20u_0-6)(\kappa+1))/8 .
\end{aligned}
\tag{11}
\]
The exact replay differentiates all eight expressions (5)–(6).

Set
\[
 \zeta=\frac{8+\sqrt6}{58}
       =\frac{20u_0-6}{100u_0-24},\qquad
 \kappa=-5\zeta,\quad \alpha=-5u_0\zeta,\quad
 \varphi=-\zeta/40,\quad\psi=-\zeta/120 .
 \tag{12}
\]
Direct substitution gives the eight rates
\[
 \bigl(-\zeta,-\zeta,-\zeta,-\zeta,\
             4\zeta-3/4,\ \zeta,\ 3/4-4\zeta,\ \zeta/4\bigr).
 \tag{13}
\]
Their largest magnitude is exactly \(\zeta\), since
\(3/20<\zeta<1/4\). (More specifically \(4\zeta-3/4<0\) and its magnitude is smaller than \(\zeta\).)

Here is why (12) is the minimax balance on this branch. Put \(g=20u_0-6>0,\ a_0=2-5u_0<0\), and \(q=g/(5u_0)>1/2\). From (11),
\[
 \alpha=2r_3-a_0 r_4,\quad
 5u_0\kappa=6r_1+4r_3-3a_0r_2-2a_0r_4,\quad
 8r_6=-2r_3+g(\kappa+1).
\]
Eliminating \(\kappa,\alpha\) gives
\[
 g=-6q r_1+3a_0q r_2+(2-4q)r_3+2a_0q r_4+8r_6.
 \tag{14}
\]
The coefficients of the first four rates are negative. Their absolute values together with the last coefficient sum to
\(8+6q-3a_0q+4q-2-2a_0q=100u_0-24\).
Thus, regardless of the four fixed perturbation parameters in (9),
\(\max_i |r_i|\ge g/(100u_0-24)=\zeta\). The choices (12) make (14) sharp and all the other rates remain smaller by (13). This proves a restricted leading minimax property for this normalized clock separation and this limiting branch, not for all possible tableaus.

## 4. Coefficient-size balance and the improved constant

The small changes in (9) leave the leading row-four growth constants of the earlier H family unchanged. Specifically define
\[
 D_0=\frac{v_0(v_0-u_0)}{2-5u_0},\quad
 z_0=\frac1{20D_0},\quad E_0=\frac{3-5v_0}{20(1-v_0)},\quad
 y_0=(E_0-z_0v_0)/u_0.
\]
By (10) and (2)–(4),
\[
\begin{aligned}
 \varepsilon(a_{41},a_{42},a_{43})&\to(-y_0-z_0,y_0,z_0),\\
 \varepsilon(a_{51},a_{52},a_{53},a_{54})&\to(-y_0-z_0,y_0,z_0,0),\\
 \varepsilon\mathbf b&\to(0,0,0,1/(6\lambda),-1/(6\lambda))^T .
\end{aligned}
\]
For the last row, \(b_3,\ell_3\) are bounded by (2)–(3), \(b_4/b_5\to-1\) implies \(\varepsilon F\to E_0\), and (4) gives the displayed limits. The same cancellation in the first moment yields \(\varepsilon b_2,\varepsilon b_1\to0\). The first three rows remain bounded.

By exact radical calculation, \(A_0=\max(|z_0|,|y_0|,|y_0+z_0|)=1/3+\sqrt6/8\). Therefore
\[
 \varepsilon M\to\max(A_0,1/(6\lambda)),\qquad\delta/h\to\zeta .
\]
Choose the balanced \(\lambda=1/(6A_0)\). Then
\[
                 \delta M^2\longrightarrow
            \zeta\lambda A_0^2=\frac{A_0\zeta}{6}
                        =\frac{41}{4176}+\frac{\sqrt6}{261}.
\]
As before, for a coefficient cap \(R\), take \(\varepsilon=(1+\eta)A_0/R\) for fixed \(\eta>0\); the constructed tableaus are feasible for all sufficiently large \(R\). Taking the upper limit and then \(\eta\to0\) proves (1).

The proof uses the same algebraic two-point identity that supplied the universal quadratic obstruction, now as a way of imposing the remaining square moment while relaxing the other identities. The resulting construction is still exact order four, even though the smallest achievable largest residual among its relaxed order-five conditions is much smaller than in the more constrained H family.

## Verification and scope

The exact replay `verify.py` verifies the analytic base residuals, the polynomial two-stage quotient and simple implicit-function root, differentiates all eight rate formulas, checks (13)–(14) exactly in the quadratic field, and verifies the radical constant. It also replays five rational tableaux with nearby rational perturbation parameters and rational bisection of (8), evaluating every rooted-tree order condition through order five in exact fractions. All eight lower-order conditions and both selected unary-root moments hold exactly in those replays. The square residual is very small but need not be exactly zero in them; exact zero was proved for the algebraic IFT branch above. These rational examples have \(\delta M^2\) tending to about \(0.02013\), rather than (1), because their rational parameters differ slightly from the optimized ones.

An independent worker audited the exact lower-order reconstruction, square-moment identity and implicit-function denominators, all rate normalizations and coefficient-growth limits; no gap was found. This is a written algebraic construction and exact replay, not a Lean formalization or a claim about the sharp global constant in the larger exact-order-four or unrestricted class. The ordinary stage-count threshold remains unchanged. No conclusion about practical roundoff error follows solely from this improved coefficient-size/residual product.
