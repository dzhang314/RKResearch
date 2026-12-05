# A concrete seventh-order residual gap in the exact-six seven-stage class

The global-gap theorem establishes that no sequence of seven-stage real explicit Runge–Kutta tableaux satisfying order six exactly can approach order seven, regardless of coefficient growth. Here we simplify its final contradiction to a linear moment identity and obtain a concrete, conservative lower bound.

**Theorem.** Every real seven-stage explicit tableau satisfying all 37 rooted-tree conditions through order six exactly satisfies
\[
 \boxed{\displaystyle
  \max_{|t|=7}|t!\,\mathbf b^T\!\boldsymbol\Phi_t(A)-1|
     >\frac1{1000}.}
\tag{1}
\]
No bound on the coefficients, sign restriction, separate-clock assumption, or simplifying assumption is required. The numerical constant is a certified lower bound, not an optimized or sharp value.

## 1. Exact clock formulas

Use the notation and exact rank/annihilator identities of the independently reviewed companion [global-gap proof](../p7-exact6-global-gap/README.md), Sections 1–3. Let \(\delta\) denote the residual in (1), and suppose \(\delta\le1/1000\). Then the tall residual gives \(|\chi-1|\le\delta\), hence automatic D(1) with \(c_7=1\). The first five clocks are \(0,u,v,k,w\), and \(x=c_6\). The projected determinant (6) of that proof establishes, with \(R=U/u\),
\[
 S=R^2+2R+6,\qquad
 \chi=\frac{7R}{S},\qquad
 \lambda=\frac23+\frac1{3(R+1)},\qquad
 \gamma=\frac1{360(R+1)\chi}.
\tag{2}
\]
The tall path guarantees \(u\ne0\). From \(\chi>0\), \(R>0\). From \(\chi\ge1-\delta\), \(R<6\). The factorization
\[
 (R-2)(R-3)=\frac{7R(1-\chi)}{\chi}
\]
places \(R\) within \(100\delta\) of either 2 or 3: one of its distances to those two numbers is at least \(1/2\), and the product is at most \(42\delta/(1-\delta)\). If \(|R-r|\le h<1\) for \(r\in\{2,3\}\), this bound may be refined to
\[
                  |R-r|\le\frac{7(r+h)\delta}{(1-\delta)(1-h)}.
\tag{3}
\]

Write
\[
 J_a=\boldsymbol\beta^T A^2\mathbf c^2,\qquad
 J_v=\boldsymbol\beta^T AC\mathbf d,\qquad
 T_e=\boldsymbol\beta^T C\mathbf e,\qquad
 H_a=\boldsymbol\beta^T A\mathbf c^3.
\]
These are factorial-scaled order-seven moments with respective targets \(2,3,4,6\), each known to relative error at most \(\delta\). The exact equations of Sections 2–3 in the companion proof simplify to
\[
\begin{aligned}
 k&=\frac{R+6}{S}=\frac\chi7(1+6/R),&
 u&=\frac{S(2\chi-J_a)}{14(2R-3)},&
 v&=\frac{S(3\chi-J_v)}{14(2R-3)},\\
 w-1&=\frac{T_e-7+3\chi}{\chi(R-4)},&
 a&=2-(6+R)u,&
 B&=\frac{H_a-14(u+v)+42uv}{k(k-u)(k-v)}.
\end{aligned}
\tag{4}
\]
For example, the pairing of \(\ell\) with \(C\mathbf P\) gives the formula for \(k\), and the pairing with \((C-vI)\mathbf d\) gives the formula for \(v\). The equation for \(w\) follows from the effective support identity on \(C\mathbf e\). The denominator bounds in the replay verify all divisions made in (4).

With \(\theta=\mathbf r^TA\mathbf e/\boldsymbol\ell^TA\mathbf e\) as in Section 3 of the companion proof, the sixth-coordinate comparison gives
\[
 x=1+\frac{2\theta(\lambda-1)}{1+2\theta},\qquad
 \boldsymbol\ell^TA\mathbf e=
      \mathbf b^T\!AC A\mathbf e-\lambda/720,\qquad
 |\mathbf r^TA\mathbf e|\le\delta/240 .
\tag{5}
\]
The last bound uses \(\mathbf b^T C A^2\mathbf e\) and \(\mathbf b^T C^2 A\mathbf e\), whose order-seven targets are \(1/840,1/168\), and the exact \(\mathbf b^TA\mathbf e=1/120\). Their constant terms cancel, and \(1/840+1/336=1/240\). In the same way the numerator for \(w-1\) in (4) has absolute value at most \(7\delta\).

The identities (2)–(5) locate all the nodes in three separated groups: \(0,u,v\) near zero, \(k\) alone, and \(w,x,1\) near one. They do not assert separation *within* those groups.

## 2. A linear, rather than quadratic, final contradiction

The exact-six conditions imply that the row with entries \(b_i q_i\), where \(\mathbf q=2\mathbf d-\mathbf c^2\), annihilates \(V_4\). The dimension and annihilator argument of the companion proof gives a scalar \(\sigma\) with
\[
 b_iq_i=\sigma\ell_i\quad(i=4,5,6,7).
\]
For \(i=5,6,7\), D(1) yields \(\ell_i=b_i(1-c_i)(c_i-\lambda)\). For \(i=1,2,3\), \(P_i=0\) yields
\[
 \frac{q_i}{u}=F(c_i),\qquad
 F(t)=\frac{(6+R)t^2-2t}{a}.
\]
Also
\[
 \frac{q_4}{u}=\frac{(6+R)k^2-2k-14R/B}{a},\qquad
 \ell_4=\gamma B+b_4(1-k)(k-\lambda).
\tag{6}
\]

Pair the row \(b_iq_i\) with the vector \(\mathbf c^2(\mathbf c-k\mathbf1)\in V_4\). There is no middle-stage contribution. Dividing the identity by \(u\), then multiplying by \(\ell_4\), gives the exact expression
\[
 0=\ell_4 L_{\rm head}+b_4(q_4/u)L_{\rm tail},
\tag{7}
\]
where
\[
\begin{aligned}
 L_{\rm head}&=\sum_{i=1}^{3}b_i F(c_i)c_i^2(c_i-k),\\
 L_{\rm tail}&=\sum_{i=5}^{7}b_i(1-c_i)(c_i-\lambda)c_i^2(c_i-k).
\end{aligned}
\tag{8}
\]
In particular we need not divide by an output weight or even by \(\ell_4\).

Already this gives a shorter limiting contradiction than the square argument. In the limit \(\delta\to0\), the head polynomial in (8) vanishes to order three at zero, hence its head moment tends to zero by the confluent cluster lemma. At the tail, divide its limiting polynomial by \(t^3(t-k_0)\) to get \((1-t)(t-\lambda_0)/t\). Its Taylor polynomial through degree two at one is
\[
 -(1-\lambda_0)(t-1)-\lambda_0(t-1)^2 .
\]
Multiplying by \(t^3(t-k_0)\) and integrating from zero to one produces \(1/945\) for \(R\to2\) and \(1/840\) for \(R\to3\), both positive. Meanwhile \(b_4(q_4/u)\) has a strictly positive limit in both branches. Thus (7) is impossible.

## 3. Exact interval certificate for the finite gap

We use the same cluster argument without passing to a limit. The ordinary moments are exact through degree five; every monic degree-six polynomial has its expected integral with a single additive error of absolute value at most \(\delta/7\).

Set
\[
 H(t)=t(t-u)(t-v),\qquad T(t)=(t-w)(t-x)(t-1).
\]
The degree-six mask \(H(t)T(t)\) isolates stage four. Therefore
\[
 b_4=\frac{\int_0^1 H(t)T(t)\,dt+\varepsilon}{H(k)T(k)},
 \qquad |\varepsilon|\le\delta/7.
\tag{9}
\]
All subsequent integral computations are exact rational linear combinations of
\[
 \int_0^1 t^n(t-1)^m\,dt=\frac{(-1)^m n!m!}{(n+m+1)!}.
\tag{10}
\]

For the head, divide the target polynomial in (8) by the mask for the other four nodes, \(G(t)=(t-k)T(t)\). The quotient is \(t h_{\rm head}(t)\), where
\[
 h_{\rm head}(z)=\frac{z^2((6+R)z-2)}{a(z-w)(z-x)(z-1)} .
\]
For the tail, use \(G(t)=(t-k)H(t)\) and shift the variable by \(z=t-1\). The quotient is \(z h_{\rm tail}(z)\), where
\[
 h_{\rm tail}(z)=\frac{-(z+1)(z+1-\lambda)}
                      {(z+1-u)(z+1-v)} .
\tag{11}
\]

For either triple, the local nodes are \(0,z_1,z_2\): the head has \(z_1=u,z_2=v\), the tail \(z_1=w-1,z_2=x-1\). Let \(A_0+B_0z\) interpolate \(h\) at \(z_1,z_2\), using its derivative if they coincide. Then \(G(t)z(A_0+B_0z)\) agrees with the needed polynomial on the triple and vanishes on the other four stages. Its degree is at most six. Thus (8), for each cluster, equals \(A_0 M_1+B_0 M_2\), where \(M_j=\sum_i b_i G(c_i)(c_i-\xi)^j\) and \(\xi=0\) or \(1\), respectively. These moments are directly bounded using (10) and the single degree-six error.

The mean-value theorem gives a simple uniform bound on the interpolation coefficients, even for repeated clocks. If \(h'\in[L,U]\) throughout the interval containing \(0,z_1,z_2\), then
\[
 B_0\in[L,U],\qquad
 |A_0-h(0)|\le\min(|z_1|,|z_2|)(U-L).
\tag{12}
\]
Indeed \(h(z_i)-h(0)\) lies between \(Lz_i\) and \(Uz_i\) in the appropriate order. The formula for \(A_0\) at either node proves (12). No minimum separation between clocks enters any bound.

The deterministic companion script `verify.py` performs all interval operations with exact rational endpoints, taking \(\delta=1/1000\). It uses (3) twice on each branch, then (2)–(6), (9)–(12). Ordinary arithmetic intervals are closed; multiplication checks all four endpoint products; no division is permitted when a denominator interval contains zero. All the denominators used are separated from zero by the resulting enclosures, including the derivative evaluations of (11). The two enclosures of the expression on the right-hand side of (7), with decimal endpoints rounded *outward*, are:

| Branch | Enclosure of \(\ell_4 L_{\rm head}+b_4(q_4/u)L_{\rm tail}\) |
|---|---:|
| \(R\) near 2 | [0.000070911, 0.000294783] |
| \(R\) near 3 | [0.000004853, 0.000193165] |

Both exact interval lower endpoints are strictly positive. This contradicts (7), proving (1).

Run `python verify.py` to reproduce the rational enclosures; `verify_algebra.py` independently checks the exact rational formulas, beta moments, derivative and branch-limit constants. An independent reviewer checked the exact clock formulas, target factorials, linear mask, repeated-node interpolation, shifted beta moments and every interval operation; the exact replay and all hashes passed. The certificate involves neither numerical trajectory solves nor approximate floating-point optimization. The underlying proof is over the real numbers, and the supplied exact arithmetic certificate is not a Lean-native formalization.
