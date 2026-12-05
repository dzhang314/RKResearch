# Sharp asymptotic coefficient-cap constant for exact-order-four five-stage tableaux

For a real five-stage explicit Runge–Kutta tableau satisfying all eight conditions through order four exactly, define
\[
 M\coloneqq\max(1,\max_{i>j}|a_{ij}|,\max_i|b_i|),\qquad
 \delta\coloneqq\max_{|t|=5}|t!\mathbf b^T\!\boldsymbol\Phi_t(A)-1|.
\]
Let \(\delta_4(R)\) be the minimum of \(\delta\) subject to \(M\le R\) in this class, for sufficiently large \(R\).

**Theorem.** Let \(v_*\) be the unique root in \((21/50,9/20)\) of
\[
1250v^6-16125v^5+38700v^4-40680v^3+22482v^2-6363v+720=0 .
\]
Then
\[
 \boxed{\displaystyle
 \lim_{R\to\infty} R^2\delta_4(R)
       =\frac{5v_*^2-5v_*+2}{480v_*(1-v_*)}}
       =0.006650462258944176\ldots ,
 \tag{1}
\]
where \(v_*=0.423410265125563987\ldots\).

This sharpness result concerns the full **exact-order-four** class with real coefficients, not the unrestricted approximate-order-five class. The latter has the same quadratic exponent by the earlier universal proof, but could have a smaller leading constant. Ordinary exact order five still requires six stages.

The preceding packets give two exact-order-four construction types: the generic two-interior-clock branch with leading product \(0.0192030\ldots\), and a rational small-second-clock branch with product \(1/144\). We will classify all asymptotically competitive exact-order-four sequences, then optimize the small-second-clock branch. The final attaining family uses the same rational reconstruction; no implicit function theorem is needed for it.

## 1. Exact identities and classification of competitive sequences

Use the notation from the source-hashed exact-order-four reconstruction and the universal quadratic obstruction:
\[
\begin{gathered}
 \mathbf c=A\mathbf1=(0,u,v,k,w)^T,\quad C=\operatorname{diag}(\mathbf c),
 \quad\mathbf d=A\mathbf c,\quad
 B=b_5 a_{54},\quad z=a_{43},\\
 D=d_3=a_{32}u,\quad E=d_4=a_{42}u+zv,\quad
 s_1=\mathbf b^T A\mathbf c^3,\quad
 s_2=\mathbf b^T AC\mathbf d,\quad
 s_3=\mathbf b^T A^2\mathbf c^2,\\
 \chi=\mathbf b^T A^2\mathbf d=BzD,\qquad
 a=(s_3-u/24)/\chi,\quad U=2-4u-a .
\end{gathered}
\]
Vector powers are entrywise. When \(\delta\to0\), \(\chi\to1/120\), and all the factors \(u,D,B,z,b_5\) of the tall chain are eventually nonzero. The preceding support identities and exact lower moments give
\[
\begin{gathered}
 a=2-5u+O(\delta(1+|u|)),\qquad U=u+O(\delta(1+|u|)),\\
 v(v-u)=aD,\qquad B[k(k-u)-aE]=U/24,\\
 Bk(k-u)(k-v)=s_1-(u+v)/12+uv/6,\qquad
 BE(k-v)=s_2-v/24,\\
 \mathbf b^T CA\mathbf d=w/24+(k-w)b_4\chi/B .
\end{gathered}
\tag{2}
\]
These identities require neither distinct nor bounded clocks. In particular \(a\) was chosen to make \(\mathbf P=\mathbf c^2-u\mathbf c-a\mathbf d\) supported on stages four and five. Its exact lower-order moments are
\[
 p_0=\mathbf b^T\mathbf P=(U+u)/6,\qquad
 q_0=\mathbf b^T C\mathbf P=(3U+4u)/24,
\]
and \(P_4=U/(24B)\).

Suppose \(M\to\infty\) along a sequence with \(\delta M^2\) bounded. (This is the only type relevant to a finite asymptotic optimum.) Thus \(\delta=O(M^{-2})\), and \(\delta\to0\).

### The case \(|u|=O(\delta)\) is impossible

Here \(a\to2,\ U=O(M^{-2}),\ D=O(M^{-1})\) by the coefficient cap. The relation \(v(v-u)=aD\) gives \(v=O(M^{-1/2})\). The chain implies \(|B|\) is bounded away from zero, since \(|B|\ge\chi/(M|D|)\).

If \(B\) has a bounded subsequence, the cubic support identity in (2) (whose right side tends to \(1/20\)) forces \(k\) bounded and bounded away from zero there. Then \(E=(k(k-u)-U/(24B))/a\) is bounded. But \(zv=\chi a/[B(v-u)]\) diverges in magnitude as \(u,v\to0\), contradicting \(E-zv=a_{42}u=O(M^{-1})\). The divisor \(v-u\) is nonzero eventually because \(aD\ne0\). Thus \(|B|\to\infty\), and the cubic identity forces \(k\to0\).

In fact \(k=O(M^{-1/2})\). This is immediate on subsequences where \(|k|=O(\max(|u|,|v|))\). Otherwise take a subsequence with \(|k|/\max(|u|,|v|)\to\infty\). Then \(Bk^3\to1/20,\ E/k^2\to1/2,\ zv(v-u)/k^3\to1/3\) from (2) and the chain. Thus \(E/(zv)\to0\), and \(E-zv=a_{42}u\) gives \(|k|^3\le12M|u(v-u)|=O(M^{-3/2})\). All these divisions are valid eventually on this subsequence. In either case the three small clocks have magnitude \(O(M^{-1/2})\). The cubic identity then gives \(|B|\ge c M^{3/2}\) for some \(c>0\).

The first four stages make vanishing contributions to the ordinary moments \(\mathbf b^T\mathbf c^3,\mathbf b^T\mathbf c^4\), so \(b_5w^3\to1/4,\ b_5w^4\to1/5\). Hence \(w\to4/5\) and \(b_5\) is bounded. This contradicts \(|B|=|b_5a_{54}|\ge c M^{3/2}\).

Consequently every bounded-product sequence has \(\delta/|u|\to0\), since otherwise it has a subsequence with \(|u|=O(\delta)\).

### Improved final-clock estimates for exact order four

The earlier universal proof shows \(U/u\to1\) and
\[
 |k-1|,\ |w-1|=O\bigl(\delta(1+|u|)/|u|\bigr),
 \qquad k,w\to1 .
\]
Exact order four improves the latter estimate. From the exact moments of \(\mathbf P\) and its support,
\[
 \frac{(k-w)b_4}{B}
   =\frac{3U+4u-4w(U+u)}U
   =-1-4(w-1)(1+u/U)=:\rho .
\]
This only divides by \(B,U\), which are nonzero; it does not presume \(k\ne w\). The last identity of (2) now gives
\[
 \mathbf b^T CA\mathbf d-(1/24-\chi)
              =(w-1)\,[1/24-4\chi(1+u/U)] .
\]
The bracket tends to \(-1/40\ne0\), and the left side is \(O(\delta)\), since both \(\mathbf b^T CA\mathbf d\to1/30\) and \(\chi\to1/120\) have errors \(O(\delta)\). Thus
\[
 w-1=O(\delta),\qquad
 \rho\to-1,\qquad k-w\ne0\text{ eventually},\qquad
 \frac{M|uB|}{1+|u|}=O(1).
 \tag{3}
\]
The final bound uses \(|B|\le C M|k-w|\) and the estimate for \(k-1\).

### The two-stage square identity

We will use the following exact relation (proved in the source-hashed universal packet):
\[
 \frac{UjT}{24}=B(m S-H),\qquad
 \begin{gathered}
 f(x)=x(x-u)(x-v),\quad T=\mathbf b^T f(\mathbf c)
                   =1/4-(u+v)/3+uv/2,\\
 j=q_0-wp_0,\quad S=(k-w)T-24Bj f(k)/U,\quad
 m=\mathbf b^T\mathbf P^2,\\
 H=\frac{(kp_0-q_0)^2f(w)-(q_0-wp_0)^2f(k)}{k-w}.
 \end{gathered}
 \tag{4}
\]
All divisions are valid by (3) and the chain. The quotient \(H\) is a polynomial (the numerator vanishes identically at \(k=w\)), affine separately in \(u,v\), and homogeneous of degree two in \(p_0,q_0\). The square moment \(m\) is bounded when \(u,a\) stay bounded, and \(m=O(u^2)\) when \(|u|\to\infty\), by the expansion of \(\mathbf P^2\) into bounded order moments. In the small-\(u\) case, the same expansion gives
\[
 m=u^2/3+O(\delta)\quad\text{when }u\to0,
 \tag{5}
\]
because substituting \(a=2-5u\) and the order-five targets yields exactly \(u^2/3\), and the actual \(a\) and fifth-order moments differ by \(O(\delta)\).

### Type I: \(u\) bounded away from zero

By (3), \(B=O(M^{-1})\to0\). If both \(|u|,|v|\to\infty\), divide the cubic support identity of (2) by \(uv\); its left side tends to zero and right side to \(1/6\), impossible.

If \(|u|\to\infty\) with \(v\) bounded, division by \(u\) gives \(v\to1/2\). Here \(U/u\to1,\ j/u\to-1/24,\ T/u\to-1/12\). The polynomial structure of \(H\) gives \(H/u^3\) bounded (since \(k,w,v\) are bounded and \(p_0,q_0=O(u)\)); \(S/u\) is bounded since \(f(k)/u\) is bounded. Also \(m/u^2\) is bounded. Dividing (4) by \(u^3\) thus gives a nonzero left limit and zero right limit, contradiction.

If \(u\) is bounded away from zero and \(|v|\to\infty\) with \(u\) bounded, division of the cubic identity by \(v\) gives \(u\to1/2\). Now \(T/v\to-1/12\), \(H/v,S/v,m\) bounded, and \(Uj\) tends to a nonzero limit. Divide (4) by \(v\) to obtain the same contradiction.

Thus \(u,v\) are bounded. On any convergent subsequence \(u\to u_0\ne0,\ v\to v_0\), the cubic identity gives \(10u_0v_0-5u_0-5v_0+3=0\). Equation (4) gives \(T\to0\) since \(m,S,H\) are bounded, \(B\to0\), and \(Uj\) has a nonzero limit. Therefore
\[
 u_0+v_0=6/5,\qquad u_0v_0=3/10,\qquad
 \{u_0,v_0\}=\{(6+\sqrt6)/10,(6-\sqrt6)/10\}.                     \tag{6}
\]
In particular \(D\to D_0=v_0(v_0-u_0)/(2-5u_0)\ne0\).

### Type II: \(u\to0\)

We show that \(M|u|\) is bounded above and below, and \(B\) is also bounded above and away from zero. If \(M|u|\to0\) along a subsequence, then \(D\to0,\ v\to0\) by (2). The cubic identity and \(k\to1\) give \(B\to1/20\), and the next moment gives \(E\to1/2\). Yet \(zv=\chi a/[B(v-u)]\) diverges, contradicting \(|E-zv|=|a_{42}u|\le M|u|\to0\).

If \(M|u|\to\infty\), (3) gives \(B\to0\). More generally if \(B\to0\) on a subsequence on which \(M|u|\) is bounded below, the cubic identity first gives bounded \(v\) (divide by \(v\) if unbounded), then \(v\to3/5\). Here \(\delta/u^2=O(1)\), so \(m/u^2\) is bounded by (5). We have \(U/u\to1,\ j/u\to-1/24,\ T\to1/20\). Also \(H/u^2\) is bounded by its homogeneity in \(p_0,q_0=O(u)\), and \(S\) is bounded since \(j/U\) is bounded. Divide (4) by \(u^2\): its left limit is nonzero while its right tends to zero as \(B\to0\), contradiction.

These arguments prove the required upper/lower bounds on \(M|u|\) and \(B\), using (3) for the upper bound on \(B\). In particular \(D\) is bounded, so \(v\) is bounded by \(v(v-u)=aD\) with \(a\to2\). Pass to a subsequence with \(v\to v_0\). The cubic identity excludes \(v_0=1\), and then gives
\[
 B\to B_0=\frac{3-5v_0}{60(1-v_0)}\ne0 .
\]
Thus \(v_0\ne3/5\). Also \(v_0\ne0\), since otherwise \(E\to1/2\) from (2) while \(zv=\chi a/[B(v-u)]\) diverges, contradicting bounded \(M|u|\). We conclude
\[
 v_0\notin\{0,3/5,1\},\quad D\to v_0^2/2,\quad
 E\to1/2,\quad z\to1/(60B_0v_0^2).                                \tag{7}
\]
All clock and chain factors in the generic rational reconstruction are eventually nonzero in both Type I and Type II: in Type II \(u\ne0,\ u\to0,\ v_0\ne0,1,\ k,w\to1\), and \(k-w\ne0\) by (3). The reconstruction from the source-hashed packet is necessary here, not just sufficient, as each formula follows from the exact moments and support identities (2), (4), and the stage sums. No other branches of the competitive limit have been omitted.

## 2. Type I cannot be optimal

In Type I, \(D\to D_0\ne0\), so the chain and \(B=O(M^{-1})\) give \(M|B|\) bounded away from zero. Let \(h=w-k\ne0\). By (3), \(|h|M\ge(1-o(1))|B|\); hence \(|h|\ge c/M^2\) and \(\delta/|h|\) is bounded. Also \(k-1,\ w-1,\ a-(2-5u),\ s_2-1/40,\ \chi-1/120\) are \(O(\delta)\) since \(u\to u_0\ne0\).

Normalize these deviations by the signed \(h\) and pass to a convergent subsequence of the four perturbation parameters. The rate formulas (11)–(14) of the exact-order-four improved-constant packet apply (they are Taylor expansions of exact analytic moment identities at \(h=0\)). If \(Z_{\max}\) is the limiting maximum magnitude of the corresponding residuals divided by \(h\), they imply
\[
 g_0\le Z_{\max}\left(
     6|q|+3|a_0q|+|2-4q|+2|a_0q|+8\right),\quad
 g_0=20u_0-6,\quad q=g_0/(5u_0),\quad a_0=2-5u_0 .
\]
Both \(u_0\) choices in (6) have \(g_0>0\). Meanwhile, by (2) and \(E=a_{42}u+zv\), the entries of row four satisfy
\[
 B(a_{41},a_{42},a_{43})\to
        (-y_0-z_0,y_0,z_0)/6
\]
with the same \(y_0,z_0,A_0\) constants as in the sharp H proof. Thus \(\liminf M|B|\ge A_0/6\), \(\liminf\delta M^2\ge Z_{\max} A_0/6\). The exact radical checks give lower constants \(41/4176+\sqrt6/261\approx0.0192030\) for the \(+\) choice of \(u_0\), and at least \(13/240-11\sqrt6/720\approx0.0167439\) for the other choice. Both exceed \(1/144\).

Since the source-hashed rational Type II construction already gives product \(1/144\), no asymptotically competitive sequence can be of Type I.

## 3. The exact limiting problem in Type II

For simplicity in this section use \(v\) for the limiting clock \(v_0\) of (7). Normalize the bounded parameter deviations along a subsequence by writing the actual clocks and moments as
\[
\begin{gathered}
 k=1+\kappa u,\quad w=1+\omega u^2,\quad
 a=2-5u+\alpha u^2,\quad
 s_2=1/40+\varphi u^2,\quad\chi=1/120+\psi u^2 .
 \tag{8}
\end{gathered}
\]
The normalized parameters are bounded by (2)–(3), because \(\delta/u^2=O(1)\) and \(M|u|\) is bounded above and below. Pass to their limits, denoted again by \(\kappa,\omega,\alpha,\varphi,\psi\). Necessarily \(\kappa\ne0\): \((k-w)b_4/B\to-1\) and \(B\to B_0\ne0\) require \(M|k-w|\) bounded below, impossible if \((k-w)/u\to0\) with \(M|u|\) bounded.

### The coefficient-size limit

The reconstruction and (7) give
\[
\begin{aligned}
 u(a_{31},a_{32})&\to(-v^2/2,v^2/2),\\
 u(a_{41},a_{42},a_{43})&\to(-L_0,L_0,0),
       &&L_0=1/2-1/(60B_0 v),\\
 u(a_{51},a_{52},a_{53},a_{54})&\to(-L_0,L_0,0,0),\\
 u\mathbf b&\to(-B_2,B_2,0,-B_0/\kappa,B_0/\kappa),
       &&B_2=(5v-2)/(60v).
\end{aligned}
\tag{9}
\]
For clarity, \(b_3\to1/[30v^2(1-v)^2]\) by its moment formula in the reconstruction. The sum \(b_4+b_5\) is bounded by the exact second-power moment, since \(b_2u^2\to0\) and \(b_4(k-w)\to-B_0\). Its limit is \(1/3-b_3^{(0)}v^2+2B_0\). The exact first moment then gives \(u b_2\to(5v-2)/(60v)\); \(u b_1\) is its negative. For row five, \(b_4/b_5\to-1\) gives \(F\to1/2,\ a_{53}\to z^{(0)},\ a_{54}\to0\), hence its scaled limit in (9). All other scaled entries vanish. In particular
\[
 M|u|\longrightarrow
      \max\left(v^2/2,\ |L_0|,\ |B_2|,\ |B_0/\kappa|\right).
 \tag{10}
\]

### The residual-rate limit

Let \(r_1,\ldots,r_9\) be the limiting factorial-cleared fifth-order residuals divided by \(u^2\), in the order from the prior reconstruction:
\[
 (20s_1-1,\ 40s_2-1,\ 60s_3-1,\ 120\chi-1,\
  30\mathbf b^T CA\mathbf d-1,\ 15\mathbf b^T CA\mathbf c^2-1,\
 10\mathbf b^T C^2\mathbf d-1,\ 5\mathbf b^T\mathbf c^4-1,\
 20\mathbf b^T\mathbf d^2-1).
\]
Substitute (8) into the exact analytic formulas (5)–(6) of that packet. All terms up to first order in \(u\) cancel identically; the second-order rates are
\[
\begin{aligned}
 r_1&=-\alpha/3+40\varphi+5\kappa/6,&r_2&=40\varphi,\\
 r_3&=\alpha/2+120\psi,&r_4&=120\psi,\\
 r_5&=-3\omega/4-30\psi,&r_6&=r_5-\alpha/8,\\
 r_7&=(20v-9)\omega/12-10\varphi,&
 r_8&=\alpha/12+r_7-5\kappa/24.
\end{aligned}
\tag{11}
\]
These expansions are analytic even at \(u=0\) after substituting \(U=u(1-\alpha u)\) into
\(\rho=-1-4(w-1)(1+u/U)\). Hence they apply also to a sequence with varying parameters tending to their limits; the leading zero and linear coefficients vanish identically in those parameters.

For the ninth rate use (4). Since \(p_0/u\to1/3,\ q_0/u\to7/24,\ j/u\to-1/24\), polynomial evaluation at \(k=w=1,u=0\) gives
\[
 \frac{H}{u^2}\longrightarrow
 2(1/3)(1/24)(1-v)-(1/24)^2(3-2v)=(13-14v)/576.
\]
Indeed the quotient in (4) at \(k=w\) is the partial derivative of its numerator with respect to \(k\). Also \(S\to B_0(1-v)\ne0,\ T\to1/4-v/3\). Thus
\[
 \frac{m}{u^2}\to
 \frac{(13-14v)/576-(1/4-v/3)/(576B_0)}{B_0(1-v)}
 =\frac13-\frac{(5v-2)^2}{8(5v-3)^2}.
\]
Expanding \(\mathbf P^2\) in its observed moments shows independently
\(m/u^2\to1/3+(r_8-2r_7+r_9)/5\). (The nominal expression at \(a=2-5u\) is exactly \(u^2/3\), and its derivative in \(a\) there is \(-u/4\), so an \(O(u^2)\) perturbation of \(a\) adds only \(O(u^3)\).) Therefore
\[
 r_9=-J-r_8+2r_7,\qquad
 J=5(5v-2)^2/[8(5v-3)^2]\ge0.                                    \tag{12}
\]

Let \(\zeta=\max_i|r_i|\). The limiting product on this subsequence is exactly \(\zeta\) times the square of (10). Two elementary necessary inequalities follow:
\[
 \frac{5\kappa}{6}=r_1-r_2+\frac23(r_3-r_4)
       \ \Longrightarrow\ \zeta\ge|\kappa|/4,\qquad
 J\le4\zeta\quad\text{by (12)}.                                   \tag{13}
\]

## 4. Restrict the competitive clocks and minimize the bound

It suffices to consider products at most \(1/144\). From (10), (13) and
\(|\kappa|\max(A^2,B_0^2/\kappa^2)\ge |B_0|A\) for \(A>0\), we get
\[
 \lim\delta M^2\ge
 \frac{|B_0 L_0|}{4}
 =\frac{5v^2-5v+2}{480|v(1-v)|}.
\]
A product at most \(1/144\) thus requires \(2/5\le v\le3/5\): for \(v\notin[0,1]\) the right side exceeds \(1/96\), while for \(0<v<1\) the inequality reduces to \(v(1-v)\ge6/25\). The endpoint \(v=3/5\) is excluded by (7).

On this interval \(B_0>0\). Write
\[
 B=\frac{3-5v}{60(1-v)},\quad A=\frac{5v^2-5v+2}{2v(3-5v)},\quad
 g=AB=\frac1{60v(1-v)}-\frac1{24}.
 \tag{15}
\]
Here \(A=|L_0|\ge1\) (equivalently \((5v-2)(3v-1)\ge0\)); it dominates both \(v^2/2\) and \(|B_2|\). Thus (10) is \(\max(A,B/|\kappa|)\). The bound \(J A^2/4\) from (13) excludes \(v\ge9/20\), since \(J\ge5/72\) there. We may restrict the rest of the optimization to
\[
             2/5\le v\le9/20,\qquad g\ge1/40,\quad g\le1/36.
\]
Put \(P=(9-20v)/9\in[0,1/9]\) and \(\kappa_0=B/A>0\).

### Positive and negative \(\kappa\)

Let \(t_0=r_3-r_4\). Equations (11)–(12) yield
\[
 r_7=P r_5+(P/4)r_4-r_2/4,\quad
 r_8=t_0/6+r_7-5\kappa/24,\quad
 r_9=-J-t_0/6+r_7+5\kappa/24 .
\]
To keep \(r_9\ge-\zeta\) one needs
\(J\le\zeta+r_7-t_0/6+5\kappa/24\).
For \(\kappa>0\), use \(r_5\le\zeta,\ r_4\le\zeta-t_0,\ -r_2\le\zeta\), and \(t_0\ge5\kappa/4-3\zeta\) by (13). Substitution gives
\[
 \zeta\ \ge\ \frac{J+d_+\kappa}{L_+},\qquad
             d_+=5P/16,\quad L_+=7/4+2P .                       \tag{16}
\]
For \(\kappa<0\), write \(K=-\kappa>0\), use the tall relation to substitute
\(-r_2/4-t_0/6+5\kappa/24=-r_1/4-t_0/3+5\kappa/12\).
Since \(r_5\le\zeta+t_0/4\) by \(r_6=r_5-t_0/4\), \(r_4,-r_1\le\zeta\) and \(t_0\ge-2\zeta\), we obtain
\[
 \zeta\ \ge\ \frac{J+d_-K}{L_-},\qquad
            d_-=5/12,\quad L_-=23/12+3P/4 .                     \tag{17}
\]
Both inequalities use \(P\ge0\) and \(P/4-1/3<0\).

For either sign, (13), (16)–(17) give the product lower bound
\[
 \max\!\left(\frac{K}{4},\frac{J+d_\pm K}{L_\pm}\right)
             \max(A^2,B^2/K^2),\qquad K=|\kappa|>0 .
\]
This bound is minimized in \(K\) at \(K=\kappa_0=B/A\): for \(K\le\kappa_0\) both terms after multiplication by \(B^2/K^2\) are nonincreasing, and for \(K\ge\kappa_0\) both terms after multiplication by \(A^2\) are nondecreasing. Thus the sign-specific lower functions of \(v\) are
\[
 F_\pm(v)=\max\left(\frac g4,\frac{A^2 J+d_\pm g}{L_\pm}\right).
 \tag{18}
\]
The negative sign cannot improve the competitive positive bound. Indeed \(J A^2/4\le1/144\) implies
\(X=J/\kappa_0=JA/B\le (1/36)/g\le10/9\).
Now \(L_+-L_-\ge-1/6,\ L_+\ge7/4,\ L_-\le2,\ d_+\le5/144\), so
\[
 (X+d_-)L_+-(X+d_+)L_-
   \ge-\frac{10}{54}+\frac5{12}\frac74-\frac5{144}\,2>0.
\]
Hence \(F_-(v)\ge F_+(v)\) on the competitive set.

### The crossing determines the minimum

Write \(F_+(v)=\max(g/4,(A^2J+d_+g)/L_+)\). The second term is at least the first precisely when
\[
                J A/B\ge(7+3P)/16 .                             \tag{19}
\]
On \([2/5,9/20]\), \(A\) is increasing, \(B\) decreasing, \(J\) strictly increasing, whereas the right side of (19) is decreasing. These follow directly by differentiation of their rational formulas (the exact script checks the derivatives). Thus there is a unique crossing \(v_*\), because the inequality is false at \(2/5\) and true at \(9/20\). It is still false at \(21/50\), so \(v_*>21/50\). Clearing the nonzero denominator in the equality in (19) gives exactly the sixth-degree polynomial stated in the theorem.

For \(v\le v_*\), \(F_+(v)=g/4\) is decreasing. For \(v\ge v_*\), the second term in (18) is increasing. Here is a simple estimate proving the latter: on \([21/50,9/20]\),
\[
 A\ge1,\quad A'\ge0,\quad J'\ge5/8,\quad
 |d_+'|=25/36,\quad d_+\le5/144,\quad
 |g'|\le25/432,\quad g\le1/36 .
\]
Consequently the derivative of the numerator \(A^2J+d_+g\) is at least
\[
       5/8-25/1296-125/62208>0.
\]
The numerator is nonnegative and \(L_+>0\) decreasing, so their quotient is strictly increasing. Thus \(F_+\) takes its minimum at \(v_*\), with value \(g(v_*)/4\). Equations (18)–(19) prove the required lower bound on every competitive Type II limit.

## 5. Attain the limiting constant

At the crossing \(v=v_*\), take \(\kappa=\kappa_0=B/A>0\) and
\[
        \omega=-\kappa/4,\qquad
        \alpha=\kappa,\qquad \varphi=-\kappa/160,\qquad
        \psi=-\kappa/480 .
\]
In the seven-parameter exact-order-four reconstruction set \(u=t>0,\ v=v_*\) and use (8) with these fixed parameters. Its denominators are nonzero for all sufficiently small \(t>0\): \(k-w\sim\kappa t\ne0,\ U\sim t,\ B\to B_0>0\), the other clock differences have nonzero limits, and \(b_5\sim B_0/(\kappa t)\) by (3) of the construction. Thus every tableau has all eight lower conditions exactly.

Put \(\zeta=\kappa/4\). Substitution into (11)–(12) gives
\[
 r_1=\zeta,\ r_2=-\zeta,\ r_3=\zeta,\ r_4=-\zeta,\quad
 r_5=\zeta,\ r_6=\zeta/2,\quad
 r_7=(1/4+3P/4)\zeta,\ r_8=r_7-\zeta/2,\ r_9=-\zeta .
\]
The last equality uses the crossing condition \(J/\kappa=(7+3P)/16\). Since \(0\le P\le1/9\), every magnitude is at most \(\zeta\). Thus the family has \(\delta/t^2\to\zeta\) and \(tM\to\max(A,B/\kappa)=A\) by (9)–(10). Its product tends to \(\zeta A^2=g(v_*)/4\).

For every sufficiently large coefficient cap \(R\), take \(t=(1+\eta)A/R\) for a fixed \(\eta>0\). This makes the actual \(M\le R\) eventually. Taking an upper limit, then \(\eta\to0^+\), proves the upper bound in (1).

Conversely the cap minimizers exist by compactness and the closed lower-order polynomial identities. Their \(\delta_4(R)R^2\) is eventually bounded above by a number smaller than \(1/144\), by the construction just proved (since \(v_*>2/5\) and \(g\) decreases). Their actual \(M\le R\) must diverge as \(R\to\infty\); a bounded subsequence would converge to a forbidden genuine five-stage order-five tableau. If a subsequence had \(\delta_4(R)R^2\) with lower limit smaller than (1), its actual product \(\delta M^2\) would also have such a subsequence. Classification and the Type II lower proof exclude this. Therefore (1) holds.

## Reproduction and scope

The companion `verify.py` checks the lower-order support algebra, both limiting coefficient branches, all eight analytic residual-rate expansions and the ninth square relation, the exact dual inequalities, the crossing polynomial and derivative estimates, and the attaining parameter rates. It uses exact symbolic arithmetic (a high-precision displayed root is for orientation only). Additional rational examples from the previous \(1/144\) witness exercise the same reconstruction without algebraic root computation.

An independent worker audited all subsequence classifications (including unbounded clocks and all divisions), the Type-II scaled coefficients and square-rate identity, both sign-specific minimax inequalities, the competitive interval, the crossing and attaining family, with no gap found. This is a written real-coefficient theorem with exact algebraic replay. It is not yet Lean-native. It proves sharpness only in the exact-order-four class: relaxing the lower conditions might give further improvements in the unrestricted leading constant. It makes no claim about actual ODE roundoff or practical integrator quality.

