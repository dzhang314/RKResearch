# Sharp quadratic approximate order-five rate for all five-stage explicit tableaux

Let \(A\) be a real, strictly lower-triangular \(5\times5\) matrix and \(\mathbf b\) a real weight vector. Define
\[
 M\coloneqq\max(1,\max_{i>j}|a_{ij}|,\max_i|b_i|),\qquad
 \delta\coloneqq\max_{|t|\le5}|t!\,\mathbf b^T\!\boldsymbol\Phi_t(A)-1|.
 \tag{1}
\]
No order condition is required to hold exactly.

**Theorem.** There is a universal constant \(K>0\) such that every real five-stage explicit tableau satisfies
\[
                         \boxed{\delta M^2\ge K.}                 \tag{2}
\]
The exponent two is sharp. Indeed, the algebraic family in the companion exact-H construction satisfies all eight order conditions through order four, all four order-five unary-root conditions, and
\[
 \lim_{M\to\infty}\delta M^2=\frac7{96}+\frac{17\sqrt6}{576}
                         =0.145210634769642\ldots .
 \tag{3}
\]
Therefore, minimizing the largest relative residual through order five subject to a coefficient cap \(M_{\rm cap}\) gives an optimum of order \(\Theta(M_{\rm cap}^{-2})\). This applies both to the unrestricted class and to the subclasses requiring exact order four or all twelve exact-H conditions. The optimal leading constant is not determined. The present lower proof gives existence of a positive constant in (2), rather than a numerical value for it.

This supersedes the previous fourth-power universal lower estimate for \(p=5\). It does not change the ordinary order-five stage minimum of six, nor establish a sharp exponent at higher orders.

## 1. Exact support identities for an approximate tableau

The aim is to reduce the seventeen order residuals to a few relations between stage coordinates. All identities in this section follow from explicitness alone, together with the stated nonzero chain moment. We do not set the approximate moments equal to their targets.

Write
\[
 \mathbf c\coloneqq A\mathbf1,\quad C\coloneqq\operatorname{diag}(\mathbf c),
 \quad \mathbf d\coloneqq A\mathbf c,\quad
 u\coloneqq c_2,\quad v\coloneqq c_3,\quad
 k\coloneqq c_4,\quad w\coloneqq c_5,\quad
 \boldsymbol\ell^T\coloneqq\mathbf b^T\!A,
 \tag{4}
\]
and
\[
 B\coloneqq b_5a_{54},\quad z\coloneqq a_{43},\quad
 D\coloneqq d_3=a_{32}u,\quad E\coloneqq d_4=a_{42}u+zv,\quad
 \mu\coloneqq\mathbf b^T\!A\mathbf d,\quad
 \chi\coloneqq\mathbf b^T\!A^2\mathbf d=BzD .
 \tag{5}
\]
Vector powers throughout are entrywise. The targets for \(\mu,\chi\) are \(1/24,1/120\), respectively. For \(\delta\le1/2\),
\[
 1/240\le\chi\le1/80,\qquad |u|\le M,\quad |v|\le2M,\quad
 |B|\le M^2,\quad |z|\le M,\quad \frac1{240M^3}\le|D|\le M|u|.
 \tag{6}
\]
In particular \(u,D,z,B,b_5\) are nonzero.

Define the scalar and vector
\[
 a\coloneqq \frac{\mathbf b^T\!A^2\mathbf c^2-u\mu}{\chi},
 \qquad
 \mathbf P\coloneqq\mathbf c^2-u\mathbf c-a\mathbf d .
 \tag{7}
\]
Because \(A^2(\mathbf c^2-u\mathbf c)\) has only its fifth component possibly nonzero, and that component is \(a_{54}zv(v-u)\), we obtain
\[
                         v(v-u)=aD.                               \tag{8}
\]
Thus \(\mathbf P\) is supported on stages four and five. In particular \(A\mathbf P=a_{54}P_4\mathbf e_5\). Define
\[
 U\coloneqq24\mathbf b^T\!A\mathbf P,\quad J\coloneqq P_4=k(k-u)-aE,
 \quad p_0\coloneqq\mathbf b^T\mathbf P,\quad
 q_0\coloneqq\mathbf b^T\!C\mathbf P,\quad
 m\coloneqq\mathbf b^T\mathbf P^2.
 \tag{9}
\]
We have the *exact* identities
\[
 BJ=U/24,\qquad
 U=24(\mathbf b^T\!A\mathbf c^2-u\,\mathbf b^T\mathbf d-a\mu).
 \tag{10}
\]

### Estimates from the order conditions

Each moment in the following argument has a known rooted-tree factorial. Its error from the target is at most \(\delta\) times the target. For clarity, the moments used and their targets are
\[
\begin{array}{c|c}
 \text{moment}&\text{target}\\\hline
 \mathbf b^T\mathbf c,\ \mathbf b^T\mathbf c^2,\
 \mathbf b^T\mathbf c^3,\ \mathbf b^T\mathbf c^4
   &1/2,\ 1/3,\ 1/4,\ 1/5\\
 \mathbf b^T\mathbf d,\ \mathbf b^T\!C\mathbf d,\
 \mathbf b^T\!C^2\mathbf d,\ \mathbf b^T\mathbf d^2
   &1/6,\ 1/8,\ 1/10,\ 1/20\\
 \mathbf b^T\!A\mathbf c^2,\ \mathbf b^T\!A\mathbf c^3,\
 \mathbf b^T\!A\mathbf d,\ \mathbf b^T\!AC\mathbf d
   &1/12,\ 1/20,\ 1/24,\ 1/40\\
 \mathbf b^T\!A^2\mathbf c^2,\ \mathbf b^T\!A^2\mathbf d,\
 \mathbf b^T\!CA\mathbf c^2,\ \mathbf b^T\!CA\mathbf d
   &1/60,\ 1/120,\ 1/15,\ 1/30
\end{array}
\tag{11}
\]
We do not need the condition \(\mathbf b^T\mathbf1\approx1\) in the lower proof.

For \(\delta\le1/2\), (6), (7), and (10) give
\[
\begin{aligned}
 |a-(2-5u)|&\le20\delta(1+|u|),&
 |a|&\le15(1+|u|),\\
 |U-u|&\le40\delta(1+|u|),&
 |p_0-u/3|&\le7\delta(1+|u|),\\
 |q_0-7u/24|&\le5\delta(1+|u|).
\end{aligned}
\tag{12}
\]
For example
\[
 |a-(2-5u)|\le240\delta\left(1/60+|u|/24+|2-5u|/120\right)
              \le20\delta(1+|u|).
\]
The other bounds follow by substitution into (9)–(10); their constants are deliberately rounded upward.

We next control the two final abscissae if \(\delta/|u|\) is small. The row
\[
 \mathbf g^T\coloneqq\mathbf b^T\!A(I-C)-2\mathbf b^T\!A^2
\]
has \(g_5=0,\ g_4=B(1-k)\), hence
\(\mathbf g^T\mathbf P=(1-k)U/24\).
Its evaluations on \(\mathbf c,\mathbf c^2,\mathbf d\) have magnitude at most \(\delta/3,\delta/6,\delta/12\) by (11). Therefore
\[
                   |(1-k)U|\le40\delta(1+|u|).                   \tag{13}
\]
Similarly, since \(A\mathbf P\) is supported only at stage five,
\[
 wU/24=\mathbf b^T\!CA\mathbf P
       =\mathbf b^T\!CA\mathbf c^2-u\,\mathbf b^T\!C\mathbf d
                  -a\,\mathbf b^T\!CA\mathbf d .
\]
The target with \(a=2-5u\) is \(u/24\). From (11)–(12) we obtain
\[
 |wU-u|\le32\delta(1+|u|),\qquad
 |(w-1)U|\le72\delta(1+|u|).
 \tag{14}
\]
These estimates do not presume \(U\ne0\), nor bounded \(k,w,u\).

### Two moment identities for the first four stages

Only the fourth component can survive when the polynomial \(x(x-u)(x-v)\) in the abscissae is paired with \(\boldsymbol\ell^T\), which ignores stage five. Evaluation of \((C-vI)\mathbf d\) also leaves only this component. Thus, without distinctness assumptions,
\[
\begin{aligned}
 Bk(k-u)(k-v)
 &=\mathbf b^T\!A\mathbf c^3
      -(u+v)\mathbf b^T\!A\mathbf c^2
      +uv\,\mathbf b^T\mathbf d,\\
 BE(k-v)&=\mathbf b^T\!AC\mathbf d-v\mu .
\end{aligned}
\tag{15}
\]

Finally \(A\mathbf d\) is supported on stages four and five, its fourth component being \(zD\). Therefore
\[
 \mathbf b^T\!CA\mathbf d=w\mu+(k-w)b_4\chi/B.
 \tag{16}
\]
All support identities (8), (10), (13) before taking its bound, (14) before taking its bound, (15), and (16) are exact for the observed tableau.

## 2. The square moment of the two-stage vector

The residual for the tree of weight \(\mathbf b^T\mathbf d^2\) enters via \(\mathbf P^2\). We derive a single identity that uses this square moment and remains valid at repeated abscissae.

Suppose \(U\ne0\) and \(W\coloneqq k-w\ne0\); we will establish these hypotheses *before* applying the identity. Let
\[
 \begin{gathered}
 f(x)\coloneqq x(x-u)(x-v),\quad
 T\coloneqq\mathbf b^Tf(\mathbf c)
 =\mathbf b^T\mathbf c^3-(u+v)\mathbf b^T\mathbf c^2+uv\,\mathbf b^T\mathbf c,\\
 j\coloneqq q_0-wp_0,\qquad j'\coloneqq kp_0-q_0,\qquad
 S\coloneqq WT-\frac{24Bj f(k)}{U}.
 \end{gathered}
 \tag{17}
\]
Here applying a scalar polynomial to a vector means entrywise evaluation. Since \(\mathbf P\) is supported on two stages and \(J=U/(24B)\ne0\),
\[
 b_4 WJ=j,\quad b_5 WP_5=j',\quad
 Wm=jJ+\frac{(j')^2}{Wb_5}.
 \tag{18}
\]
The moment \(T=b_4f(k)+b_5 f(w)\) implies \(S=W b_5 f(w)\). Multiply the last identity in (18) by \(S\), and substitute its expression in (17):
\[
 WmS=jJW T-j^2 f(k)+(j')^2 f(w).
\]
Divide by the nonzero \(W\), and multiply by \(B\). The result is
\[
 \boxed{\frac{UjT}{24}=B(mS-H)},\qquad
 H\coloneqq\frac{(kp_0-q_0)^2 f(w)-(q_0-wp_0)^2 f(k)}{k-w}.
 \tag{19}
\]
The numerator defining \(H\) vanishes identically when \(k=w\); consequently \(H\) is a polynomial in \(u,v,k,w,p_0,q_0\) (its expression at \(k=w\) is the polynomial extension). It is of degree at most one in \(v\). This matters if \(v\) diverges.

There is **no division by a difference involving \(v\)** or by \(f(k),f(w)\) in this derivation. In particular it holds if \(v=w\), \(v=k\), \(u=w\), \(u=k\), or one of the nodes is zero. The only divisions are by \(\chi,B,U,W,b_5\), whose nonvanishing has been or will be checked.

If \(u,a\) remain bounded and \(\delta\le1/2\), \(m\) is bounded uniformly independently of \(v,k,w\). Indeed direct expansion gives
\[
 m=\mathbf b^T\mathbf c^4-2u\,\mathbf b^T\mathbf c^3
      +u^2\mathbf b^T\mathbf c^2
      -2a\,\mathbf b^T\!C^2\mathbf d
      +2ua\,\mathbf b^T\!C\mathbf d+a^2\mathbf b^T\mathbf d^2 ,
 \tag{20}
\]
and each moment in (20) has the bounded target in (11). Although the individual components of \(\mathbf P\) can diverge, (20) controls their signed square moment.

## 3. Proof of the uniform quadratic lower estimate

We now exclude a sequence of real tableaux with \(\delta M^2\to0\). All estimates and convergence statements refer to that sequence or a stated subsequence.

First \(\delta=0\) is impossible: (12)–(14) would give \(U=u\ne0\) and \(k=w=1\), whereas (16) would then imply \(1/30=1/24\). If \(M\) had a bounded subsequence, compactness of the finite-dimensional bounded coefficient set and continuity of the polynomial order conditions would give exactly such a forbidden tableau in the limit. Thus \(M\to\infty\) and \(\delta\to0\), and (6) applies eventually.

We handle two possibilities for the second abscissa: either \(|u|=O(\delta)\) along a subsequence, or \(\delta/|u|\to0\). Every sequence has a subsequence of one of these types, by passing to a convergent subsequence of \(|u|/\delta\) in the extended nonnegative real line.

### Case A: \(|u|=O(\delta)\)

Here \(M^2|u|\to0,\ a\to2,\ U\to0\) by (12). Equation (6) shows \(|D|\le M|u|=o(M^{-1})\); (8) gives
\[
 |v|^2\le |uv|+|aD|,\qquad v=o(M^{-1/2}).
 \tag{21}
\]
For the second conclusion, use \(|uv|\le(|u|^2+|v|^2)/2\), so \(|v|^2\le|u|^2+2|aD|=o(M^{-1})\).

Moreover \(u/v\to0\): since \(\chi\ne0\) and \(a\to2\), \(v\ne0\) eventually, and \(|v(v-u)|=|aD|\ge cM^{-3}\) for some fixed \(c>0\) by (6). A subsequence with \(|v|\le C|u|\) would contradict this, because \(|u|=o(M^{-2})\). We have
\[
 D/v^2=(1-u/v)/a\longrightarrow1/2.
 \tag{22}
\]
The chain relation \(|B|=\chi/(|zD|)\ge1/(240M|D|)\) implies \(|B|\to\infty\). The right side of the first identity in (15) tends to \(1/20\), so \(k(k-u)(k-v)\to0\). As \(u,v\to0\), this forces \(k\to0\). (If \(|k|\ge\epsilon>0\) along a subsequence, \(|k-u|,|k-v|\ge|k|/2\) eventually, a contradiction.)

We claim \(Mk^2\to0\). If \(|k/v|\) is bounded on a subsequence, this follows from (21). On a subsequence with \(|k/v|\to\infty\), (15) gives \(Bk^3\to1/20\). Equations (9)–(10) imply
\[
 \frac{E}{k^2}=\frac{1-u/k-U/(24Bk^2)}a\longrightarrow1/2,\qquad
 \frac{zv}{k^3/v}=\frac{\chi v^2}{D\, Bk^3}\longrightarrow1/3 .
\]
These divisions are valid eventually: \(k/v\) is unbounded with \(v\ne0\), \(a\to2\), and \(Bk^3\to1/20\ne0\). Thus \(E/(zv)\to0\). Since \(E=a_{42}u+zv\), for sufficiently late terms
\[
 |zv|\le2M|u|,\qquad
 |k|^3\le 12M|uv|,\qquad
 (Mk^2)^{3/2}\le12(M^2|u|)(\sqrt M\,|v|)\longrightarrow0 .
\]
The middle estimate uses \(|zv/(k^3/v)|\ge1/6\) eventually. This proves the claim: any subsequence violating it has a further subsequence of one of these two types.

Now \(M u^2,M v^2,M k^2\to0\), with all three abscissae tending to zero. Hence the first four stages make vanishing contributions to the moments \(\mathbf b^T\mathbf c^j\) for \(j=2,3,4\). By (11),
\[
 b_5w^2\to1/3,\qquad b_5w^3\to1/4,\qquad b_5w^4\to1/5 .
\]
Taking limits in the exact equality \((b_5w^3)^2=(b_5w^2)(b_5w^4)\) would give \(1/16=1/15\), impossible. This contradiction does not require bounded \(w\) or \(b_5\).

### Case B: \(\delta/|u|\to0\)

By (12), \(U/u\to1\); in particular \(U\ne0\) eventually. Equations (13)–(14) then give \(k,w\to1\), and quantitatively, once \(|U/u|\ge1/2\),
\[
 |1-k|\le80\delta\frac{1+|u|}{|u|},\qquad
 |1-w|\le144\delta\frac{1+|u|}{|u|}.
 \tag{23}
\]
From (16),
\[
 \frac{(k-w)b_4}{B}=
        \frac{\mathbf b^T\!CA\mathbf d-w\mu}{\chi}\longrightarrow-1 .
\]
In particular \(W=k-w\ne0,\ b_4\ne0\) eventually; also
\[
 |B|\le2M|W|\le448M\delta\frac{1+|u|}{|u|},\qquad
 \frac{M|uB|}{1+|u|}\longrightarrow0.
 \tag{24}
\]
Thus every use of (19) below has \(U,W,B,b_5\ne0\).

Pass to a subsequence on which \(u\) has a limit in the extended real line. We first take its limit to be zero.

**Case B1: \(u\to0\).** Then \(M|uB|\to0\). If \(B\) did not tend to zero, pass to a subsequence with \(|B|\ge c>0\). On it, \(M|u|\to0\) and \(D\to0\), so (8) and \(a\to2\) imply \(v\to0\). The first identity in (15), with \(k\to1\), now gives \(B\to1/20\). Its second identity gives \(E\to1/2\). But by the chain identity and (8),
\[
 zv=\frac{\chi a}{B(v-u)} .
\]
Here \(v,u\to0\) while \(\chi,a,B\) have nonzero limits, so \(|zv|\to\infty\). The denominator \(v-u\) is nonzero eventually by (8), since \(aD\ne0\). This contradicts \(E-zv=a_{42}u\to0\). Therefore \(B\to0\).

We show \(v\to3/5\). If \(|v|\to\infty\) along a subsequence, divide the first identity in (15) by \(v\): its left side tends to zero while its right side tends to \(-1/12\), using \(u\to0\). Hence \(v\) is bounded; the same identity now implies \(1/20-v/12\to0\). By (8), \(D\to9/50\). Its second identity gives \(BE\to0\), since \(k-v\to2/5\) and \(\mathbf b^T\!AC\mathbf d-v\mu\to 1/40-(3/5)/24=0\). Consequently
\[
 B u a_{42}=BE-Bzv=BE-\frac{\chi v}{D}\longrightarrow-1/36 .
\]
This is impossible by \(|B u a_{42}|\le M|uB|\to0\). This proves the contradiction for every subsequence with \(u\to0\).

**Case B2: \(u\) bounded away from zero.** This includes unbounded \(u\), since \((1+|u|)/|u|\) is bounded. By (24), \(M|B|\to0\), hence
\[
                 B\to0,\qquad |D|\ge1/(240M|B|)\to\infty .
 \tag{25}
\]
Pass to a subsequence with an extended real limit of \(v\) also.

* If both \(|u|,|v|\to\infty\), divide the first identity in (15) by \(uv\). Its left side is \(Bk(k/u-1)(k/v-1)\to0\), while its right side tends to \(1/6\), a contradiction.

* If \(|u|\to\infty\) and \(v\) is bounded, divide that identity by \(u\). Its left side tends to zero, while its right side is asymptotic to \(-1/12+v/6\); thus \(v\to1/2\). Equation (12) gives \(a/u\to-5\). Hence
  \[
   D=\frac{v(v/u-1)}{a/u}\longrightarrow1/10,
  \]
  contradicting (25).

* If \(u,v\) are both bounded, (8), (12), and (25) imply \(a\to0,\ u\to2/5\). The first identity in (15) then gives \(v\to1\).

* If \(u\) is bounded and \(|v|\to\infty\), divide the first identity in (15) by \(v\). Its left side tends to zero, while its right side is asymptotic to \(-1/12+u/6\), so \(u\to1/2\).

For the last two cases we use the square-moment identity (19). In both, \(u\) is bounded away from zero and \(u,a\) remain bounded. Thus \(p_0,q_0,m\) are bounded by (12) and (20), while \(U\to u_0\ne0\) and \(j=q_0-wp_0\to-u_0/24\).

If \(u\to2/5,v\to1\), all the arguments of \(H\) are bounded, so \(H\) is bounded because it is a polynomial, even though \(W\to0\). The expression for \(S\) in (17) is also bounded. Meanwhile
\[
 T\longrightarrow1/4-(2/5+1)/3+(2/5)/2=-1/60.
\]
The left side of (19) therefore tends to a nonzero number, while its right side tends to zero because \(B\to0\).

If \(u\to1/2,|v|\to\infty\), divide (19) by \(v\). The polynomial \(H\) is affine in \(v\), with coefficients bounded here, so \(H/v\) is bounded. The same holds for \(S/v\), since \(T/v\) and \(f(k)/v=k(k-u)(k/v-1)\) are bounded and \(U\) is bounded away from zero. In fact
\[
 T/v\longrightarrow-1/3+(1/2)/2=-1/12.
\]
Again the left side tends to a nonzero number and the right side tends to zero. This handles both signs of infinity, without hypotheses on clock separation.

These possibilities exhaust the extended real limits in Case B. Cases A and B both being impossible, there can be no sequence with \(\delta M^2\to0\). The infimum of this nonnegative product over all real five-stage explicit tableaux is therefore strictly positive, as claimed in (2).

## 4. Consequences and scope

The companion algebraic construction has \(\delta M^2\) tending to the constant in (3), and all moments through order four and the four tall order-five moments exact. Its continuous family also gives the upper bound \(O(M_{\rm cap}^{-2})\) for every sufficiently large coefficient cap. The lower proof in Section 3 applies to every real tableau; hence the sharp exponent is two in each of these three nested classes.

The conclusion concerns coefficient magnitudes and relative rooted-tree residuals, not deterministic floating-point rounding or truncation error on a specific differential equation. The construction's adversarial coefficient perturbation sensitivity actually grows faster than its largest coefficient (see the exact-H packet). No claim of a universal numerical-accuracy score follows.

**Proof status.** Written mathematical proof with elementary support identities, explicit uniform estimates, and subsequence exclusion over the reals. The companion `verify.py` checks the exact identities with generic symbolic algebra and with non-generic rational tableaux, the polynomial quotient in (19), all target constants and the estimates used in the proof. The finite replays are not a replacement for the all-tableau argument. No Lean-native formalization or optimal leading constant is claimed.

Reproduce with `python verify.py` (Python and SymPy). The exact-H construction and the previous fourth-power universal lower bound are recorded by source hashes in `INPUTS.sha256`.
