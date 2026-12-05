# General approximate-order obstruction with exponent \(p-3\)

For a real explicit Runge–Kutta tableau with exactly \(p\ge5\) stages, let
\[
 M\coloneqq\max(1,\max_{i>j}|a_{ij}|,\max_i|b_i|),\qquad
 \delta\coloneqq\max_{|t|\le p}|t!\,\mathbf b^T\!\boldsymbol\Phi_t(A)-1|.
 \tag{1}
\]

**Theorem.** For each fixed integer \(p\ge5\) there is a constant \(K_p>0\), independent of the tableau, such that
\[
                           \boxed{\delta M^{p-3}\ge K_p.}
 \tag{2}
\]
No lower-order condition needs to hold exactly. This improves the previous general \(p-1\) exponent. Order five is sharp by the companion construction with \(\delta=\Theta(M^{-2})\). The exponent at order six and above remains separated from the construction bounds; in particular (2) is not a sharp-rate claim there.

For comparison, the current optimal residual-decay exponent \(\alpha_p\) (the coefficient-capped minimum is asymptotic to a positive constant times \(M^{-\alpha_p}\)) has the following certified intervals, by the separate constructions and the earlier semialgebraic power-law result:

| Order | Constructive lower bound on \(\alpha_p\) | Upper bound from (2) |
|---:|---:|---:|
| 5 | 2 | 2 |
| 6 | 1 | 3 |
| \(p\ge7\) | \(1/(p-4)\) | \(p-3\) |

The order-six lower endpoint comes from the companion exact-order-five six-stage family with \(\delta=t\), \(M=5/t+O(1)\). For general \(p\), the uniform Euler-head construction gives \(\delta=\Theta(\varepsilon)\), \(M=\Theta(\varepsilon^{-(p-4)})\). Both source-hashed packets are listed in the inputs receipt. These intervals do not assert existence of exact order \(p\) with \(p\) stages.

This theorem is about approximating order \(p\) with **exactly \(p\) explicit stages**, not approximating an arbitrary target or the minimum stages for ordinary order. The \(K_p\) here is proved to exist; we do not give a numerical value.

## 1. Transfer to the first five stages

The key reduction is the same unary-extension operation used in the exact stage-count obstruction, but now we must keep track of the size of the effective weights.

Let \(r=p-5\). Extending a rooted tree \(t\) of order \(n\le5\) by \(r\) unary roots multiplies its weight vector by \(A^r\) and its tree factorial by \((n+r)!/n!\). Therefore the row
\[
 \boldsymbol\beta^T\coloneqq p!\,\mathbf b^T\!A^r
 \tag{3}
\]
evaluates every tree of order \(n\le5\) at
\[
 \frac{p!\,n!}{(n+r)!\,t!}
 \tag{4}
\]
up to relative error at most \(\delta\). Strict lower triangularity implies \((A^r)_{ij}=0\) when \(i-j<r\); hence \(\boldsymbol\beta\) is supported on the first five coordinates. Those coordinates of every weight vector are precisely the vectors obtained with the leading \(5\times5\) submatrix of \(A\).

The sum of the terms defining any coordinate of \(\mathbf b^T A^r\) contains at most \(p^r\) products of \(r+1\) entries, so the effective weight cap and tableau cap satisfy
\[
 \max_i|\beta_i|\le N,\qquad
 N\coloneqq p!\,p^{p-5}M^{p-4}\ge M\ge1 .
 \tag{5}
\]
The distinction between the two caps is essential. We prove below a five-stage obstruction with product \(MN\), not \(N^2\). Applying it to (3)–(5) yields (2).

## 2. A five-stage lemma with scaled moment targets

Consider any real five-stage explicitly triangular matrix, now denoted \(A\), and real vector \(\boldsymbol\beta\). Suppose its entries have absolute value at most \(M\), its weights have magnitude at most \(N\), and \(1\le M\le N\). All the following moments are approximated with relative error at most \(\delta\), with targets depending on the fixed \(p\ge5\):
\[
\begin{array}{c|c}
 \text{moment}&\text{target}\\\hline
 \boldsymbol\beta^T\mathbf c&p(p-1)(p-2)\\
 \boldsymbol\beta^T\mathbf c^2,\ \boldsymbol\beta^T\mathbf c^3,\
 \boldsymbol\beta^T\mathbf c^4 &2p(p-1),\ 6p,\ 24\\
 \boldsymbol\beta^T\mathbf d,\ \boldsymbol\beta^T\!C\mathbf d,\
 \boldsymbol\beta^T\!C^2\mathbf d,\ \boldsymbol\beta^T\mathbf d^2
   &p(p-1),\ 3p,\ 12,\ 6\\
 \boldsymbol\beta^T\!A\mathbf c^2,\ \boldsymbol\beta^T\!A\mathbf c^3,\
 \boldsymbol\beta^T\!A\mathbf d,\ \boldsymbol\beta^T\!AC\mathbf d
   &2p,\ 6,\ p,\ 3\\
 \boldsymbol\beta^T\!A^2\mathbf c^2,\ \boldsymbol\beta^T\!A^2\mathbf d,\
 \boldsymbol\beta^T\!CA\mathbf c^2,\ \boldsymbol\beta^T\!CA\mathbf d
   &2,\ 1,\ 8,\ 4
\end{array}
\tag{6}
\]
Here \(\mathbf c=A\mathbf1,\ C=\operatorname{diag}(\mathbf c),\ \mathbf d=A\mathbf c\), and vector powers are entrywise. Formula (4) gives exactly these targets. For \(p=5\) these are the ordinary targets multiplied by 120.

**Lemma.** For each fixed \(p\ge5\), under (6) there is a constant \(c_p>0\) with
\[
                              \delta MN\ge c_p.                     \tag{7}
\]

We prove the lemma by taking a sequence violating it (\(\delta MN\to0\)) and deriving a contradiction. Throughout the proof, the symbol \(p\) is fixed, not an asymptotic variable.

### Support identities and uniform estimates

As in the universal approximate order-five proof, write
\[
\begin{gathered}
 u\coloneqq c_2,\ v\coloneqq c_3,\ k\coloneqq c_4,\ w\coloneqq c_5,\quad
 B\coloneqq\beta_5 a_{54},\ z\coloneqq a_{43},\\
 D\coloneqq d_3=a_{32}u,\ E\coloneqq d_4=a_{42}u+zv,\quad
 \mu\coloneqq\boldsymbol\beta^T\!A\mathbf d,\quad
 \chi\coloneqq\boldsymbol\beta^T\!A^2\mathbf d=BzD.
\end{gathered}
\tag{8}
\]
Since \(\delta MN\to0\) implies \(\delta\to0\), \(\chi\to1\) and \(\mu\to p\). For \(\delta\le1/2\),
\[
 |u|\le M,\quad |v|\le2M,\quad |B|\le MN,\quad
 \frac1{2NM^2}\le |D|\le M|u|.
 \tag{9}
\]
In particular \(\chi,B,z,D,u,\beta_5\ne0\).

Define
\[
 a\coloneqq\frac{\boldsymbol\beta^T\!A^2\mathbf c^2-u\mu}{\chi},
 \qquad
 \mathbf P\coloneqq\mathbf c^2-u\mathbf c-a\mathbf d,\qquad
 U\coloneqq\frac{\boldsymbol\beta^T\!A\mathbf P}{p}.
 \tag{10}
\]
By explicitness \(v(v-u)=aD\), and \(\mathbf P\) is supported on stages 4 and 5. Its fourth component is \(J=k(k-u)-aE\); \(A\mathbf P=a_{54}J\mathbf e_5\), hence
\[
 BJ=pU,\qquad
 pU=\boldsymbol\beta^T\!A\mathbf c^2-u\,\boldsymbol\beta^T\mathbf d-a\mu .
 \tag{11}
\]
Using (6), for \(\delta\le1/2\) one obtains the uniform bounds
\[
 |a-(2-pu)|\le4p\delta(1+|u|),\quad |a|\le3p(1+|u|),\quad
 |U-u|\le8p\delta(1+|u|).
 \tag{12}
\]
For example the first error is at most \(2\delta(2+p|u|+|2-pu|)\). The bound on \(U-u\) follows by replacing each of the three moments in (11) by its target and then replacing \(a\) by \(2-pu\).

The row
\[
 \mathbf g^T\coloneqq\boldsymbol\beta^T\!A(I-C)
                             -(p-3)\boldsymbol\beta^T\!A^2
\]
satisfies \(g_5=0,\ g_4=B(1-k)\); its moment evaluations on \(\mathbf c,\mathbf c^2,\mathbf d\) have target zero, with errors bounded by \(2p(p-1)\delta,4p\delta,2p\delta\), respectively. Hence
\[
 |(1-k)U|=|\mathbf g^T\mathbf P|/p\le8p\delta(1+|u|).
\]
Also \(\boldsymbol\beta^T\!CA\mathbf P=wpU\); the target of the expression
\(\boldsymbol\beta^T\!CA\mathbf c^2-u\,\boldsymbol\beta^T\!C\mathbf d-a\,\boldsymbol\beta^T\!CA\mathbf d\)
at \(a=2-pu\) is \(pu\). Thus
\[
 |wU-u|\le32\delta(1+|u|),\qquad
 |(w-1)U|\le(32+8p)\delta(1+|u|).
 \tag{13}
\]

Two further identities, valid regardless of repeated or zero abscissae, come from support:
\[
\begin{aligned}
 Bk(k-u)(k-v)
 &=\boldsymbol\beta^T\!A\mathbf c^3
    -(u+v)\boldsymbol\beta^T\!A\mathbf c^2
    +uv\,\boldsymbol\beta^T\mathbf d,\\
 BE(k-v)&=\boldsymbol\beta^T\!AC\mathbf d-v\mu,\\
 \boldsymbol\beta^T\!CA\mathbf d&=w\mu+(k-w)\beta_4\chi/B .
\end{aligned}
\tag{14}
\]
For the first, pair the scalar polynomial \(x(x-u)(x-v)\) evaluated at the abscissae against \(\boldsymbol\beta^T A\), which ignores coordinate five. For the second pair \((C-vI)\mathbf d\); for the third use the fourth coordinate \(zD\) of \(A\mathbf d\).

### The two-stage square-moment identity

When \(U\ne0\) and \(W\coloneqq k-w\ne0\), let
\[
\begin{gathered}
 p_0\coloneqq\boldsymbol\beta^T\mathbf P,\quad
 q_0\coloneqq\boldsymbol\beta^T\!C\mathbf P,\quad
 m\coloneqq\boldsymbol\beta^T\mathbf P^2,\quad
 f(x)\coloneqq x(x-u)(x-v),\\
 T\coloneqq\boldsymbol\beta^Tf(\mathbf c),\qquad
 j\coloneqq q_0-wp_0,\qquad
 S\coloneqq WT-\frac{Bj f(k)}{pU}.
\end{gathered}
\]
The exact same two-point identity as in the \(p=5\) proof gives
\[
 \boxed{pUjT=B(mS-H)},\qquad
 H\coloneqq\frac{(kp_0-q_0)^2 f(w)-(q_0-wp_0)^2 f(k)}{k-w}.
 \tag{15}
\]
Indeed \(\beta_4 WJ=j\), \(\beta_5 WP_5=kp_0-q_0\), and \(S=W\beta_5 f(w)\) because \(J=pU/B\). Multiply
\(Wm=jJ+(kp_0-q_0)^2/(W\beta_5)\) by \(S\), then substitute, divide by \(W\), and multiply by \(B\). All required denominators are nonzero under the stated hypotheses and (9). There is no division by \(k-v\), \(u-v\), \(v-w\), \(f(k)\), or \(f(w)\).

The polynomial quotient \(H\) is indeed a polynomial (the numerator vanishes identically at \(k=w\)), and it is affine in \(v\). When \(u,a\) are bounded, \(m\) is bounded by expanding the square of \(\mathbf P\) and using (6). In that case (6), (12) also yield
\[
 p_0-2p(p-1)u\to0,\qquad
 q_0-p(p+2)u\to0 .
 \tag{16}
\]

## 3. Excluding small product \(\delta MN\)

Suppose \(\delta MN\to0\). An exact \(\delta=0\) term is impossible: (12)–(13) would give \(U=u\ne0,k=w=1\), contrary to the last identity in (14), whose targets would require \(4=p\). Thus we can pass to a subsequence with either \(|u|=O(\delta)\) or \(\delta/|u|\to0\), as before.

### A. Small second abscissa: \(|u|=O(\delta)\)

We have \(MN|u|\to0,\ a\to2,\ U\to0\). From (9), \(D=o(1/N)\); using \(v(v-u)=aD\) gives \(v=o(N^{-1/2})\). In detail, \(v^2\le u^2+2|aD|\), so the conclusion follows upon multiplication by \(N\). Also \(u/v\to0\): the lower bound \(|aD|\ge c/(NM^2)\) and \(NM^2u^2\to0\) rule out a subsequence \(|v|=O(|u|)\). Since \(aD\ne0\) eventually, \(v\ne0\). Thus \(D/v^2\to1/2\).

The chain gives \(|B|\ge1/(2M|D|)\to\infty\), because \(D=o(1/N)\) and \(N\ge M\). The first identity of (14) now has right side tending to 6, forcing \(k\to0\) as \(u,v\to0\).

If \(k/v\) remains bounded along a subsequence then \(Nk^2\to0\). On a subsequence with \(|k/v|\to\infty\), (14) gives \(Bk^3\to6\), (11) gives \(E/k^2\to1/2\), and the chain gives
\[
 \frac{zv}{k^3/v}=\frac{\chi v^2}{D\,Bk^3}\longrightarrow1/3 .
\]
As in the order-five proof, \(E/(zv)\to0\) (since \(v/k\to0\)), so \(E-zv=a_{42}u\) implies \(|k|^3\le12M|uv|\) eventually. Hence
\[
 (Nk^2)^{3/2}\le12(MN|u|)(\sqrt N\,|v|)\to0 .
\]
Both types of subsequences give \(Nk^2\to0\). All contributions to moments of \(\mathbf c^2,\mathbf c^3,\mathbf c^4\) from stages 1–4 now vanish. The last-stage moments would satisfy
\[
 \beta_5w^2\to2p(p-1),\quad \beta_5w^3\to6p,\quad \beta_5w^4\to24.
\]
Their exact product equality would imply \(36p^2=48p(p-1)\), i.e. \(p=4\), contrary to \(p\ge5\).

### B. \(\delta/|u|\to0\)

Then \(U/u\to1\) by (12), so \(U\ne0\) eventually. Equations (13) and the bound for \(g\mathbf P\) imply
\[
 |1-k|\le16p\delta\frac{1+|u|}{|u|},\qquad
 |1-w|\le(64+16p)\delta\frac{1+|u|}{|u|}.
\]
In particular \(k,w\to1\). The last identity of (14) gives
\[
 \frac{(k-w)\beta_4}{B}\longrightarrow4-p\ne0.
\]
This proves \(W\ne0,\beta_4\ne0\) eventually; (15) is valid from now on. It gives the bound on \(B\)
\[
 |B|\le2N|k-w|
       \le(128+64p)N\delta\frac{1+|u|}{|u|},\qquad
 \frac{M|uB|}{1+|u|}\to0 .
 \tag{17}
\]

**If \(u\to0\).** First show \(B\to0\). A subsequence with \(|B|\ge c>0\) would imply \(M|u|\to0,D\to0\), and then \(v\to0\) since \(a\to2\). From (14), \(B\to6,E\to1/2\). But \(zv=\chi a/[B(v-u)]\) would diverge in magnitude (its denominator nonzero by \(aD\ne0\)). This contradicts \(E-zv=a_{42}u\to0\). Hence \(B\to0\).

If \(v\) diverged in magnitude, dividing the first identity of (14) by \(v\) would give zero on the left and \(-2p\) on the right. Thus \(v\) is bounded and the same identity gives \(v\to3/p\). Now \(D\to9/(2p^2)\), and \(BE\to0\) since \(k-v\to1-3/p\ne0\) and the right side of the second identity of (14) tends to \(3-(3/p)p=0\). Consequently
\[
 B u a_{42}=BE-\chi v/D\longrightarrow-2p/3,
\]
contrary to \(|B u a_{42}|\le M|uB|\to0\) by (17).

**If \(u\) is bounded away from zero**, including either unbounded sign, (17) gives \(M|B|\to0,B\to0\), and the chain forces \(|D|\to\infty\). Pass to extended real limits of \(u,v\).
* If both diverge in magnitude, divide the first identity of (14) by \(uv\); the left side tends to 0 and the right side to \(p(p-1)\ne0\).
* If \(|u|\to\infty\) and \(v\) is bounded, divide it by \(u\). This gives \(v\to2/(p-1)\). Since \(a/u\to-p\), we obtain \(D=v(v/u-1)/(a/u)\to2/[p(p-1)]\), contradicting \(|D|\to\infty\).
* If both are bounded, \(a=v(v-u)/D\to0\), so \(u\to2/p\) by (12). The first identity in (14) gives \(6-4-2v\to0\), hence \(v\to1\).
* If \(u\) is bounded and \(|v|\to\infty\), divide that identity by \(v\) to obtain \(u\to2/(p-1)\).

For the final two cases, \(u,a\) and \(p_0,q_0,m\) remain bounded; \(U\to u_0\ne0\). By (16) and \(w\to1\), \(j\to p(4-p)u_0\ne0\).

In the bounded case, \(H,S\) are bounded by their definitions and polynomiality of \(H\), with \(U\) bounded away from zero. The target expansion
\[
 T=\boldsymbol\beta^T\mathbf c^3
       -(u+v)\boldsymbol\beta^T\mathbf c^2+uv\,\boldsymbol\beta^T\mathbf c
\]
gives \(T\to2(4-p)\ne0\) at \(u_0=2/p,v_0=1\). Thus the left side of (15) has a nonzero limit and the right side tends to zero.

In the unbounded-\(v\) case divide (15) by \(v\). The polynomial \(H\) is affine in \(v\) with bounded coefficients, so \(H/v\) is bounded. Also \(S/v\) is bounded because \(T/v\) and \(f(k)/v=k(k-u)(k/v-1)\) are bounded. However \(T/v\to-2p\ne0\) at \(u_0=2/(p-1)\). The two sides again have incompatible limits. No division by a clock difference involving \(v\) occurred.

Every possible subsequence has led to contradiction. This proves the lemma (7), and (5) implies (2) with \(K_p=c_p/(p!p^{p-5})>0\).

## 4. Reproduction and status

The companion `verify.py` checks the scaled target table from tree factorials and extension counts, the support and row-size transfer, the explicit error envelopes, and all \(p\)-dependent nonzero constants. It imports no private or large evidence; the general two-point polynomial identity is the same as in the source-hashed universal \(p=5\) packet.

All limit arguments above are mathematical proofs over the reals, with exact polynomial checks and no assumption of generic, bounded, or distinct clocks. Two separate coefficient caps were used in the scaled-moment lemma, including the unbounded-clock cases. The mathematical result is not yet formalized in Lean. The companion universal \(p=5\) lower proof was independently audited. A separate worker also checked the transfer (3)–(5) and every target in (6), including the \(p=5\) endpoint; (2) extends the proof to the scaled targets and effective weights of a \(p\)-stage tableau.
