# The first departure from the fixed ERK12 prefix is forced

Let a real 19-stage explicit Runge–Kutta tableau of order twelve start with a nonzero real dilation \(\rho\) of the literal nine-row head in [the 20-stage construction](../erk12-f9-offmesh-interleaved-repeat-twelve/README.md). Assume that its grade-six pure space has dimension seven, the \((f_5,f_6)=(5,7)\) branch of the fixed-prefix rank reduction.

**Result.** Two independent combinations of Butcher weight vectors, both zero on the head, are defined below. The first physical row \(j\) where they are not both zero must have normalized abscissa \(90/181\) and cubic primitive defect \(-122850/5929741\). The ratio of the two reads at that row is \(9/2\). This is independent of the output weight at the row and of every later tap. In addition, \(j\le13\). Unless \(55\rho^3-66\rho^2+30\rho-5=0\), the stronger \(j\le12\) holds. The cubic has exactly one real root, in \((0,1)\). This is a local and chronological restriction, not an exclusion of nineteen stages.

## 1. Derive the first physical departure

Normalize by \(T\coloneqq A/\rho\), write \(\mathbf x\coloneqq T\mathbf1\), \(X\coloneqq\operatorname{diag}(\mathbf x)\), and use the pure vectors
\[
\begin{split}
 \mathbf d&\coloneqq T\mathbf x-X\mathbf x/2,\qquad
 \mathbf e\coloneqq TX\mathbf x-X^2\mathbf x/3,\\
 \mathbf z&\coloneqq T\mathbf e,\qquad
 \mathbf w\coloneqq TX^2\mathbf e .
\end{split}\tag{1}
\]
The grade of a weight vector is the number of vertices minus one. Its *nominal polynomial* is \(nu^{n-1}/t!\) for a tree \(t\) of size \(n\). A pure vector is the difference between a linear combination of weight vectors and the evaluation of its nominal polynomial. The prefix has pure rank seven through grade six, so restricting the full pure space through grade six to the first nine coordinates is injective. Consequently any identity of grade at most six that is true on the prefix and has zero nominal polynomial holds on all stages. The verifier independently enumerates the 85 trees through seven vertices and audits the lifts used here.

Use the following polynomials and vectors:
\[
\begin{aligned}
 K(u)&\coloneqq u(u-\tfrac12)(u-1),&
 Q(u)&\coloneqq (u-\tfrac13)(u-\tfrac23),\\
 P(u)&\coloneqq -30+(586u-1220u^2+815u^3)/3,\\
 \mathbf h&\coloneqq (X-\tfrac12I)(X-I)(\mathbf x+27\mathbf e),&
 \mathbf v&\coloneqq K(X)Q(X)\mathbf1,\qquad
 \mathbf s\coloneqq \mathbf h-18\mathbf v .
\end{aligned}\tag{2}
\]
The vectors \(\mathbf h,\mathbf v,\mathbf s\) have grade at most five, and nominal polynomials \(K,KQ,K-18KQ\), respectively. They are zero on the nine-row head. The identities needed to determine their first departure are
\[
\begin{gathered}
 (x_i-1/3)d_i=0,\qquad d_i(d_i+1/18)=0,\qquad
 d_i(e_i+1/81)=0,\\
 (x_i-1)(z_i-x_i e_i/2)=2d_i/81,\qquad
 e_i^2=2d_i+(-30+505x_i/3-1220x_i^2/3+815x_i^3/3)e_i+54z_i,\\
 (T\mathbf s)_i=-\tfrac34(x_i-1)(2x_i-1)^2(x_i^3-x_i^2-6e_i).
\end{gathered}\tag{3}
\]
The last identity follows by applying the exact transitions in (7)–(8) below to (2). Both sides have nominal polynomial \(-3K^2\).

For \(x_i\ne1\), the first two lines of (3) give \(z_i=x_i e_i/2-d_i/27\) and \(e_i\in\{0,P(x_i)\}\). At a row with all earlier \(\mathbf h,\mathbf v\) entries zero, strictness forces \((T\mathbf s)_i=0\). If \(x_i=1/2\) or \(1\), both entries at this row are zero. Otherwise:

- With \(e_i=0\), the last line of (3) is \(-3K(x_i)^2=0\), so the only other possibility is \(x_i=0\), where both entries are again zero.
- With \(e_i=P(x_i)\), the last line equals \(\tfrac34(x_i-1)(2x_i-1)^2(3x_i-2)(3x_i-1)(181x_i-90)\). At \(1/3\) and \(2/3\), \(P(x_i)=-x_i/27\) and both entries are zero. The only remaining clock is \(90/181\), where \(v_i\ne0\), \(e_i=-122850/5929741\), and \(h_i/v_i=9/2\).

Thus every suffix row before the first departure has its clock in \(\{0,1/3,1/2,2/3,1\}\). Its whole profile through grade six also lies in the linear span of the prefix profiles. At the first four of these clocks the allowed \((d_i,e_i,z_i)\), together with \((T\mathbf v)_i=0\), force one of the corresponding literal profiles. At clock 1, \(d_i=0\), \(z_i=(e_i^2-(10/3)e_i)/54\), and \((T\mathbf v)_i=0\) fixes \(w_i=-e_i(201e_i+383)/7290\). These are at most quadratic in \(e_i\), so the profile is obtained by quadratic interpolation from the three prefix rows at clock 1. This does not justify deleting or merging any of those rows through higher grades.

## 2. Bound the position by strictness and one moment

For a tree combination \(\mathbf y\) of grade at most five and nominal polynomial \(p\), order twelve determines \(\mathbf b^{\mathsf T}\!T^k\mathbf y\) for \(k\le6\). In fact,
\[
 \mathbf b^{\mathsf T}\!T^k\mathbf y
 =\frac{\rho^{-k}}{k!}\int_0^1 p(t/\rho)(1-t)^k\,dt .
 \tag{4}
\]
Each extension applies \(T\) and takes the primitive of the nominal polynomial from zero, and costs one vertex. The equality follows from the elementary-weight condition and transposing the integrations. If \(Jp\) is the primitive from zero and \(k>0\), integration by parts gives
\[
 \mathbf b^{\mathsf T}\!T^k\mathbf y
 =\frac{\rho^{1-k}}{(k-1)!}\int_0^1 (Jp)(t/\rho)(1-t)^{k-1}\,dt .
 \tag{5}
\]
Both formulas apply also for negative \(\rho\).

For \(\mathbf s\), the primitive is \(-3K^2\), so (5) with \(k=6\) is nonzero. This proves there is a departure and that it occurs by row 13: in a strict 19-row matrix, \(T^6\) can act nontrivially only on the first thirteen input coordinates. At \(j=13\), put
\[
       \mathbf u\coloneqq\mathbf h-\tfrac92\mathbf v . \tag{6}
\]
Now \(\mathbf u\) vanishes through row 13, so \(\mathbf b^{\mathsf T}\!T^6\mathbf u=0\). Its nominal primitive is \(-3u^3(u-1)^3/4\), where \(u\) is the polynomial variable. Hence \(\int_0^1 t^3(t-\rho)^3(1-t)^5\,dt=0\); this integral is \(-(55\rho^3-66\rho^2+30\rho-5)/27720\). It is strictly decreasing in \(\rho\): its derivative is minus three times the integral of \(t^3(t-\rho)^2(1-t)^5\). It is positive at 0 and negative at 1. There is exactly one exceptional real scale, approximately \(0.41109027\).

A second chronological consequence is that a row with \(h_i\ne(9/2)v_i\) occurs by row 13 at nonexceptional scales, and by row 14 at the exceptional scale. In the latter case \(\mathbf b^{\mathsf T}\!T^5\mathbf u\ne0\): vanishing together with the \(k=6\) moment would, by \(t-\rho=(1-\rho)-(1-t)\), make the integral of \(t^3(t-\rho)^4(1-t)^4\) zero. Its integrand is nonnegative and not identically zero. Thus if the first departure is as late as 13, the second independent evaluation occurs at 14.

## 3. A parameterization of the grade-six rank constraint

This section is separate from the order-twelve restriction above. It characterizes normalized strict completions having \(f_6=7\). It does **not** assert order twelve for the \(A\) produced or specify an output vector.

The nine columns \(\mathbf1,\mathbf x,X\mathbf x,X^2\mathbf x,X^3\mathbf x,\mathbf d,\mathbf e,X\mathbf e,\mathbf z\) have determinant \(5/612220032\) on the head. The target entries of their images under \(T\), in the same order, are
\[
\begin{split}
 x,\quad &x^2/2+d,\quad x^3/3+e,\quad
 x^4/4-7d/30+(3/2-3x/5)e-3z/10,\\
 &x^5/5-38d/135+(11/15+14x/5-3x^2)e-8z/5,\\
 &-d/3+3e/2,\quad z,\quad
 -2d/81+(-7/9+11x/3-3x^2)e-2z/3,\quad
 d/27+(1/9-7x/6+x^2)e+2z/3 .
\end{split}\tag{7}
\]
There are two additional columns \(X^4\mathbf x,X^2\mathbf e\) through grade five. Their images under \(T\) have target entries
\[
 x^6/6-61d/270+(4/3-6x/5+5x^2/4-x^3)e-11z/10+3w/2,\qquad w .
 \tag{8}
\]
The vectors \(\mathbf h,\mathbf v\) of (2) replace these two columns by an invertible change of basis together with the nine columns above (their coefficients on \(X^2\mathbf e,X^4\mathbf x\) are \(27,1\) respectively, with no cross terms). The extension target for \(\mathbf v\) has coefficient \(3/2\) in \(w\). The combination \(\mathbf s\) eliminates this coefficient exactly, yielding (3).

Choose the actual normalized strict suffix block \(B\), the clocks \(x_i\), and the defect labels \(d_i,e_i\) for each suffix row. For \(x_i\ne1\), \(e_i\in\{0,P(x_i)\}\), and \(d_i\ne0\) only with \((x_i,d_i,e_i)=(1/3,-1/18,-1/81)\); for \(x_i=1\), \(e_i\) may be arbitrary and \(d_i=0\). The entry \(z_i\) is fixed by (3) both on and off 1. Let \(\mathbf v_{\rm tail},\mathbf s_{\rm tail}\) be the entries of the corresponding vectors on the ten suffix rows. Impose the single causal scalar condition
\[
 (B\mathbf s_{\rm tail})_i=-\tfrac34(x_i-1)(2x_i-1)^2(x_i^3-x_i^2-6e_i).
 \tag{9}
\]
Set \(w_i\) by equating the extension target for \(\mathbf v\) to \((B\mathbf v_{\rm tail})_i\), using its nonzero coefficient \(3/2\). For each row, subtract the contribution of prior suffix rows from the nine targets (7) and multiply by the inverse of the nine-column head matrix. This fixes its nine incoming prefix taps.

For sufficiency, (7)–(9) impose the required \(T\)-action on every polynomial or pure basis vector through grade five. The pointwise products needed through grade six follow from \(X\mathbf d=\mathbf d/3\), the expression for \(X\mathbf z\) in (3), and the product relations for \(d^2,de,d(xe),dz,e^2\). The first three follow directly from the labels, \(dz=0\) because a nonzero \(d\) forces \(z=0\), and the square of \(e\) is in (3). Extension applies \(T\) and rooted sum takes a pointwise product. Therefore the degree-filtered expansions hold by induction through grade six, and the pure space there is spanned by \(\mathbf d,\mathbf e,X\mathbf e,X^2\mathbf e,\mathbf z,X^3\mathbf e,\mathbf w\). These already have independent prefix restrictions. Conversely, for a strict tableau in the rank-seven branch the same identities are necessary by injectivity of restriction.

The full weighted order-twelve conditions still need to be enforced. The explicit rational 10th row in the verifier's output attains the prescribed first-departure profile immediately, with pure ranks unchanged, on exact recursion through seven vertices. It is not a weighted order-twelve witness.

Run **python3 -B verify.py** with SymPy for the exact checks. This is a written result with exact arithmetic; there is no Lean theorem.
