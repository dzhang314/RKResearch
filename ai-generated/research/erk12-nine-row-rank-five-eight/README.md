# Two residuals describe the fixed-prefix ERK12 rank-\((5,8)\) branch

The matrix \(H_9\) is the literal unit-clock nine-stage decoder, the
first output of [front()](../erk12-twenty-f9-r4-radau-eleven/profiles.py)
with no dilation. The [published 20-stage tableau](../erk12-f9-offmesh-interleaved-repeat-twelve/README.md) uses \(H_9/2\) as its leading block. The scale \(\rho\) here is relative to \(H_9\), not to that published block:
\[
       A_{1:9,\,1:9}=\rho H_9,\qquad
       T\coloneqq A/\rho,\qquad 0\ne\rho\in\mathbb R .
\tag{N}
\]

**Result.** For a strict continuation with the leading block in (N), assume the actual pure rank at grade five is five. The pure rank at grade six is eight exactly when two explicit residuals span a line. This gives two causal cases: the primitive residual vanishes identically, or the quadratic residual is one fixed multiple of it. Only in the former case can the line appear before either of the two known prefix-zero weight-vector combinations becomes nonzero. Both cases admit exact rational two-row continuations on the original physical prefix.

These are restrictions and witnesses for the **actual low-grade spaces**, not weighted order-twelve tableaux. They describe the fixed-prefix \((5,8)\) branch without assuming the identities that required rank \((5,7)\). There is no change to the 19–20 real ERK12 interval.

## 1. Keep the two grade-six residuals

With \(T\) as in (N), use the [grade-five identities and basis](../erk12-nine-row-first-profile-departure/README.md) for
\[
 \mathbf x\coloneqq T\mathbf1,\qquad X\coloneqq\operatorname{diag}(\mathbf x),
 \qquad
 \begin{aligned}
 \mathbf d&\coloneqq T\mathbf x-\tfrac12 X\mathbf x,\\
 \mathbf e&\coloneqq TX\mathbf x-\tfrac13 X^2\mathbf x,\\
 \mathbf z&\coloneqq T\mathbf e,\qquad \mathbf w\coloneqq TX^2\mathbf e .
 \end{aligned}\tag{1}
\]
Here grade is rooted size minus one and \(F_j\) is the span of genuine Butcher weight-vector differences from their nominal polynomial evaluations through grade \(j\). At grade five restriction to the literal head is injective. In particular, \(d_i=0\) or \((x_i,d_i,e_i)=(1/3,-1/18,-1/81)\), and
\[
                 (x_i-1)(z_i-x_i e_i/2)=2d_i/81 .
\tag{2}
\]
When \(x_i\ne1\) this gives \(z_i=x_i e_i/2-d_i/27\). No two-value rule for \(e_i\) is used.

The two grade-six differences that would vanish at rank seven are now retained:
\[
\begin{aligned}
 R_i&\coloneqq (T X^4\mathbf x)_i
 -\left[x_i^6/6-61d_i/270+(4/3-6x_i/5+5x_i^2/4-x_i^3)e_i-11z_i/10+3w_i/2\right],\\
 D_i&\coloneqq e_i^2-2d_i-(-30+505x_i/3-1220x_i^2/3+815x_i^3/3)e_i-54z_i .
\end{aligned}\tag{3}
\]
Both are genuine pures of grade six and vanish on the nine-row head. The actual space is
\[
 F_6=\operatorname{span}(\mathbf d,\mathbf e,X\mathbf e,X^2\mathbf e,\mathbf z,
                         X^3\mathbf e,\mathbf w)
                 \ \oplus\ \operatorname{span}(\mathbf R,\mathbf D).
\tag{4}
\]
To check completeness, extension through grade six applies \(T\) to the nine grade-four basis columns from the first-departure proof and to the additional grade-five columns \(X^4\mathbf x,X^2\mathbf e\). The nine transitions are unchanged by grade-five injectivity. The two new images give \(\mathbf R\) and \(\mathbf w\). Multiplication by a scalar power is repeated multiplication by \(X\); the only new clock multiple is \(X^3\mathbf e\). For products of two pures at total grade at most six, the only products beyond \(\mathbf d^2,\mathbf d\odot\mathbf e\) are \(\mathbf d\odot X\mathbf e,\mathbf d\odot\mathbf z,\mathbf e^2\). The first is \(-\mathbf d/243\) by the lower-grade identities. The second vanishes since \(d_i\ne0\) in (2) forces \(z_i=0\). The third gives \(\mathbf D\). Extension and rooted sum generate the actual rooted weight vectors, so this accounts for every grade-six pure. The seven listed base vectors have an invertible head minor. This gives the direct sum and proves the line criterion.

## 2. The first physical departure distinguishes the cases

Put
\[
\begin{aligned}
 K(u)&\coloneqq u(u-\tfrac12)(u-1),&
 Q(u)&\coloneqq(u-\tfrac13)(u-\tfrac23),&
 P(u)&\coloneqq -30+(586u-1220u^2+815u^3)/3,\\
 \mathbf h&\coloneqq (X-\tfrac12I)(X-I)(\mathbf x+27\mathbf e),&
 \mathbf v&\coloneqq K(X)Q(X)\mathbf1,&
 \mathbf s&\coloneqq\mathbf h-18\mathbf v,\\
 \theta(u,e)&\coloneqq -\tfrac34(u-1)(2u-1)^2(u^3-u^2-6e).
\end{aligned}\tag{5}
\]
Both \(\mathbf h,\mathbf v\) vanish on the head. The unchanged transitions and (3) give
\[
                  (T\mathbf s)_i=\theta(x_i,e_i)-18R_i .
\tag{6}
\]
Indeed the image of \(\mathbf h\) uses only those transitions and the definition of \(\mathbf w\), while the image of \(\mathbf v\) gains \(R_i\) from its leading \(x^5\) term. Equation (2) also gives
\[
 D_i=
 \begin{cases}
   e_i(e_i-P(x_i)),&x_i\ne1,\\
   e_i^2-\tfrac{10}{3}e_i-54z_i,&x_i=1 .
 \end{cases}
\tag{7}
\]
Consequently the line has exactly the following two cases.

* **\(\mathbf R=0\), \(\mathbf D\ne0\).** The true causal equation is \(T\mathbf s=\theta(\mathbf x,\mathbf e)\). At the first nonzero pair \((h_i,v_i)\), the left side is zero by strictness and \(x_i\notin\{1/2,1\}\); hence \(e_i=x_i^2(x_i-1)/6\). The clocks \(0,1/3,2/3\) would give both entries zero, too. At that first departure the residual \(D_i\) is zero only at \(x_i=90/181\): substitute the displayed value of \(e_i\) in (7) and factor \(6P(u)-u^2(u-1)=(3u-1)(3u-2)(181u-90)\).
* **\(\mathbf R\ne0\), \(\mathbf D=\kappa\mathbf R\).** At the first nonzero pair, \(R_i=\theta(x_i,e_i)/18\); if \(x_i\ne1\), (7) becomes \(e_i(e_i-P(x_i))=\kappa\theta(x_i,e_i)/18\). If the residual at that row is zero then both residuals vanish there and the same factorization forces \(x_i=90/181\). This clock is not forced when the residual is already nonzero.

For the claim about an earlier residual, suppose all pairs through the current row are zero. The only possible clocks are \(0,1/3,1/2,2/3,1\) from \(v_i=0\). At \(0,1/3,2/3\), \(h_i=0\) implies \(e_i=-x_i/27=P(x_i)\) at the last two clocks and \(e_i=0\) at zero. Thus \(\theta=D_i=0\) there. At \(1/2,1\), \(\theta=0\) regardless of \(e_i\). By strictness (6) makes \(R_i=0\) in all five cases. Therefore a nonzero line residual before the first nonzero pair requires \(\mathbf R=0\) and must occur at \(1/2\) or \(1\). This distinction does not depend on the output weights.

## 3. Exact continuations in both cases

One can choose each new \(x_i,d_i,e_i,z_i\) by (2) and its label rule, and choose all incoming suffix taps. The nine targets for \(T\) acting on the grade-four basis determine the nine taps from the head by its invertible evaluation matrix, after subtracting the prior suffix contributions. These transitions and the grade-five products give the actual grade-five rank. Equation (4), with the true residuals (3), then gives the grade-six rank.

Two examples, in normalized coordinates, are:
\[
\begin{array}{c|rrrr|rrrr}
 &\multicolumn{4}{c|}{\text{stage 10 }(x,d,e,z)}
 &\multicolumn{4}{c}{\text{stage 11 }(x,d,e,z)}\\
  \mathbf R=0 &1/2&0&1&1/4 &1/4&0&-1/128&-1/1024\\
  \mathbf D=0 &1/4&0&0&0   &2/5&0&0&0
\end{array}\tag{8}
\]
In both cases take the actual normalized tap \(T_{11,10}=1\). The tap computations and recursive verification of all 85 rooted trees through seven vertices are in the replay. In the first continuation the genuine quadratic residual at 10 is \(25/24\), with \(h_{10}=v_{10}=0\), and the first nonzero pair occurs at 11. In the second the primitive residual at 10 is \(-3/8192\), the first pair is already nonzero there, and the pair at 11 is independent. The earlier rank-\((5,7)\) tenth-row witness retains both zero residuals and is unchanged.

From this packet's directory, with SymPy installed, run:

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B verify.py ../erk12-nine-row-first-profile-departure/verify.py
~~~

Neither example selects output weights. In a full width-19 order-twelve completion, the [known rank ledger](../erk12-nineteen-high-pure-rank/README.md) additionally forces first-adjoint alignment, full numerical rank at grade ten, and both a repeated living clock and a living grade-six spill. Those global requirements, and the rank-\((5,7)\) and other-prefix cases, are not resolved by the local witnesses.

An independent rational reconstruction produced the same two eleven-row witnesses and checked the full residual basis against all 85 rooted-tree evaluations. Neither witness contains output weights.
