# Fourteen-stage L-stable strict SDIRK of exact order eight

The two [11-stage A-stable methods](../sdirk-eight-a-stability/README.md) each extend to a real-algebraic 14-stage L-stable method of exact order eight. With the [11-stage lower bound for ordinary order eight](../sdirk-eight-coefficient-domain-transfer/README.md), the real L-stable minimum lies between **11 and 14 stages**. The construction uses exact algebraic arithmetic and certified interval signs, not an end-to-end Lean proof.

## Order preservation

Use either A-stable tableau $(A,\mathbf b)$ with common diagonal $\gamma=2/(1+3s)>0$, where $s$ is the middle cubic root. With one-based indices, define
\[
 \mathbf c\coloneqq A\mathbf1,\quad
 \mathbf v\coloneqq A(\mathbf c^{\odot4}),\quad
 \lambda\coloneqq\frac{v_{11}-v_7}{v_3-v_{10}},\quad
 \boldsymbol\delta\coloneqq\mathbf e_{11}-\mathbf e_7-\lambda\mathbf e_3+\lambda\mathbf e_{10}.
 \tag{1}
\]
The denominator is nonzero. Exact arithmetic in the degree-12 coefficient algebra checks $\boldsymbol\delta^\top\!\boldsymbol\Phi_t(A)=0$ for every rooted tree of size at most six (37 conditions). Here $\mathbf v$ is the Butcher weight vector of the extension of the four-leaf bush.

Keep the original eleven stages. Write $\mathbf a^\top\coloneqq\mathbf e_{11}^\top\!A-\gamma\mathbf e_{11}^\top$ for the former last row without its diagonal. Add three rows with the following coefficients; a zero in the table is an actual zero.

| Stage | Columns 1–11 | Column 12 | Column 13 | Column 14 |
|---|---|---:|---:|---:|
| 12 | $\mathbf a^\top+\boldsymbol\delta^\top$ | $\gamma$ | 0 | 0 |
| 13 | $\mathbf a^\top-\mathbf e_{11}^\top$ | 1 | $\gamma$ | 0 |
| 14 | $\mathbf a^\top-\mathbf e_{11}^\top$ | 0 | 1 | $\gamma$ |

Assign the new stages weights $0,\alpha,\beta$ and decrease $b_{11}$ by $\alpha+\beta$. To see why order is unchanged, work in formal series in the step size $h$. The difference between stage 12 and stage 11 is $O(h^7)$: the extra input $h\boldsymbol\delta^\top$ annihilates the coefficients of the old vector of stage derivatives through $h^5$, and the implicit diagonal term only multiplies differences by $h$. In each subsequent row the new input is $h$ times the preceding difference of stage derivatives. Thus stages 13 and 14 differ from stage 11 by $O(h^8)$ and $O(h^9)$ respectively. The changed output has another factor $h$, so every rooted order condition through eight is preserved for arbitrary $\alpha,\beta$.

## Stiff limit and A-stability

Choose
\[
 r_\infty\coloneqq 1-\mathbf b^\top\!A^{-1}\mathbf1,\quad
 w\coloneqq\frac{\gamma^2 r_\infty}{\boldsymbol\delta^\top\!A^{-1}\mathbf1},
 \quad \alpha\coloneqq 2w/5,\quad \beta\coloneqq-3\gamma w/5 .
 \tag{2}
\]
The interval proof certifies that the denominator excludes zero on both branches. If $R_0$ is the original stability function and $D(z)\coloneqq\boldsymbol\delta^\top(I-zA)^{-1}\mathbf1$, the three added stage amplifications relative to the old stage 11 are $[z/(1-\gamma z)]^jD(z)$ for $j=1,2,3$. Therefore
\[
 R_{\rm new}(z)
 =R_0(z)+\alpha\frac{z^3D(z)}{(1-\gamma z)^2}
        +\beta\frac{z^4D(z)}{(1-\gamma z)^3}.
 \tag{3}
\]
Since $zD(z)$ tends to $-\boldsymbol\delta^\top\!A^{-1}\mathbf1$, the last two terms tend to $-2r_\infty/5$ and $-3r_\infty/5$. This gives the zero stiff limit exactly.

Put $u=\gamma z$ and write $R_{\rm new}(z)=P(u)/(1-u)^{14}$. The first five coefficients of the real polynomial $(1+y)^{14}-P(i\sqrt y)P(-i\sqrt y)$ vanish by order eight and evenness on the imaginary axis. Exact outward intervals make all ten higher coefficients strictly positive on each branch. This proves $|R_{\rm new}(z)|\le1$ on the imaginary axis. The only possible pole is $1/\gamma>0$, and the zero limit allows application of the maximum modulus principle on growing left half-discs. Thus both methods are A-stable and hence L-stable.

The cleared order-nine bush residual $9\mathbf b_{\rm new}^{\top}\!\mathbf c_{\rm new}^{\odot8}-1$ lies in $(-0.000438437,-0.000438436)$ for both methods. Their order is exactly eight. The two-stage variant with only one new nonzero output weight fails A-stability on all twelve original conjugates. That does not exclude other 11–13-stage constructions.

## Replay

Run from this directory with Node.js.

~~~sh
sha256sum -c SHA256SUMS
sha256sum -c prior.sha256
node order-exact.js ../sdirk-eight-a-stability/replay.js | cmp - expected-order.jsonl
node stability.js ../sdirk-eight-a-stability/replay.js | cmp - expected.jsonl
node modular.js ../sdirk-eight-field-density/reconstruct.js | cmp - expected-modular.jsonl
node two-stage-exclusion.js ../sdirk-eight-a-stability/replay.js | cmp - expected-two-stage.jsonl
~~~

The modular replay checks all 200 rooted order conditions on the literal extension at the specified roots modulo 43 and 1849. It is independent corroboration, not a substitute for the characteristic-zero order and stability proofs. The legacy output keys `weight12` and `weight13` in the interval transcript are zero-based: they are the weights of stages 13 and 14 here.
