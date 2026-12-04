# Sharp orders for two predecessors with nonnegative output weights

Consider explicit Runge–Kutta with at most two nonzero entries per row of \(A\), without a bandwidth restriction. With nonnegative output weights, the maximum order is eight. Every order-eight method in this class needs a negative abscissa at a stage with positive output weight. If all such abscissae must be nonnegative, the maximum is seven, attained even with nonnegative \(A\), nonnegative weights, and all abscissae in \([0,1]\). The upper limits hold over ordered fields; the witnesses are rational. No minimum-stage or stability claim is made.

## Why order eight needs a negative abscissa

The [nonnegative-output bound](../rk-bandwidth-two-sharp-order/README.md#why-negative-output-weights-are-needed) already rules out order nine. For an order-eight method, squaring the degree-two and degree-three stage defects and applying the order conditions forces each positive-weight row to integrate monomials through degree two exactly on \([0,c_i]\). If \(c_i=0\), its at most two coefficients have both zero sum and zero first moment, so the row contributes zero to every polynomial moment.

If \(c_i>0\), normalize its two weights and two abscissae by \(c_i\). The resulting rule integrates degree two on \([0,1]\). It has two distinct nodes: otherwise the square of its linear nodal polynomial would have zero quadrature and positive integral. The weights are positive by exactness on the squares of the linear Lagrange basis polynomials. In centered coordinates on \([-1,1]\), its monic nodal polynomial is \(X^2-sX-1/3\); its exact integral is zero, fixing the constant. The nodal recurrence gives fourth and sixth moments \(s^2/3+1/9\) and \(s^4/3+s^2/3+1/27\).

For \(k=1,\ldots,7\), take the order-eight tree with one corolla child of size \(k\) and \(7-k\) additional leaves at the root. Its condition is
\[
\sum_i b_i c_i^{7-k}(A\mathbf{c}^{\odot(k-1)})_i=\frac{1}{8k}.
\]
Here the power is componentwise, including the constant vector at power zero. If every positive-weight abscissa is nonnegative, the normalized rules with masses \(8b_i c_i^7\) form a probability mixture exact through degree six. The fourth and sixth centered moments \(1/5\) and \(1/7\) force \(\mathbb E s^2=4/15\) and \(\mathbb E s^4=16/315\), hence variance \(-32/1575\) for \(s^2\). This is impossible over an ordered field.

## Rational constructions

In centered coordinates take the mean-zero rule with nodes \(h,-1/(3h)\), paired with its reflection in equal proportions. Mix the pairs \(h=2/3\) and \(h=1\) with masses \(32/75,43/75\). This gives exactness through degree five and sixth-moment excess \(89/272160\) after rescaling to \([0,1]\).

A group at clock \(t\) chooses an inner rule and one predecessor from each of the two recursively generated groups at the scaled donor clocks. Use one genuine two-tap row for each pair of choices, with row coefficients equal to \(t\) times the rule weights. The group weights are the products of the rule and predecessor choice probabilities. Repeat for finitely many levels starting from the zero stage. The exact replay assigns each child of a rooted tree to one of the two donors, and their products at one donor are evaluated by rooted sums. This computes the finite tableau without expanding large repeated groups.

For order seven, use this inner rule and the positive interpolatory rule on \(0,1/7,\ldots,1\) for the output clocks. For order eight, add clock \(-1\) with output mass \(10^{-7}\), subtracting that mass times the Lagrange weights at \(-1\) from the original eight weights. They stay positive and preserve the outer moments through degree seven. At \(-1\), blend the base inner rule with the wider reflected mixture \(h=2/3,1000\), both with \(\mathbb E s^2=4/15\). Choose the blend to give sixth-moment excess \(12361121/30240\); the extra clock contributes with the opposite sign because the exceptional stage profile scales by the seventh power of its clock. Keep the base rule for every lower group.

Run **node nonnegative-output-orders-seven-eight.js**. The exact rational replay checks the positivity and clock constraints and all 85 and 200 original rooted-tree conditions, respectively. No claim is made that the two predecessors are immediately adjacent.
