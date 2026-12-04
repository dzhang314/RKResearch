# Two independent scalar parameters at a classical Lobatto quadrature

Delay the first measured stage of the [five-rough moving inlet](../dirk14-eight-row-five-rough-moving-real-inlet/README.md) by one physical row. An additional rough clock is now restricted by just a quadratic; both roots are admissible in the example below. The measured row comes ninth, at which point its own full forward system is invertible. Consequently its earlier scalar compatibility condition is no longer needed. This frees a **second genuine scalar parameter**. This is an inlet and quadrature certificate, not a twenty-stage method of order fourteen.

At the base, use the ordinary nine-node Gauss–Lobatto rule on $[0,1]$; it has positive weights and integrates through degree 15. The five measured nodes are the endpoints, $s=1/2$, $n\simeq0.0501210$ and $m=1-n$; the other four interior nodes are the roots of $P$. Normalize the first rough clock to 1, with physical scale $\ell$, and put $T(X)=P(\ell X)/P(\ell)$. The hidden trapezoidal row is at $2/3$ in these normalized coordinates. The normalized mark is $T$ on the roughs.

**Goal at the sixth rough site.** The first five roughs satisfy the preceding packet's fifth-site clock formula, sixth-site quadratic, and single linear fifth-rough gate. We keep those identities *without* the previous packet's measured-row constraint. The old five rows fix the pole $\eta$ and the two cubics giving the degree-six residuals from $A\mathbf c^5-\mathbf c^6/6$ and $A\operatorname{diag}(\mathbf c)\mathbf f$. To add a sixth rough row, its eight available coordinates determine a unique action on the six scalar powers $1,\ldots,c^5$, the hidden vector and the fourth-degree mark. There is only **one** compatibility check: that its automatically determined action on the clock-multiplied mark equals the cubic already fixed by the previous five roughs.

Indeed, before the measured stage, the normalized marked vector differs from $T(\mathbf c)$ only at the origin and hidden coordinate. Multiplying by the clock removes the origin correction. Subtracting the leading-coefficient multiple of the fifth pure-clock residual reduces the one new compatibility check to the scalar function
$$
(X-\eta)\frac{J(XT)(X)}{T(X)},\qquad Jq(X)=\int_0^X q(v)\,dv .
$$
On the old five rough sites $t_1,\dots,t_5$ it already agrees with a cubic $V$ by the earlier rank/deflation argument. A fresh clock must be a zero of
$$
\frac{(X-\eta)J(XT)(X)-T(X)V(X)}
{\prod_{j=1}^5(X-t_j)}.
$$
This quotient is a polynomial of degree at most two. Conversely, at any nonalias real root off the mark zeros and pole, the remaining compatibility holds, and all eight required row targets are achieved. The six distinct rough coordinates give the Vandermonde rank for degree five; the mark separates the origin and the hidden singleton supplies the second exceptional coordinate. The ensuing measured row, with its own zero mark and nonzero quartic value, supplies the third exceptional coordinate. Its nine targets are thus all free of compatibility conditions, and the first nine stages can supply arbitrary future rows of this low-order model.

**Two genuine solutions and independent movement.** A four-variable outward contraction certifies the old five roughs and their exact linear/marked identities for the Lobatto quartic. The remaining quadratic has positive discriminant about 0.85118. Its roots give two separated alternatives for the sixth physical rough clock, $0.733510737598$ and $0.821735311273$. The measured physical diagonal is nonzero in both alternatives. Both concrete prefixes, plus a separate tenth row, are checked on every one of the 85 ordinary rooted-tree weight vectors through size seven. Exactness follows from the row construction: lower products lie in the previous filtered model, the two new primitive residuals have their cubic representations by the proven scalar identity, and the hidden line accounts for the exceptional coordinate.

For nearby scalar polynomials $J_7+aJ_6+bJ_5$, where $J_k$ is monic orthogonal for $X(1-X)$ on $[0,1]$, all seven interior roots continue smoothly, as do the four solved inlet clocks and both simple sixth-site alternatives. The determinant of the map $(a,b)\mapsto(s,n)$ equals
$$
\frac{J_6(s)J_5(n)-J_5(s)J_6(n)}{J_7'(s)J_7'(n)}
$$
at the Lobatto point, and is approximately $-0.07892208$, not zero. The two parameters therefore genuinely move the physical measured nodes independently. Nearby quadratures are guaranteed exact through degree 13; degree 15 is asserted at the Lobatto base only. The single forbidden sixth-site quadratic previously seen at the eight-row representative is not universal.

For a future width-20 construction with six terminal roughs, moving a sixth rough before the measured site leaves room for only two unconstrained compensating roots. One has to make the new sixth rough supply one of the three compensating roots as well; this packet does not impose that condition or claim a late tableau.

Run `python -B ninebuild.py` with python-flint 0.9.0 and the adjacent eight- and seven-row packets. The scalar and tree checks are exact formulas with certified real enclosures, not Lean formalizations.
