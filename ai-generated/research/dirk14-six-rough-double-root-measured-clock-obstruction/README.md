# Exactly six terminal rough stages force a repeated root

This strengthens the fixed-$n$ six-site obstruction: for fixed terminal moments and fixed measured clock $v$, one cubic, independent of the *other* measured clock and both measured amplitudes, can exclude every placement. In four certified real geometries that cubic is squarefree. This makes no unrestricted stage-count assertion.

**From the causal equation to a scalar polynomial.** Let $M$ be the sixth-site moment functional in the [six-site construction](../dirk14-six-consecutive-rough-independent-pole-order-thirteen/README.md) and $r$ its reverse pole. Write $\Lambda(p)=M((X-r)p)$. Let $v$ and $N$ be the two distinct nonzero measured reverse coordinates. The original six-site test for the earlier measured input requires constants $A,B,D$ with
$$
 A q(N)+B q(v)=D\,\Lambda(q') \tag{1}
$$
on the four-dimensional space of polynomials $q$ of degree at most seven satisfying $q(0)=q'(0)=q'(v)=q'(N)=0$. Indeed its basis consists of the four primitives of $X^{j+1}(X-v)(X-N)$ for $0\le j\le3$. The two measured coefficients in (1) are fixed by the scalar quadrature; here they need not be known. The conclusion below assumes $(A,B)\ne(0,0)$, as holds for two individually nonzero measured weights at nonvirtual clocks distinct from the input's excluded nodes. The pair of evaluations is onto by ordinary Hermite interpolation of degree at most five at $0,v,N$. Thus $D\ne0$ is necessary.

Put $h(X)=X^2(X-v)^2$. A polynomial from this test space has zero value at both $v$ and $N$ precisely when it belongs to $h(X)(X-N)^2\mathcal P_1$. It follows that (1) forces
$$
 W(N)=W'(N)=0,\qquad W(Z)\coloneqq\Lambda\!\left(\frac{d}{dX}[h(X)(Z-X)^3]\right).
 \tag{2}
$$
In fact the value and the $Z$-derivative of the polynomial in brackets at $Z=N$ give a basis of that kernel. This is equivalent to the assertion that $q\mapsto\Lambda(q')$ is a linear combination of the two measured evaluations. It is **not** by itself equivalent to (1) with the prescribed amplitudes: the resulting pair must be nonzero and proportional to the actual pair $(A,B)$. That is one remaining weight-ratio test.

Writing $F_j=\Lambda((X^j h)')$, one has $W(Z)=F_0Z^3-3F_1Z^2+3F_2Z-F_3$. A squarefree cubic rules out **every** possible distinct measured clock $N$ for these terminal data, over the complexes as well as over the reals. If $F_0F_2\ne F_1^2$, the only possible repeated root is $(F_0F_3-F_1F_2)/(2(F_0F_2-F_1^2))$. Over the reals one can often stop still earlier: if $F_1^2-F_0F_2<0$, $W'$ has no real zero. The multiple-root formulation applies without division even in degenerate cases (a zero polynomial gives no obstruction).

**Computed consequences.** The real fixed-scalar, moving-scalar, matched-compensator and [seventh-contact](../dirk14-seventh-rough-pearson-reduction-and-real-contact/README.md) examples have respective cubic discriminants about $-0.01224794$, $-0.13496697$, $-0.00461803$ and $-0.00459157$. In each case the stricter real sign $F_1^2-F_0F_2<0$ also holds. Thus even moving the second measured abscissa arbitrarily or changing its nonzero scalar mass cannot repair the six-site test while the corresponding terminal-moment data and $v$ are kept. In particular the last example genuinely separates the two mechanisms: seven terminal sites pass the projected compatibility, whereas six cannot for any choice of the second measured clock. This is not a statement about varying both terminal data and abscissae together.

**General form.** If a linear functional $q\mapsto\Lambda(q')$ must be supported on the values at a collection of measured clocks, and the test polynomials already have derivative zero there, hold the previously chosen clocks fixed. Let $h$ include the squares at those clocks and all other required fixed zeros. Whenever the degree budget admits $h(X)(Z-X)^m$ with $m\ge2$, a new distinct measured clock $N$ forces $Z\mapsto\Lambda((h(X)(Z-X)^m)')$ to vanish at $N$ to multiplicity at least $m-1$. For each of its first $m-1$ derivatives (starting with derivative zero), the specialized test has a double zero at $N$ and the required fixed zeros. This is an operator identity, not an assertion that the requisite support hypothesis is automatically earned for other Runge–Kutta classes or orders.

Run `python -B replay.py` with Python 3 and python-flint 0.9.0. It starts each pinned antecedent in a separate interpreter and checks the cubic, the two kernel identities, and the nonzero discriminants with outward arithmetic. This is a mathematical proof and arithmetic replay, not Lean-native.
