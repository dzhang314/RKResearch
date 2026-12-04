# At order fourteen the fourth quintic forward direction is impossible

For the fourteen-rough double-pole geometry, every zero-model linear combination of tree weight vectors through size seven must equal $f$ times a polynomial of degree at most two on the weighted rows. Only the hidden, zero-weight entry is unrestricted. The [previously exhibited fourth direction](../dirk14-quintic-double-pole-zero-model-basis/README.md) survives all the linear tests, and can even have zero signed square, but it cannot satisfy the *two* square identities of order fourteen. This is a structural restriction on the indicated class of tableaux, not an exclusion of every twenty-stage DIRK method.

## Hypotheses

Work over the reals. The original scalar quadrature on ten distinct real nodes (origin, four nonorigin measured, five virtual) has degree at least thirteen; all nine nonorigin weights $\omega_z$ are nonzero. Physical measured rows retain those weights. Fourteen distinct rough abscissae $c_i$ have monic hull $G$; no rough abscissa is virtual or the pole $\tau$. Rough abscissae **may** coincide with measured abscissae. The quintic $P$ has the five simple virtual roots, none equal to $\tau$. Assume a nonzero real scale $\kappa$, rough data
$$
 b_i=\frac{\kappa(c_i-\tau)^4}{P(c_i)G'(c_i)},\qquad
 g_i=\frac{P(c_i)}{(c_i-\tau)^2},\qquad
 f_i=(c_i-\tau)g_i ,
$$
and virtual residue matching $\kappa(z-\tau)^4/(P'(z)G(z))=-\omega_z$. The measured marks are zero and a hidden row has zero weight. The origin is a zero first row. As in the preceding kernel theorem, $bg$ is earned as a zero-model row of cost three and $f$ is a genuine zero-model combination of grade at most four. These are specific hypotheses about the physical tableau, not conditions implied by the number of stages alone. Grade means tree size minus one; entrywise multiplication of stage weights is realized by the rooted sum and adds grades. A zero-model combination has zero polynomial under scalar integration from zero.

The kernel theorem applied under order fourteen gives $v=\lambda v_*+fp_2$ on every weighted nonorigin row, for any zero-model combination $v$ through grade six, with $\deg p_2\le2$. The origin value of $v$ is zero. Write $D$ for the monic hull of the nine nonorigin scalar nodes and let $L$ be the quartic interpolating $L(z)=(z-\tau)/(\omega_zD'(z))$ at the five virtuals. The canonical $v_*$ is $L(c)/(c-\tau)$ on rough rows, $1/(\omega_cD'(c))$ on each nonorigin measured row, and zero on the origin. This decomposition comes from genuine tree contexts $b\mathcal P_7,bg\mathcal P_4,bgf$; the fourth basis column need not itself be realized by a tableau.

## The two physical squares transfer even when physical abscissae overlap

Assume that $v$ is genuine. For $k=0,1$ its componentwise square times the $k$-th clock power is a zero-model combination of grade at most $12+k$. Its elementary weight therefore vanishes at order fourteen:
$$
 \sum_i b_i c_i^k v_i^2=0 .
$$
The cross term and the square involving $fp_2$ both vanish separately. For the former, use $f=(c-\tau)g$ and $bgv_*\mathcal P_4=0$: the multiplier $(c-\tau)c^kp_2(c)$ has degree at most four. For the latter, $bg^2\mathcal P_7=0$ by the fourteen-site cardinal identity, and $(c-\tau)^2c^k p_2(c)^2$ has degree at most seven. Thus
$$
 \sum_i b_i c_i^k v_i^2=\lambda^2 \sum_i b_i c_i^k(v_*)_i^2 .
$$

At the rough sites the canonical summands are exactly the residues of
$$
 \frac{\kappa (X-\tau)^2 X^k L(X)^2}{P(X)G(X)} .
$$
At a virtual site $z$ the residue is $-\omega_z z^k[L(z)/(z-\tau)]^2=-z^k/(\omega_z D'(z)^2)$. There is no residue at infinity: the numerator has degree at most eleven and the denominator degree nineteen. Therefore the rough sum equals the sum of the five virtual contributions with positive sign in this formula. The four nonorigin measured contributions are added **as separate physical rows**, already with the same expression. A measured node at a rough abscissa creates no second pole: the partial-fraction denominator contains only virtual and rough factors, and the measured summand is added afterward, even when the coordinates coincide. The origin adds zero and the hidden weight is zero. Consequently
$$
 \sum_i b_i c_i^k(v_*)_i^2=\sum_{D(z)=0}\omega_z z^k d_z^2,
 \qquad d_z=\frac{1}{\omega_z D'(z)} .
$$

## Why both nine-node sums cannot vanish

Let $V$ be the eight-dimensional space of degree-at-most-seven polynomial evaluations on these nine distinct nodes. In the weighted bilinear pairing $\langle u,v\rangle=\sum\omega_z u_z v_z$, we have $V=d^\perp$: cardinal interpolation gives $\sum p(z)/D'(z)=0$ for $\deg p\le7$, and the pairing is nondegenerate even if some weights are negative. If both transferred sums were zero, $d$ and $z d$ would belong to $V$. Interpolate $d_z=p(z)$ and $z d_z=q(z)$ by degree-at-most-seven polynomials. Then $Xp-q$ has nine roots and degree at most eight, hence vanishes identically. In particular $\deg p\le6$. This polynomial is nonzero, since every $d_z$ is nonzero.

Now $Xp^2$ has degree at most thirteen and vanishes at the origin. Exactness of the original scalar quadrature gives
$$
 0=\sum_{D(z)=0}\omega_z\,z\,d_z^2=\int_0^1 x p(x)^2\,dx>0 .
$$
The strict inequality uses the real integral of a nonzero polynomial square; it does not require positive physical or scalar quadrature weights, nor that all quadrature abscissae lie in $[0,1]$. Therefore at least one of the two square moments is nonzero. The two genuine order-fourteen conditions force $\lambda=0$.

The [order-thirteen example](../dirk14-isotropic-delayed-quintic-real-order-thirteen/README.md) is sharp for this obstruction: its actual fourth direction has zero signed square, whereas its clocked square is approximately $4,571,865.75$, strictly nonzero. **replay.py** checks both transfers on this exact interval-certified example, both signed cross terms, and an independent all-rational residue test with two explicit rough/measured collisions (the latter tests the mass transfer only; no order is claimed). It also verifies the positive rational elimination pivots of the Gram matrix for $\int_0^1 x p(x)^2\,dx$ on $\mathcal P_6$. Run **python -B replay.py** using Python 3 and python-flint 0.9.0; see [expected output](expected.txt). This is a mathematical proof and independent arithmetic replay, not a Lean-native order theorem. The case in which all genuine grade-six directions lie in $f\mathcal P_2$ plus the hidden entry, and geometries that do not meet the hypotheses, remain open.
