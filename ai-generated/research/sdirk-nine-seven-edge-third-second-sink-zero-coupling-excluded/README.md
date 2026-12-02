# A unique second sink match has nonzero transposed cubic coupling

Work on the characteristic-zero strict SDIRK order-nine, width-at-most-thirteen, exact active depth-seven, ordinary rank-two third-singleton chart with $\beta'=0$. Suppose the [unique earlier sink match](../sdirk-nine-seven-edge-third-signed-zero-unique-sink-match/README.md) is one of the two second stages. In
$$
 bG=\alpha d'+\eta N^\mathsf T d',\qquad G=F_3-L_3(h),
$$
the coefficient $\eta$ cannot be zero. No assertion for a fourth or fifth match is needed here; neither the presence of a second match nor an order-nine tableau is established.

Let $I=7q$ be the sink shift, $c=3q$ the singleton shift, $u,v=1\pm\sqrt2$ the first pair, and write the two second shifts as $I,y$. The five old shifts $u,v,I,y,c$ are pairwise distinct by the [signed-zero collision exclusion](../sdirk-nine-seven-edge-third-signed-zero-collided-second-excluded/README.md). The actual signed defect is $d'=(b_s/2)(e_s-e_j)$, $j$ the matching second, $s$ the sink. In particular $G_s=G_j=-L_3(I)$, since $F_{3,j}=0$ by height. At the sink $N^\mathsf Td'=0$ and $b_s\ne0$, so $\alpha=-2L_3(I)\ne0$ in the original $K=\mathbb Q(q,u)$ (for example $L_3(I)=16\bmod233$ at the pinned place).

If $\eta=0$, the true individual $b_jG_j=-\alpha b_s/2$ gives $b_j=-b_s$. Hence $R_{2,j}=-(b_j+b_s)/2=0$ from $d'_j=R_{2,j}-L_2(0)b_j$. At every old $h\ne I$, $bG=0$ and $R_2=L_2(I-h)b$. Since $L_3(u)=-2u/3$ and likewise for $v$, both first $R_2$ readings vanish. At the other second $F_3=0$, and at $c$ the actual $wF_{3,c}=U_c$ with $U_c\ne0$. Thus the two **unconditional product** readings are
$$
 L_3(y)R_{2,y}=0,\qquad [U_c-wL_3(c)]R_{2,c}=0.
$$
These are not divisions by either anchor; both vanishing-anchor alternatives remain in the computation.

Use the [five true individual rows and their scales](../sdirk-nine-seven-edge-third-signed-zero-unique-sink-match/README.md#shared-physical-rows). The input fifth contact $S=DZ^2-YZ+\tau$ has free $\tau$ and $E$ is the actual monic fourth nodal. At each old row the scalar $W(E,\tau)=B(h)A+E(h)d$ is proportional to $E(h)S(h)R_2$. Its dependence is linear in the three coefficients of $E$ and affine in $\tau$. Multiply the five rows by $1,1,1,L_3(y),U_c-wL_3(c)$ respectively. The resulting $5\times3$ matrix $M(\tau)$ kills the true nonzero coefficient vector of $E$. Multiplication by a possibly zero fourth or fifth nodal value does not discard any actual row.

Take the four rows obtained by omitting the other second; repeat by omitting $c$. For each four-row bank, the four three-row minors are polynomials in $\tau$ of degree at most three. Their four coefficient rows annihilate $(1,\tau,\tau^2,\tau^3)$, so the corresponding $4\times4$ determinant vanishes over $K[y]$ at every physical mate. This implication also holds if a whole anchor row or every leading coefficient in $\tau$ vanishes.

The actual determinant degrees are $27,39$. In the original $K[y]$ the exact divisor $(y-c)^9$ occurs in both, and $y=c$ is already physically impossible. The divided polynomials have degrees $18,30$. All original quotient coefficients reduce to the independently reconstructed coefficients at four split places $(p,q,u)=(233,85,86),(1009,277,440),(65537,3669,4081),(786433,744278,156437)$; both leading coefficients are units, and the reduced pair is coprime at each place with complete Bézout witnesses. A hypothetical common root is algebraic over $K$ from the nonzero first quotient and is integral at any extending valuation by its unit leading coefficient. Its reduction would be a common root of the reduced quotients, impossible. In particular a true original point reducing to $c$ could not escape this argument: the divisions took place in characteristic zero before the place was chosen. The resulting $\eta\ne0$ is a chart-specific constraint, not a stage bound.

With python-flint 0.9, `python3 -Bu certify.py` checks the two exact original determinants and all quotient coefficients. `python3 -Bu direct.py` instead calibrates five actual masses via primitive moments, interpolates the four cubic-in-$\tau$ minors from four different fifth parameters, and independently reconstructs the original projection coefficients at two places from forty mate values and one extra point. `python3 -Bu kernel.py` and `python3 -Bu stock.py LEAN EMPTY_DIR` check the finite Bézout arithmetic and separate imports; the physical implication is written.
