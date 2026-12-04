# A physical quintic double-pole tableau and its forced forward space

A ten-node scalar quadrature gives two more scalar parameters than the earlier nine-node formula. We realize a genuinely quintic chart (no cancellation at its pole) on a real, lower-triangular 20-stage tableau with **exact order eleven**, not fourteen. More importantly for the order-fourteen search, the true marked adjoint determines a previously absent forward direction. Its values are explicit in the scalar quadrature alone; the fourteen physical rough abscissae are not needed to calculate the formula.

## Scalar quadrature, stage weights, and an actual tableau

Fix $s=3/4,m=1/20,n=49/100$. The five directly measured scalar nodes are $0,s,m,n,1$, with monic hull $M$. The three nonzero marks of the scaled Lobatto inlet occur at $(1-u)s,us,s$ where $u=(5-\sqrt5)/10$; their values are $s^4(1+\sqrt5)/1800,s^4(1-\sqrt5)/1800,-s^4/180$. Find a quintic $P$ (all six coefficients are unknown) and a real number $\tau$ by the seven **linear** equations
$$
 MP\perp\mathcal P_3[0,1],\qquad P(c_i)=(c_i-\tau)f_i\quad(i=1,2,3\text{ among the rough sites}).
$$
Here orthogonality is for the ordinary integral and $\mathcal P_j$ denotes polynomials of degree at most $j$. The system is nonsingular. The five virtual roots of $P$ are real and simple, and $\tau\simeq0.78772533812523$ is not one of them. Interpolatory quadrature on the ten roots of $MP$ is exact through degree thirteen by polynomial division. More generally the degree-eight internal hull, after removing the endpoint factors, is a monic Jacobi polynomial of type $(1,1)$ of degree eight plus a combination of those of degrees four through seven. Thus the unconstrained scalar family has four parameters; the ordinary inlet here subsequently constrains them.

Put $Q=(X-\tau)^2$. If $G$ is the monic hull of fourteen distinct rough abscissae, use
$$
 g_i=P(c_i)/Q(c_i),\qquad f_i=(c_i-\tau)g_i,\qquad
 b_i=\frac{\kappa Q(c_i)^2}{P(c_i)G'(c_i)}
$$
on the roughs. The measured marks are zero and their weights are their original quadrature weights. There is also one hidden zero-weight row. First prescribe ten rough abscissae with hull $B$, including the three physical inlet roughs. At the five virtual nodes interpolate a quartic to $-Q(t)^2/(\omega_t P'(t)B(t))$ where $\omega_t$ is the virtual scalar weight. Its four simple real roots are the compensating rough abscissae; its inverse leading coefficient is $\kappa$. The residues of $\kappa Q^2/(PG)$ at the virtuals are exactly $-\omega_t$. Its decay of order fifteen at infinity proves scalar exactness through degree thirteen on the new physical weights. On rough sites the cardinal numerators of $bg,bg^2,bf^3$ are, respectively, $\kappa Q,\kappa P,\kappa P^2(X-\tau)$. These give zero clock moments through degrees ten, seven and one. However,
$$
 \sum b_i g_i^2 f_i=-\kappa P(\tau)^2/G(\tau)\ne0;
$$
the polynomial part of $P^2/(X-\tau)$ has degree nine, and its part with a pole gives this exact residue.

For the full tableau retain the standard six-row Lobatto inlet (including an unmarked measured row at $s$ and a distinct physical rough row with the same clock). The seven low forward inputs are $1,c,c^{\odot2},c^{\odot3},c^{\odot4},h,f$, where $h=A c^{\odot2}-c^{\odot3}/3$ is supported on the hidden stage and $f=Ah$. Their seven targets are given in **certificate.py**. On weighted sites the scalar integration defects at costs four and five have the forms $f$ times a constant and $f$ times an affine polynomial. At the seventh physical row solve the low square system; fit a cubic multiplying $g$ on the first four roughs for the next input $c^{\odot5}$. Next use the eighth physical row and fit a quartic multiplying $g$ on the first five roughs for the input $cf$. One hidden-component adjustment is made for each target. Nine independent input columns then realize all later targets with no upper-triangular entries.

Write $y=1-c$. Impose seven physical adjoints with input rows $b,by,by^2,by^3,bg,by^4,bgy$ (row products are entrywise). Starting at the measured endpoint, interpolate their mark corrections progressively on the reverse rough sites. In order these are $0,0,\gamma g,g\mathcal P_1,g\mathcal P_2,g\mathcal P_3,g\mathcal P_4$; pure scalar output terms are $b\,y^{j+1}/(j+1)$ for a pure input of degree $j$. The last seven physical rows supply an invertible correction matrix. Polynomial integration and the just-established marked moments show that its discrepancy kills all nine forward inputs, so the correction preserves them. For example the highest possible marked product against the input $cf$ is $bg^2$ times a polynomial of degree six. Values already fitted on the first six reversed rows enforce exactly the required upper-entry zeros. The code checks both complete systems again on the corrected physical $A$.

Here is why the ordinary equations follow through order eleven, independently of the interval residual checks. Repeatedly follow the unique child of size greater than six, so long as one exists. For a tree through size eleven there cannot be two such children. The left row initially is $b^\top$; the size budget for the context outside a child of size at least seven is at most four. Just before extending that child, at most three vertices have been spent. At costs zero, one and two only scalar rows $b\mathcal P_j$ occur. At cost three they lie in $b\mathcal P_3+\mathbb R\,bg$, and at cost four they lie in $b\mathcal P_4+bg\mathcal P_2$ by the displayed physical adjoints. Entrywise multiplication by small sibling factors has the same bounds because the first forward mark costs four, and the hidden coordinate has zero weight. When the remaining children all have size at most six, their extensions have exactly the forward forms above: scalar through cost three apart from the hidden term, $f\mathcal P_0$ at cost four, $f\mathcal P_1$ at cost five, and $g\mathcal P_4$ at cost six. For a scalar left row, at most two factors can be marked; their moments are killed by $bg\mathcal P_{10}$ or $bg^2\mathcal P_7$ using the cost budget ten and $f=(c-\tau)g$. For a marked row of cost three or four at most one further marked factor fits. At cost four the largest resulting second-mark polynomial degree is $2+4=6$; at cost three it is at most five. Thus every non-scalar term vanishes, and continuous scalar integration gives the elementary weight. All 3,047 original trees through eleven pass a separate direct replay. A size-twelve weight is separated from its target, so the method has exactly order eleven.

## Order fourteen would force a specific fourth forward direction

Assume this cardinal geometry, a zero first row, the preceding genuine degree-three marked-output identity $by^2A=by^3/3+\gamma bg$ with $\gamma\ne0$, and that $f$ is a genuine zero-model vector of grade four (tree size five). These are earned for the actual example. The following implication does not assume the exact order-eleven tableau gives an order-fourteen witness. Suppose a tableau with these hypotheses has order fourteen. Every zero-model combination $v$ of weight vectors of tree size at most seven then vanishes against
$$
 b\mathcal P_7,\qquad bg\mathcal P_4,\qquad bgf .
$$
Indeed the contexts add at most seven vertices: the marked row costs three, the actual forward factor $f$ costs four, and their product costs seven. Zero-model means that replacing $A$ by integration from $0$ to the argument and entrywise multiplication by ordinary multiplication gives the zero polynomial. The origin is zero in each such vector; the hidden entry is invisible here.

The common kernel is explicit. Orthogonality to $bg\mathcal P_4$ implies $Q(c_i)v_i=H(c_i)$ on the fourteen roughs for some polynomial $H$ of degree at most eight, by Vandermonde interpolation. Pairing with $bgf$ reduces to the sum of $P(c)H(c)/[(c-\tau)G'(c)]$. Its polynomial part has degree at most twelve, so $P(\tau)H(\tau)=0$. Consequently $H=(X-\tau)h$ with $\deg h\le7$, and $v_i=h(c_i)/(c_i-\tau)$ on roughs.

Let $D$ be the monic hull of the **nine** nonorigin scalar quadrature nodes: four measured sites and the five virtual roots. Substitution of those rough entries into the eight scalar equations transfers their sum to the virtual nodes by the same residue identity (the numerator degree is at most seventeen, versus denominator degree nineteen). Each measured mass $b_i v_i$ and virtual mass $\omega_t h(t)/(t-\tau)$ must therefore be $\lambda/D'(t)$ at its node, by the one-dimensional Vandermonde kernel. Interpolate the unique quartic
$$
 L(t)=\frac{t-\tau}{\omega_t D'(t)}\qquad(P(t)=0).
$$
A basis on the eighteen weighted nonorigin coordinates is **exactly**
$$
 f,\quad cf,\quad c^2f,\quad v_*,
 \qquad (v_*)_i=
 \begin{cases}
 L(c_i)/(c_i-\tau)&\text{on a rough site},\\[2pt]
 1/(b_iD'(c_i))&\text{on a nonorigin measured site}.
 \end{cases}
$$
Indeed $h=\lambda L+Pp$ with $\deg p\le2$. Conversely these four columns satisfy all fourteen moments. In particular $v_*$ is nonzero at every nonorigin measured stage. The mixed nonzero residue also shows that $g$ itself cannot be a genuine zero-model forward vector through size seven in an order-fourteen realization on this chart.

For the displayed physical tableau the $14\times14$ restriction and a four-column basis minor are both checked nonzero and all 56 pairings are checked. The rank implication does not treat an arbitrary width-20 geometry: it uses the stated rational curve, pole, fourteen distinct rough sites, measured and virtual supports, nonzero weights and genuine forward and reversed identities. See **certificate.py**, **expected.txt** and **tableau.tsv**; run **python -B certificate.py** and **python -B export.py** with python-flint 0.9.0. No Lean-native order claim is made.
