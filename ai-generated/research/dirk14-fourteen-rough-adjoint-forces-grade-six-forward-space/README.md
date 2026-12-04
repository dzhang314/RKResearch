# A complete grade-six restriction forced by the actual adjoints

The two [paid seventh-site tableaux](../dirk14-twenty-paid-seventh-size-seven-defect-real-order-thirteen/README.md) do not just have an accidental bad fifth-stage coefficient. On their scalar, marked and adjoint geometry, order fourteen forces **every** zero-model combination of Butcher weight vectors through size seven to be $g$ times a cubic on the weighted stages. This remains true when the forward determinant used in the preceding argument vanishes. It is a structural obstruction on this geometry, not a twenty-stage impossibility result.

## Hypotheses

There are twenty physical coordinates: one hidden coordinate with $b_i=0$, five distinct measured coordinates including an origin with zero first row of $A$, and fourteen distinct rough coordinates. The other nineteen individual weights are nonzero. The mark $g$ is zero on the measured sites and $g_i=P(c_i)/Q(c_i)$ on the rough sites, with coprime polynomials $P,Q$ of degrees four and one. The five measured abscissae are disjoint from the four simple virtual roots of $P$, and all physical abscissae used below are distinct. There is a genuine affine factor $c-\zeta$, with $\zeta$ not a physical abscissa, $P(\zeta)\ne0$. On the roughs,
$$
 b_i=\frac{\kappa Q(c_i)^2(c_i-\zeta)}{P(c_i)G'(c_i)}
$$
where $G$ is their monic hull and $\kappa\ne0$. Assume the following two *actual* adjoint identities for $y=(1-c)/d$, with $d\ne0$, and a cubic $k$:
$$
 (\mathbf b\odot\mathbf y^{\odot2})^\top A
 =\tfrac d3(\mathbf b\odot\mathbf y^{\odot3})^\top+
 u(\mathbf b\odot\mathbf g)^\top,\qquad u\ne0,
$$
$$
 (\mathbf b\odot\mathbf y^{\odot5})^\top A
 =\tfrac d6(\mathbf b\odot\mathbf y^{\odot6})^\top+
 [\mathbf b\odot\mathbf g\odot(k(\mathbf c)+v/(\mathbf c-\zeta))]^\top,\qquad v\ne0.
$$
These are consequences of the nine complete adjoint equations, with the displayed nonvanishings separately checked, for both named geometries. In particular no forward rank condition, no hypothesized annihilation of a special vector by the inverse-pole row, and no choice of a fifth rough clock is needed in this theorem.

## The order-fourteen argument

By a *zero-model combination* we mean a formal linear combination of weight vectors for which the continuous-stage polynomial is identically zero. The polynomial evaluation of a tree vector is given by replacing multiplication by $A$ by integration from $0$ to the argument, entrywise products by ordinary products, and the constant vector by $1$. If the tableau has order fourteen, pairing any such zero-model combination of size at most seven with an output tree context that adds at most seven vertices gives zero by the ordinary order conditions. The same applies to linear combinations of such contexts, including polynomials in the clock. For $v$ below, zeroth-order constants cancel, so the zero first row guarantees $v_0=0$.

The scalar rows $\mathbf b^\top C^j$ through $j=7$ are elementary examples of these contexts. By the cost-three identity above, $\mathbf b^\top\operatorname{diag}(g)$ is a linear combination of contexts adding at most three vertices. All its clock multiples through degree four consequently act on $\mathbf v$ as zero. The cost-six identity gives the inverse-pole row $\mathbf b^\top\operatorname{diag}(g/(c-\zeta))$ at cost six, after subtracting the scalar part and the cubic marked part. Thus the fourteen rows in these three groups all annihilate $\mathbf v$.

On the eighteen weighted, nonorigin coordinates those rows have rank fourteen. Indeed choose the four remaining measured sites and any ten rough sites. A dependence on these columns has the form
$$
 p(c)+g\left(k_1(c)+z/(c-\zeta)\right)=0,\qquad
 \deg p\le7,\quad \deg k_1\le4 .
$$
After clearing $Q(c)(c-\zeta)$ on the ten rough sites the numerator has degree at most nine and is identically zero. Evaluation at $\zeta$ gives $z=0$. Coprimality gives $P\mid p$. The four measured sites are four further roots of $p$, so $p=0$ and $k_1=0$.

It remains to identify the four-dimensional nullspace. Each of $g,cg,c^2g,c^3g$ belongs to it: after putting the moment over $G'(c_i)$ the numerators are scalar multiples of $Q(c_i)(c_i-\zeta)c_i^j$ through $j=10$, $P(c_i)(c_i-\zeta)c_i^j$ through $j=7$, and $P(c_i)c_i^j$ through $j=3$ in the three groups. Their degrees are at most twelve; the cardinal identity on fourteen roots kills them. The four columns are independent by the ordinary Vandermonde formula on rough sites. They therefore give the full nullspace. Returning the hidden coordinate adds only its coordinate line, and the origin of a zero-model vector is zero. In particular, moving the forward pole to make a particular span determinant vanish cannot create an additional independent size-seven stage vector while the stated true adjoints remain.

## Exact representative checks

**replay.py** reconstructs both actual lower-triangular tableaux from the pinned predecessor. It recovers $u$ from the physical degree-two adjoint; fits the cubic and pole residue of the physical degree-five adjoint at five rough sites; rechecks every coordinate; verifies the weighted fourteen-column minor, four independent cubic columns and all 56 of their pairings. At the two examples the physical $u$ is approximately 0.0265655 and 0.0313912, while the inverse-pole residue $v$ is approximately -0.00265261 and +0.00242618. Both geometric components of the theorem are therefore earned in the actual methods: only the order-fourteen supposition is false. Run **python -B replay.py** with python-flint 0.9.0. This is an exact mathematical/arithmetic argument, not a Lean-native theorem.
