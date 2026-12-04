# Six genuine order-six seed stages and a complete two-donor obstruction

A seven-stage order-seven endpoint core is not the only way to obtain a measured endpoint. Here six stages attain ordinary order six, and their output is the seventh physical row, pure through tree size seven **but not size eight**. Two distinct real algebraic donor rows can be added while retaining \(\dim F_6=4,\ \dim F_7=6\). Nevertheless, **no placement or choice of two additional unmeasured rows can turn a saturated six-stage core of this kind into seven distinct measured sites in fourteen old rows** under the disjoint Jacobi conditions. The construction and exclusion are separate: the latter does not make the two donors independent or require the same abscissa. This does not exclude other twenty-stage DIRK methods.

## A physical nine-row example

Take the six abscissae \((0,2,3,5,7,8)/8\). Their interpolatory uniform-integral weights are
\[
 (47/630,\ 88/225,\ -8/225,\ 16/45,\ 88/525,\ 7/150).
\]
Let \(N\) be the monic nodal polynomial and set \(z_i=1/[\beta_i N'(c_i)]\). Choose the rational pole
\[
 r\coloneqq \frac{\sum_i\beta_i z_i^2 c_i^3}{\sum_i\beta_i z_i^2 c_i^2}=-5/58.
\]
Prescribe \(h_i\) proportional to \(z_i c_i(c_i-r)\), with \(h_2=c_2^3/6\) (one-based indexing). Set \(y_i=1-c_i\), and \(k_i\) proportional to \(z_i y_i(c_i-1+r)\), with \(k_5=y_5^3/6\). The lower triangular seed solves the forward conditions \(A\mathbf c^{\odot j}=\mathbf c^{\odot(j+1)}/(j+1)+[j=2]\mathbf h\) and the corresponding backwards conditions on \(\mathbf y\), with weighted transpose \(\operatorname{diag}(\boldsymbol\beta)^{-1}A^\top\operatorname{diag}(\boldsymbol\beta)\) and defect \(\mathbf k\), for \(0\le j\le2\). The explicit Vandermonde solves are in the replay. The signed moments and all 37 original ordinary order conditions through six are checked over the rationals. At size seven the method is not exact.

Append the output as row seven, with zero diagonal. To attach the two independent pilots, use \(E_0,E_1,\boldsymbol\beta^\top\) on the old stages and, on polynomials, the divided-difference integral \(H_r(p)=\int_0^1[p(X)-p(r)]/(X-r)\,dX\). There are two roots \(\alpha\) of
\[
 147684009375\alpha^2-15501262399560\alpha-41806678394896=0.
\]
For each one, let \(F(p)=\alpha p(r)-H_r(p)\). The quadratic makes \(F(\mathcal I p)-\sigma F(p)\) a combination of the three old functionals on degrees through four; \(\mathcal I p\) is the primitive from zero, and either of the two kernel basis polynomials \(X(X-1)(2X-1)\), \(X(X-1)(5X^2-5X+1)\) fixes \(\sigma\). Realize the prescribed identity on **all physical inputs** by solving for the new row, whose own diagonal is \(\sigma\). Its physical functional has coefficients \(-\beta_i/(c_i-r)\) on the original six slots, zero on row seven and \(1/v\) on the new slot, where \(1/v=\alpha+\sum_i\beta_i/(c_i-r)\). Give each pilot zero taps on the other. The pole choice kills both \(\sum_i\beta_i h_i/(c_i-r)\) and \(\sum_i\beta_i h_i^2/(c_i-r)\); the first follows from cardinal leading coefficients and the second explains the pole formula. Thus these are true nonlinear low-defect pilots, not two scalar quadrature proxies.

The replay constructs their actual tableaux over \(\mathbb Q(\sqrt{6199})\) and enumerates every original tree through size eight. At prefix lengths \(7,8,9\), the pairs of exact ranks \((\dim F_6,\dim F_7)\) are \((4,5),(4,6),(4,6)\). The nine-row scalar degree-four columns and \(F_6\) are complementary. The seventh row has 48 independently nonzero true eighth-order deviations.

## The first unmeasured row must raise the grade-seven rank

For the general exclusion, assume that the true six-stage order-six seed has a measured zero row, that its nonzero-scale output becomes the seventh row (normalize it to \(1\)), and that on the seven coordinates \(\dim F_6=4,\dim F_7=5\). The three independent rows \(E_0,E_1,\boldsymbol\beta^\top\) annihilate \(F_6\); only \(E_0,E_1\) annihilate \(F_7\) up to their span. The saturated ranks preclude any additional clean-through-seven coordinate in the seed. Assume the intended fourteen-old-block decoder has kernel exactly \(F_6\) and reproduces \(P_9\). Finally, all genuinely measured rows are pure through seven with a one-dimensional common shape on their eighth defects. These are hypotheses on this construction, not ordinary properties of every DIRK tableau.

On the eight coordinates \(F_6\) still has rank four, because it had four on the first seven and the final decoder has rank-four kernel. Suppose \(F_7\) retained rank five. Its annihilator would have a third row \(F\) outside the old span of \(E_0,E_1\), with nonzero eighth coefficient. Then \(FC\) and \(FA\) both annihilate \(F_6\). Subtract \(rF,\sigma F\), respectively, using the actual new clock and diagonal, to obtain combinations of \(E_0,E_1,\boldsymbol\beta^\top\) **on all columns**. This is the clock and extension calculation of the [arbitrary-pilot proof](../dirk14-degree-nine-all-rank-five-pilots-cap/README.md) but with only three, not four, older functionals.

If the coefficient of \(\boldsymbol\beta^\top\) in the clock formula is zero, normalize by anchor rows to obtain \(FC=rF\). Its scalar values are then \(\alpha p(r)\); a zero scalar functional (or a pure anchor evaluation) would annul the full promised old decoder after subtraction of the appropriate anchor. A proper real \(r\) is impossible by the positive Wronskian (4) of that proof. Otherwise scale the coefficient to \(-1\), remove the two anchor contributions as permitted, and on polynomials through degree six use
\[
 F(p)=\alpha p(r)-H_r(p)\quad (r\notin\{0,1\}),\qquad
 F(p)=\mu p'(r)-H_r(p)\quad(r=0,1).
\]
In the second formula an evaluation at the repeated anchor has been subtracted. Only the six-stage seed's quadrature through degree five is needed.

On the three-dimensional space of degree-through-five polynomials killing both endpoints and their uniform integral, \(F(\mathcal I p)=\sigma F(p)\) by the physical \(A\) identity and \(F(F_7)=0\). Its basis is \(Q_0=X(X-1)(2X-1)\), \(Q=X(X-1)(5X^2-5X+1)\), \(Q_1=X(X-1)(14X^3-21X^2+9X-1)\). At a proper \(r\), eliminating \(\alpha\) from the two determinants with shared column \(Q\) gives a nonzero rational multiple of \(r^6(r-1)^6\), independent of all six abscissae. At either anchor the determinant on \(Q,Q_1\) forces \(\mu=1/30\) while the determinant on \(Q,Q_0\) at that value is nonzero. Thus the eighth row necessarily raises \(\dim F_7\) to **six** if it is to belong to the contemplated old decoder.

## Why moving the two spare stages does not fix the chart

Only two of the seven positions after row seven can be unmeasured if seven distinct old sites in total are to be measured. The [generic rank theorem](../dirk14-measured-prefix-defect-rank-transfer/README.md) applies separately at each prospective first measured stage:

* A proper measured row eight would require \(\dim F_{7,7}\le7-3=4\), whereas it is five. So row eight is unmeasured, and raises the rank to six.
* A proper measured row nine would require \(\dim F_{7,8}\le8-3=5\), whereas it is now six. Thus both spare stages are already spent.
* Rows ten and eleven must then both be proper measured stages. The two-site bound requires \(\dim F_{7,9}\le9-4=5\), impossible because prefix restriction cannot lower the earlier rank of six.

This rules out the whole saturated six-stage core within the stated decoder and shape assumptions, not just the coincident eighth/ninth pilots of the example. In particular neither a repeated pilot abscissa nor a continuous rescaling provides an exception. The independent exact-arithmetic replay is not a Lean formalization.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
