# No real low-label ERK16 chart has forward invariant rank below two

In the original real, strictly explicit 25-stage, ordinary order-sixteen chart with \(f_8=9\), zero first reverse seed, reverse rank \(\dim L_6=7\) and at most three numerical labels on the nonzero quadratic reverse seed, the maximal clock-invariant part \(V\) of \(F_5\) has rank two. In particular if there is just one quadratic reverse label, this excludes **both** forward ranks zero and one even when the reverse invariant part also has rank one, so the weighted forward cyclic generator need not lie in that reverse invariant part. No zero-weight hypothesis is imposed.

Write \(j=\dim V\), \(k=\dim U\) for the paid reverse invariant part of \(L_4\), and \(C=\operatorname{diag}(\mathbf c)\). The original [reverse cyclic decomposition](../erk16-width25-eighth-nine-rank-seven-low-seeds-cyclic/README.md) gives \(1\le k\le3\). The [forward paid one-drop chain](../erk16-low-seed-silent-axis-saturation/README.md#1-two-actual-one-rank-chains-and-the-weighted-trace) gives \(j\le2\), actual pure ranks \(f_5,f_6,f_7=5,6,7\), and ten independent actual forward invariant and cyclic columns through grade ten.

## 1. Forward rank zero and the weighted invariant branches

If \(j<k\), the actual weighted comparison puts \(\mathbf b\odot F_5\) in the reverse invariant \(U\). Its numerical support is on at most three clocks. Ordinary scalar quadrature through degree fifteen needs at least eight distinct numerical clocks with some individually live site: otherwise the square of their clock hull (degree at most fourteen) would have strictly positive integral and zero quadrature. At every live site at a clock outside \(U\), all \(F_5\) values vanish. These give at least two distinct nonzero clean clocks.

The [actual forward quadratic-defect argument](../erk16-three-label-exact-lobatto-residual/README.md#1-the-forward-quadratic-defect-is-in-the-invariant-part) applies to \(j=0,1\) whenever there are these two clocks; its proof in those ranks uses no hypotheses on the number of reverse seed labels or on whether a weight of a quadratic-defect site vanishes. Therefore the nonzero \(\mathbf q=2A\mathbf c-\mathbf c^{\odot2}\) is in \(V\). This already rules out \(j=0\). At \(j=1<k\), the [rank-one chronological obstruction](../erk16-low-label-forward-one-invariant-tilted-chronology/README.md) applies to the same clean clocks and rules out the branch, without any coordinate-algebra or silent-count assumption. It remains to consider \(j=k=1\).

## 2. In the matched rank-one case the quadratic defect lies in \(V\)

Here \(U\) is the single signed seed line; it and each component on its sole clock sum to zero. The original \(L_4=E_{10}^{\perp}\) is \(U+\mathbf h\mathbb R[Y]_{\le3}\) with \(Y=I-C\). Because the entire clock-marked copy through degree three kills \(E_{10}\), \(\mathbf h\) has ordinary scalar moments zero through degree thirteen. Indeed a monomial of degree at most thirteen is a product of one of degree at most three with one of degree at most ten, and \(C^i\mathbf h\in L_4\) for \(i\le3\). This conclusion uses no assumption about \(L_2\) or where the reverse rank excess first enters.

If \(\mathbf q\notin V\), comparing its third real mark into \(F_5\) shows that \(\mathbf q\in F_2\) itself can be taken as the cyclic generator (its polynomial class in the rank-one forward chart must be constant). Then \(\mathbf q^{\odot2}\in F_4\) and the comparison of one further mark into \(F_5\) give
\[
                       q_i^2=P(c_i)q_i,\qquad\deg P\le2
\]
at every individual coordinate outside the sole numerical support clock \(\xi\) of \(V\). The polynomial is not zero, because the ten independent true cyclic columns force nonzero quadratic-defect values at several clocks other than \(\xi\). The actual reverse weighted degree bound on a member of \(F_2\) puts \(\mathbf b\odot\mathbf q\) in \(U+\mathbb R\mathbf h\): here the polynomial bound is \(2-1-k=0\). Thus that weighted row has ordinary scalar moments zero through thirteen.

Let \(\mathcal B\) consist of \(\xi\) and the numerical clocks outside \(\xi\) at which at least one individually live site has \(q_i=0\). If \(|\mathcal B|\le5\), let \(Z\) be its monic hull. The weighted row applied to \(PZ^2\) is zero because its scalar degree is at most twelve. At every individually live site the two scalar values \(q_iP(c_i)Z(c_i)^2\) and \(P(c_i)^2Z(c_i)^2\) agree: at a label in \(\mathcal B\) the hull vanishes, and at every other live site \(q_i=P(c_i)\). But the quadratic scalar expression has paid degree at most fourteen, so its quadrature equals \(\int_0^1P^2Z^2>0\). This contradiction gives \(|\mathcal B|\ge6\), hence at least two distinct nonzero clean individual clocks outside \(\xi\).

For completeness the clean cubic obstruction is legitimate even if \(V\) is not a coordinate subalgebra here. For any \(\mathbf v\in V\), \(\mathbf q\odot\mathbf v\in F_7\) is supported only at \(\xi\); comparing its degree-at-most-five trace against at least eight other cyclic labels puts it in \(V\). For a nonzero generator \(\mathbf v\) of the line, it follows that \(\mathbf q\) is constant on the support of \(\mathbf v\). Delete its earliest nonzero coordinate and use differences on the remainder of the support with each coefficient chosen to kill \(\mathbf v\). This quotient is causal, is clock homogeneous and homogeneous in the original value of \(\mathbf q\), and retains every individual coordinate off the support. Every head read \(g_i\ne0\) for \(\mathbf q\) therefore has \(g_i=\lambda_i P(c_i)\): apply the actual square identity on that read, using homogeneity, without needing an individual square identity at coordinate \(\xi\). All clean reads kill \(F_7/V\); section corrections are from \(AV\subset F_6\). The genuine pure marks of \(\mathbf q\in F_2\) and the scalar primitives of \(X^sP\) for \(s\le3\) give the [two clean cubic stops](../erk16-low-label-forward-grade3-two-invariant-exclusion/README.md#3-the-first-two-distinct-nonzero-clean-clocks-contradict-4). That contradiction proves \(\mathbf q\in V\).

## 3. The matched rank-one case has two clean clocks even when the weighted head is active

Now \(V=\mathbb R\mathbf q\). Choose a first-line cyclic generator \(\mathbf w\in F_5\) as in the rank-one chronological obstruction. Its weighted row \(\mathbf b\odot\mathbf w\) is in \(U+\mathbb R\mathbf h\). In fact both this weighted row and the third-marked weighted row belong to \(L_4\); their polynomials modulo \(U\) initially have degree at most three. Comparing them shows that the latter polynomial is \(C^3\) times the former since the difference of degree at most six vanishes at at least nine true cyclic clock components modulo \(U\). Thus the former has degree zero, or is zero. So the weighted \(\mathbf w\) moments through degree thirteen vanish.

Use the actual grade-three \(\mathbf u=A\mathbf q=p(C)\mathbf w\bmod V\), with \(p\ne0,\ \deg p\le1\), as in the rank-one obstruction. The facts that the constant quadratic block and its clock \(\xi\) exist, that \(A\mathbf q\notin V\), and that the true square gives \(p(c_i)^2w_i=R(c_i)\) with \(0\ne R,\ \deg R\le4\) at all nonzero individual heads outside this block precede the use of two clean clocks in that proof. For the nonzero-class proof here, an actual nonzero abscissa outside the block follows from \(\mathbf b^{\mathsf T}\mathbf q=0\) and \(\mathbf b^{\mathsf T}\mathbf c=1/2\). If none existed, the latter vector would be a multiple of the former.

Take \(\mathcal B\) to be \(\xi\) and all clocks outside \(\xi\) where \(w_i=0\) at some individually live site. If \(|\mathcal B|\le3\), its hull \(Z\) gives
\[
 \begin{aligned}
 0
 &=\mathbf b^{\mathsf T}
             [\,\mathbf w\odot p(\mathbf c)^{\odot2}
                          \odot R(\mathbf c)\odot Z(\mathbf c)^{\odot2}\,]\\
 &=\mathbf b^{\mathsf T}[\,R(\mathbf c)^{\odot2}\odot Z(\mathbf c)^{\odot2}\,]
   =\int_0^1 R(X)^2Z(X)^2\,dX>0.
 \end{aligned}
\]
The first equality uses the zero weighted \(\mathbf w\)-moments at degree at most \(2+4+6=12\). The second uses hull vanishing on all living nonheads and all clocks \(\xi\); at the other living sites it uses the actual square equality, including any head at the root of \(p\). The third has actual scalar degree at most \(8+6=14\). Thus there are at least three distinct live clean clocks outside \(\xi\), at least two of them nonzero. The rank-one chronological obstruction applies, even for a tilted grade-three line, and completes the proof.

This is a structural obstruction at width 25, not an unconditional improvement to the stage-count bound. Reverse ranks \(k=1,2,3\) are not themselves excluded. Neither is the remaining forward rank two. It is a written result, not a native Lean theorem.
