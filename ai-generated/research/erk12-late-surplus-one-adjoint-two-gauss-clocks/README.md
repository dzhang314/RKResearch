# Two minimal interior donors force the entire physical clock set

**Theorem.** In the [neutral, one-head, single-clock-second-adjoint case](../erk12-late-surplus-one-adjoint-neutral-order-six-prefix/README.md), suppose two different interior fixed donor clocks each have exactly three recipient clocks with nonzero pooled transfer. There are then exactly **fourteen** distinct numerical clocks, not fifteen. In physical reflected coordinates they are the seven Lobatto nodes, the half \(u/2\) of the first compensated interior node \(u\), and the two Gauss triples belonging to the two minimal donors. Moreover
\[
                      c_2=1-u/2.                                  \tag{1}
\]
The original quadratic stage defect is a constant, nonzero multiple of the indicator of precisely this half-clock fibre. The multiset of all nineteen physical stage clocks has at most one free choice of an exceptional label once the support of the second adjoint is specified. This is a finite description of the numerical **abscissae**, not of all tableau coefficients or of the one-head case.

Here is the obstruction. The actual cubic defect space \(F_3\) has dimension two but **cannot** be invariant under the clock matrix \(C=\operatorname{diag}(\mathbf c)\). The [late-surplus forward ranks](../erk12-nineteen-late-surplus-forward-heads/README.md#1-the-actual-spaces-needed-for-the-transfer) give \(\dim F_3=2,\dim F_4=3\). The [outgoing invariant-space inequality](../../lower-bounds/paid-beta/01-PAID-GRADE-FIVE-SURPLUS.md#why-a-separated-explicit-stage-algebra-has-dim-f_5ge5) rules out \(CF_3\subset F_3\): clock invariance at grade three forces a gain of at least two at grade four. This local implication uses just the separation through that grade, which is available here. We will use it twice.

## Rule out fifteen clocks

By the two-donor hypothesis and the preceding prefix theorem, the fourteen named values are already distinct, and at most fifteen labels are possible. For a minimal donor \(v\), let \(\boldsymbol\ell=\widehat{\mathbf b}^{\,v}\) be its compensated ordinary vector and \(\mathbf t^{\,v\top}=\boldsymbol\ell^\top\!A\) its genuine extracted output row before the nonzero scalar normalization. For a target label \(\mu\) denote its action on the whole physical fibre by
\[
 T_\mu^v(\mathbf f)\coloneqq
         \sum_{i:\,1-c_i=\mu}t_i^v f_i .                          \tag{2}
\]
Thus \(T_\mu^v(\mathbf1)\) is nonzero precisely at the three distinct roots of \(G_v\). For every \(\mathbf f\in F_j\), the true order-six output satisfies
\[
 \sum_\mu \mu^k T_\mu^v(\mathbf f)=0,\qquad 0\le k\le5-j.          \tag{3}
\]
Indeed marking by the affine clock \(1-c\) raises grade by at most one; every resulting scalar-model-zero input through grade five is annihilated by the extracted ordinary order-six method. The uniform rescaling of \(A\) does not change this zero assertion on a homogeneous defect, and linearity covers the filtered span.

With fifteen labels all \(E_6\) vectors are constant on every fibre. For \(\mathbf f\in F_3\) the summands of (3) are supported on the three Gauss nodes; the three Vandermonde moments force each to vanish. Thus \(\mathbf f\) is zero on all six Gauss labels. It is also zero on all seven fixed nodes, since the nonzero local compensated weights evaluate the scalar model there. Only two other numerical labels remain, each with constant values. The two-dimensional \(F_3\) must be the full space of functions supported on those two labels and therefore is clock-invariant, a contradiction.

## At fourteen clocks, the quadratic defect is even constant on the exceptional fibre

The row subspace of fibrewise zero sums has dimension \(19-14=5\). Its invariant subspace \(K\) has dimension four, so it misses just one dimension on a single label \(\eta\). On all other labels \(E_6\) consists of constant functions; on \(\eta\) its local dimension is at most two. This follows by annihilating \(K^\eta\): if there are \(m\) stages at \(\eta\), \(K^\eta\) contains an \((m-2)\)-dimensional subspace of coordinate rows.

Consider the actual forward defect
\[
          \boldsymbol\delta\coloneqq A\mathbf c-\tfrac12\mathbf c^{\odot2}
                  \ \in F_2 .                                     \tag{4}
\]
Suppose \(\boldsymbol\delta\) is nonconstant on \(\eta\); it and \(\mathbf1\) then span the full through-six local feature space there. For each of the two minimal donors, \(T_\mu^v(\boldsymbol\delta)\) can be nonzero only on its three Gauss targets or on \(\eta\). The four available moments in (3) with \(j=2\) force each term to vanish, whether or not \(\eta\) belongs to the triple. At an off-triple \(\eta\), this functional now kills both local basis vectors, \(\mathbf1\) and \(\boldsymbol\delta\). Thus for **any** \(\mathbf f\in F_3\) its possibly nonzero contributions are confined to the three target labels. Applying (3) again, this time with \(j=3\), gives \(T_\mu^v(\mathbf f)=0\) on each target.

Every nonexceptional Gauss label is therefore zero for \(\mathbf f\), as are the nonexceptional fixed labels. If \(\eta\) is a Gauss target, its two-dimensional local feature space is cut by the nonzero functional \(T_\eta^v\) of that triple; if \(\eta\) is fixed it is cut instead by the local compensated ordinary weight. Its allowable \(F_3\)-values consequently span at most one dimension on such a fibre. Only the half-clock fibre could still supply another dimension, and it has constant profiles if distinct from \(\eta\). Therefore \(F_3\) either lives on the half-clock fibre alone, or is the full direct sum of two single-clock lines. Both possibilities make \(F_3\) clock-invariant, again a contradiction.

The defect (4) is thus constant on every fibre. It vanishes on each fixed label by its nonzero local compensated weight. For each minimal donor, all its contributions in (3) now vanish off the triple, even on \(\eta\). The three Gauss values vanish by ordinary three-point interpolation. Only the half clock remains. At physical stage two, \(c_2=a_{21}\ne0\) by the [original rank ledger](../erk12-nineteen-late-surplus-forward-heads/README.md#1-the-actual-spaces-needed-for-the-transfer). Strictness gives \(\delta_2=-c_2^2/2\ne0\); hence (1) follows and this same value occurs throughout the half-clock fibre.

Finally the four independent generating rows of \(K\) are the [original localized rows](../erk12-nineteen-aligned-resonant-adjoint-support/README.md) at the second-adjoint clock \(\alpha\) and the three clocks \(u/2,u,v_2\) of its first advance, where \(v_2\) is the second compensated interior. This remains a list of four independent rows when physical clocks coincide. Consequently the multiplicity of any of the fourteen clock values \(\lambda\) is exactly
\[
 1+\mathbf1_{\lambda=\alpha}+\mathbf1_{\lambda=u/2}
     +\mathbf1_{\lambda=u}+\mathbf1_{\lambda=v_2}+\mathbf1_{\lambda=\eta}. \tag{5}
\]
Indeed the full space of zero sums on a fibre of multiplicity \(m\) has dimension \(m-1\), and exactly one dimension on \(\eta\) is outside \(K\). In particular there are at most \(5\binom52=50\) choices of the base clock set with \(u\) marked, before considering (5), chronology and the original equations. No candidate is asserted to realize a tableau.

Run `python3 check.py` for the determinant and counting steps. The stage algebra and equality argument are written proofs, not a new native Lean certificate or an unrestricted stage-bound change.
