# A smaller left-dependent list over local rings

Let $(R,\mathfrak m)$ be local with residue field $k$. Use the common
width $n$ after the tall tests. Put $I_h=(b_h,\ldots,b_{n-1})$,
$I_n=0$ and $\mu_h=\dim_k I_h/\mathfrak m I_h$.
In addition to the tall tests, **$\sum_{h=1}^{n-1}h\mu_h$ forks suffice**.
For each $h$, scan $b_{n-1},\ldots,b_h$ in that order, keeping a term
if it extends the independent set modulo $\mathfrak m I_h$.
For each kept $b_t$ query the raw forks $(t,h,i)$ for $1\le i\le h$.
Equivalently, pay for $(t,h)$ precisely when
$b_t\notin I_{t+1}+\mathfrak m I_h$. The list uses only the left
weights. Including the original width-$m$ tall tests, its size is
$m+\sum_{h=1}^{n-1} h\mu_h$; consistency saves the leaf.

Write $\Delta_{hi}=p_i(h)-q_i(h)$ and let $J$ be the ideal generated
by all $b_t\Delta_{hi}$ with $1\le i\le h\le t<n$.
Repeat the [descending weighted-prefix proof](UNIT-SPINE-READS.md#proof-by-descending-output-index) modulo $\mathfrak m J$.
At $t$ the later weighted-prefix identities cancel every later row.
Tall grade $t$ gives $b_t p_t(t)=c_t q_t(t)$. Each kept fork therefore
gives $b_t\Delta_{hi}=0$ by cancellation of the unit $p_t(t)$.
For each omitted $(t,h)$, in the original ring
$$
                      b_t\in I_{t+1}+\mathfrak m I_h.
$$
Indeed the later kept terms span the later classes. Multiplying by
$\Delta_{hi}$, the first summand vanishes in the quotient by the later
weighted-prefix identities, and the second vanishes since
$I_h\Delta_{hi}\subseteq J$. This supplies every required weighted
column identity. Taking $h=i=t$ gives $b_t=c_t$ by the tall identity
and the unit $q_t(t)$; at $t=0$ the leaf gives this directly.
The same triangular substitution gives the weighted matrix
identities in the quotient, closing induction.

Thus $J=\mathfrak m J$. Since $J$ is finitely generated, Nakayama's
lemma gives $J=0$. The quotient was therefore $R$ itself: both
$b=c$ and the weighted matrix identities hold exactly.

For $R=\mathbb Z/p^a$ each nonzero tail requires only the **last**
index attaining its least $p$-adic valuation. For example, modulo
eight, $b=(2,1,2,4)$ uses levels $1,2,3$ respectively for $h=1,2,3$:
six forks instead of ten. For general modulus take the union of the
prime-power lists.

For $a\ge2$ the equal-width worst case $n+\binom n2$ is sharp even
with the entire left tableau known and adaptive ring-linear queries.
Take $A$ the shift and $b=e_{n-1}$. Perturb each strict entry and
output by $p^{a-1}$ times an independent residue-field variable.
All edge units persist. Products of perturbations vanish, so each
query difference is $p^{a-1}$ times one linear form. Full equality
forces every variable zero by the weighted-prefix criterion. On the identical-input path fewer
queries leave a nonzero solution with identical answers. Requiring
the output perturbations to sum to zero saves exactly one query.

The [exact check](check_local_spine.py) covers all tall-matched
width-three pairs modulo four and samples higher prime powers.
The [Lean replay](../../lean/audit/local-spine/README.md) verifies
sufficiency of the selector. The counts and sharpness are written proofs.
