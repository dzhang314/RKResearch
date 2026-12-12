# Four already-checked cubic residues: weighted structural norm values

**Source only, unrun.** Work only in the earlier-ghost, first-weighted-fourth
real DIRK14 width-twenty chart of the
[exact structural division](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-structural-division/README.md).
For a role \(i=(r,u;\{a,b\})\), put \(q_i=R_i/B_{\sharp,i}\)
with the same padded coefficient and clock-division
conventions as that packet. For
\[
                g_i \in \{1,r,u,a+b,ab\}
\]
the planned polynomials are
\(S_g=\sum_i g_i\prod_{j\ne i}q_j\). This pilot checks only
**values**, on four already-checked residue parameters;
no formal interpolation or rank check will run.

Use exactly the four pinned old cubic identifiers
\((0,0,2),(0,0,9),(0,0,14),(0,0,17)\), where
\((a_0,b_0,c_0)\) identifies \(T^3+a_0T^2+b_0T+c_0\).
Their relative clock shapes, copied from the
[verified old values](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-preflight/expected-values.txt),
are respectively \((3,4),(7),(1,1,2,3),(1,3,3)\).
Use the same fixed cubic field and checked root embedding;
all proper clocks are distinct and nonzero. The original
unsharpened values and all 420 full cubic pairs at each
of these parameters are pinned. At each re-evaluated
role the raw resultant is checked nonzero and no denominator
is dropped. From the checked old role value \(R_i/B_i\),
divide by the additional unit \(r^2(u-a)(u-b)\)
to obtain the new role value \(q_i\).

* **Grouped evaluation.** Over the pinned field, group by
  endpoint and unordered early triple, with all three
  third-label choices in each group. For an orbit of groups
  under \(19^3\)-power Frobenius, transport the local product
  and the local five sums \(\sum g_i/q_i\) by their **actual
  conjugates** exactly once each. The five labels \(g_i\)
  are fixed by reordering the nondistinguished pair. Summing
  the conjugates of the local sums and multiplying each by
  the full product gives \(S_g\).
* **Direct evaluation.** Inspect all 420 raw roles at that
  same parameter, independently constructing the two
  homogeneous cubics and comparing their normalized
  companion-determinant formula with the original padded
  determinant and its checked scale factors. Compute the
  product excluding index \(i\) by a prefix and suffix
  product, and sum the five weighted products directly.
  In this path the sum computation has **no inversion of
  a role-value \(q_i\)**.

The whole old product, sharpened product, and all five
weighted sums must match between the two methods in the
same splitting field. Restrict them to the fixed cubic
field by the checked basis minor, verify re-embedding,
and cross-check the original product against the old pinned
value. The sharpened product must equal both the evaluation
of the exact input coefficient array
\(\overline{\mathcal N_\sharp}\) and the original product
divided by the exact factor \(C_0^{120}\mathcal D^{20}\)
at the same parameter. A new zero numerator, failed unit,
or mismatching value stops the diagnostic. A zero weighted
sum is a legitimate output and is not assumed away.

There are 116 grouped orbit representatives and 348
explicit grouped role computations. The direct path
checks 1680 explicit roles. Each path represents exactly
1680 indexed roles. The largest already-checked split
field has degree 36 over \(\mathbb F_{19}\).
One proposed run, only when separately authorized, uses
the fixed 25-second arithmetic cap in the launcher and no
retries. No new field degree, parameter orbit, full grid
interpolation, filter, \(K\) computation, CRT or rank
test is implemented here. The
[mathematical follow-up](GLOBAL-PLAN.md) explains an
eventual factor-free global screen, not authorized by
this pilot.

~~~sh
sha256sum -c SHA256SUMS
bash weights.sh
~~~
