# An earlier forward cut strengthens the DIRK stage bound

**Independently audited written proof. The combined bound is not yet formalized in Lean.**
The predecessor results are pinned at [ede33561](https://github.com/dzhang314/RKResearch/tree/ede33561555f287f2aca6366cd0ebe6ccf785790). Let a lower triangular Runge–Kutta tableau
have ordinary denominator-cleared rooted order \(p\) over a nonzero
commutative unital ring. Write
\[
 W(p)\coloneqq\sum_{\substack{k\ge1\\8k^2-1\le p}}(p+3-8k^2).
 \tag{1}
\]
Then for \(p\ge5\),
\[
 s\ge W(p)+\min\left(15,\left\lfloor\frac{p+1}{2}\right\rfloor\right).
 \tag{2}
\]
For \(p\ge30\) a first-row alternative strengthens this to
\(s\ge W(p)+16\). That inequality also holds at \(p=29\) by the
existing uniform DIRK floor. The reverse proof uses ordinary full
order; these statements are not claimed under caterpillar conditions alone.

## Count the increments ending by a cut

Work first over a field. Let \(D_j\) be the word-profile defect spaces
in the written [weak-window proof](moenius-asymptotic-lower-refinement/README.md).
The grade counts letters in \(A,C\) applied to the constant column.
The actual words are caterpillar weight vectors, so \(D_J\subseteq E_J\),
where \(E_J\) is the full rooted-tree space through grade \(J\), i.e.
through \(J+1\) vertices. Do not replace the word space by the full
defect space in the weak-window proof.

Let \(d_k\coloneqq4k^2-1\). The weak-window result forces
\(\dim D_{j+1}-\dim D_j\ge k\) at every step
\[
 d_k-1\le j\le p-1-d_k,\qquad 2d_k+1\le p.
 \tag{3}
\]
The separated degree is
\(\min(j+1,\lfloor(p-1)/2\rfloor,p-1-j)\); width \(4k^2\) requires
\(k\) defects. Distinct paid layers at a step lie between 1 and the
increment, so their count is at most the increment.
Count only steps \(j<J\) for \(D_J\); step \(j=J\) ends in \(D_{J+1}\).
The initial space \(D_0\) is zero.

Set \(J=p-\delta\), with
\(3\le\delta\le\lfloor(p+1)/2\rfloor\). A paid layer loses
\((\delta-d_k)_+\) steps at the cut, namely \(J,\ldots,p-1-d_k\)
when this range is nonempty. Thus
\[
 \dim D_J\ge W(p)-\sum_{8k^2-1\le p}(\delta-d_k)_+ .
 \tag{4}
\]

## Add clock columns and reverse rows

Use clock polynomials of degree at most \(\delta-1\). The unanchored
Hilbert test of the weak-window proof separates their evaluations
modulo \(D_J\). Its two budgets are \(2(\delta-1)+1\le p\) and
\(J+\delta=p\). Also \(\delta-1\le J\), so all these clock columns
belong to \(E_J\). Hence \(\dim E_J\ge\dim D_J+\delta\).

Use the [primitive reverse flag](../lean/RKCert/ReviewedNative/DIRKUniform.lean) at level \(n=\delta-2\ge1\),
with its exact annihilation budget \(J+n+2=p\).
The existing **DIRKUniform.dirk_reverse_rank_budget** gives
\[
 s\ge\dim E_J+(n-1)+\dim\operatorname{primitiveBack}_1
   \ge\dim E_J+\delta-3 .
 \tag{5}
\]
This is the join of ReverseFlag.primitiveBack_annih with
DIRKReverseGrowth.dirk_primitiveBack_rank_gain. It requires neither
a nonzero first seed nor a physical zero row or terminal refund.

The bonus over \(W(p)\) is therefore
\(2\delta-3-\sum_{8k^2-1\le p}(\delta-d_k)_+\).
For adjacent feasible cuts, its increment from \(\delta\) to \(\delta+1\) is
\(2-\#\{k:d_k\le\delta\}\); every such layer is paid.
Since the first three \(d_k\)'s are \(3,15,35\), the bonus grows up
to \(\delta=15\), stays at 15 through \(\delta=35\), then decreases.
This proves (2), and \(\delta=15\) is allowed already at \(p=29\).

Earlier cuts do not improve this raw count for \(p\ge7\).
For \(J\le Q=\lfloor(p-1)/2\rfloor\), clocks of degree at most
\(J\) and the raw reverse count add \((J+1)+(p-J-3)=p-2\), while the
forward count is nondecreasing. For odd \(p\), \(J=Q\) is already a
late cut. For even \(p\ge8\), moving from \(J=Q\) to \(Q+1\) loses
one direction from clocks plus reverse but gains the \(k=1\) layer
at step \(j=Q\). Cuts \(J\ge p-2\) earn no guaranteed reverse rank
and give at most two affordable clock columns. Use the known floors
at smaller orders.

## One more dimension, without counting a terminal coordinate

For \(p\ge30\) keep \(J=p-15\) and \(n=13\).
The quadratic defect \(2A\mathbf c-\mathbf c^{\odot2}\) lies in
\(D_2\), since the two words have identical nominal polynomial \(x^2\).

- If it is nonzero, \(\dim D_2\ge1\). All layer counts begin at
  \(j\ge2\), so this dimension was not counted in (4).
- If it is zero, the first entry reads \(a_{00}^2=0\) by lower
  triangularity. Over the field, \(a_{00}=0\), so the whole first row
  vanishes. The first coordinate of every word profile now equals
  its nominal constant term. If a degree-15 polynomial evaluates
  into \(D_J\), it is \(xh(x)\); the 15 shifted Hilbert moments detect
  \(h\). They are paid by \(30\le p\) and \(J+15=p\). Since \(15\le J\),
  this gives 16 independent clock columns modulo \(D_J\) in \(E_J\),
  rather than 15.

Either case adds one. At \(p=29\), the existing
[uniform Lean theorem](../lean/RKCert/ReviewedNative/DIRKUniform.lean#L129) gives \(40=W(29)+16\).

**Optional unit-diagonal case.** If the first reverse packet had rank
zero, DIRKReverseGrowth.dirk_primitiveBack_one_zero would kill both
seeds. The last active weight then has \(1-c_t=0\) by
LastActive.dirk_reflected_zero. At \(k=0\),
LastActive.dirk_seed_value makes its seed \(a_{tt}b_t\ne0\), a
contradiction when the last diagonal is nonzero. Retaining that rank
in (5) gives \(W(p)+17\) for \(p\ge29\) with unit diagonal, including
strict SDIRK over fields. It does not supersede the stronger
nonsingular floors or claim this for merely nonzero diagonal over rings.

## Examples and coefficient domains

At \(\delta=15\), only \(k=1\) loses steps. Those steps are
\(j=J,\ldots,p-4\), twelve in all. At \(p=256\) these are
\(241,\ldots,252\), so grade 241 is included, but step 241 is not.

| Order | Full weak layer sizes | \(W(p)\) | Raw bound | Quadratic alternative |
|---:|:---|---:|---:|---:|
| 60 | 55, 31 | 86 | 101 | 102 |
| 70 | 65, 41 | 106 | 121 | 122 |
| 256 | 251, 227, 187, 131, 59 | 855 | 870 | 871 |

Reduce any nonzero commutative unital ring to a maximal-ideal
residue field, preserving the order equations and lower triangularity.
Use HasOrder.lower_triangular_of_all_fields; for the optional case
use HasOrder.unit_diagonal_of_all_fields. All paid integers are
nonzero in the field because \(p!\) is a unit. Select the quadratic
case after reduction; no nonzero ring element is canceled.

Already (2) and the known low-order floors imply \(s\ge p^{3/2}/5\)
for every positive \(p\) in the ordinary class. For \(p\ge141\)
use the previously published \(3+S(p)\) envelope, which is smaller
than (2). On \([29,30],[31,70],[71,126],[127,140]\), the bound
\(W(p)+15\) is affine and its difference from \(p^{3/2}/5\) concave.
The endpoint values of \(25(W(p)+15)^2-p^3\) are
13636, 13000, 16434, 23025, 32714, 102124, 127242, 266225.
For orders 6–28 the uniform DIRK bound suffices; through order
five the quadrature Hilbert matrix gives \(s\ge\lceil p/2\rceil\).
The leading asymptotic coefficient of this lower estimate remains \(\sqrt2/6\).
