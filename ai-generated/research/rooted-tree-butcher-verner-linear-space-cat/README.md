# Linear-space constant-amortized generation of Butcher–Verner rooted trees

**Theorem.** The recursive largest-root-branch ordering described by
[Kværnø and Verner, Section 4](https://www.sfu.ca/~jverner/SQ.Alg.mainWeb.pdf#page=10),
attributed there to Butcher's 1969 suggestion, admits generation in either
direction with $O(n)$ working words and $O(1)$ amortized update time for
the unlabeled unordered rooted trees of order $n$. The output is a mutable
integer code of length $n-1$. Writing an independent full copy of each code
would instead cost linear time per tree. This is a new derivation within
this investigation and exact executable replay, not a Lean theorem or
a claim of established historical priority.

## 1. The split code

For a nontrivial tree $T$, remove its largest root branch $R$ in
the Butcher–Verner order (first by order, then by rank within its order).
The remaining rooted tree is $L$. Ties between identical branches
do not affect the result. Define recursively
$$
 D(\bullet)\coloneqq(),\qquad
 D(T)\coloneqq (|R|)\,\Vert\,D(L)\,\Vert\,D(R).
$$
Here concatenation is denoted by $\Vert$. The length is $|T|-1$;
the first integer $q=|R|$ determines the two consecutive code intervals:
the left has length $|T|-q-1$, the right length $q-1$. The code
is injective. At fixed $n$, increasing numerical lexicographic order
agrees with Kværnø–Verner's enumeration: first increase $q$,
then traverse left factors in their prior order, then right factors
in their prior order, keeping the pairs for which $R$ is no smaller
than every branch of $L$.

## 2. A constant-work prefix traversal

At a pending subtree of size $m\ge2$, let $c$ be an upper bound
on the size of its largest root branch. The next split digit belongs
to $[1,\min(m-1,c)]$. A chosen digit $q$ opens a left interval of
size $m-q$ with cap $q$, and a right interval of size $q$ with cap $q-1$.
An interval of size one has no digits and is skipped.

The additional requirement on the right interval is a lexicographic
lower bound when the largest branch of the completed left factor has
size exactly $q$. In that case the final $q-1$ digits of the left
factor are its largest branch's code. The right code must be no smaller
than that earlier contiguous interval. If the left factor is a singleton,
or its largest branch is smaller than $q$, no such bound is needed.

### One active comparison suffices

Maintain the outermost tight lower comparison, with its current source
position and target endpoint. While matching this source prefix,
any completed left factor inside it agrees with the corresponding
part of the earlier source. That source is canonical, so its nested
right code is at least its own lower bound. For every still-tight
nested comparison, the outer source digit is at least the nested lower
digit. Thus admissible next digits range from the outer source digit
to the basic cap (lower endpoint one if no comparison is active).

Equality advances the source pointer. Strict increase discharges
all currently tight comparisons containing that digit, since it
exceeds every nested lower digit. On reaching the target endpoint,
all comparisons nested within it have ended. Entering a right
interval installs its own lower bound only when no outer comparison
is already active. All source indices precede target indices.

The basic cap is always attainable: matching a tight source
preserves its parse sizes and caps; choosing a larger digit discharges
the bound. A newly encountered comparison uses an earlier admissible
code, so its source cannot exceed the basic cap. Every listed next
digit permits completion simply by choosing subsequent caps; hence
there are no dead ends. Increasing or decreasing traversal of the
admissible interval gives the corresponding lexicographic order.

### Constant-time parse continuation

Store split digits in a shared array. Each frame stores the current
position, size, cap, active source/end, and a link to the next
nonempty right interval pending completion of its left interval.
When both child intervals are nonempty, record the prior pending link
in the current split position, and start the left with a link to
that split. If the left interval is empty, start the right directly.
If the right is empty, start the left with the old link. When an
interval has no further digits, the link identifies the next
nonempty right interval without a scan. Its size and the left
factor's first digit are already in the array, so its lower bound
is found in constant time. The unwritten suffix may be overwritten
on backtracking; each recursive frame occupies constant words.
Each prefix edge costs $O(1)$ operations, and stack depth is at most
$n-1$.

## 3. Bounded average number of valid prefixes

Let $a_n$ count rooted trees of order $n$ and $P_n$ count valid
split-code prefixes including the empty prefix. Call a digit
saturated when it equals its basic upper cap; let $f(T)$ be the
number of consecutive saturated digits at the end of $D(T)$.
The greatest completion of any prefix always chooses subsequent
basic caps, so a complete code is the greatest completion of
exactly $1+f(T)$ prefixes. Hence
$$
 P_n=a_n+\sum_{|T|=n}f(T).
$$
For the largest-branch decomposition of $T$, the right code occurs
last and its internal caps agree with those for $R$ in isolation.
If $R$ is not tall, some digit in it is nonsaturated, so
$f(T)=f(R)$. If $R$ is tall, $f(T)\le f(R)+n$.

For a uniform random order-$n$ tree, let $q$ be the largest root-branch
size and $k$ its multiplicity. Conditional on the multiset of branch
sizes, the $k$ branches of size $q$ form a uniform multiset of $k$
from the $a_q$ types. The selected largest branch's nonnegative $f$
is bounded by the sum over these $k$ branches, whose conditional
expectation is $k E_q$ by symmetry, where $E_j$ is the mean of $f$
at size $j$. Let
$$
 M_j\coloneqq\max_{1\le i\le j}E_i,\quad
 \epsilon_n\coloneqq\mathbb E(k-1),\quad
 \delta_n\coloneqq n\Pr(R\text{ is tall}).
$$
Then $E_n\le(1+\epsilon_n)M_{n-1}+\delta_n$ for $n\ge2$.

Use [Otter's classical asymptotic](https://doi.org/10.2307/1969046)
$a_n\sim c\rho^{-n}n^{-3/2}$ with $A(\rho)=\sum_{j\ge1}a_j\rho^j=1$.
In particular $a_n^{-1}\le Cn^{3/2}\rho^n$ uniformly. Define
$$
 B_q(z)\coloneqq z\prod_{i=1}^q(1-z^i)^{-a_i}
              =\sum_m b_m^{(q)}z^m.
$$
This counts rooted trees whose root branches have size at most $q$;
$B_q(\rho)\le1$. Fix $c_0>0$ small enough that $\rho e^{c_0}<1$,
and put $z_q=\rho e^{c_0/q}$. For $i\le q$,
$z_q^i\le e^{c_0}\rho^i$, and $z_q^i\le \rho e^{c_0}<1$.
Since $-\log(1-x)$ is bounded by a constant times $x$ on this
fixed interval, we have a uniform bound
$$
 \log B_q(z_q)\le C_0\sum_{i=1}^q a_i z_q^i
 \le C_0e^{c_0}A(\rho)=O(1).
$$
For any fixed $r>0$ and integer $j\ge1$,
$(m+jq)^r\le C_r(jq)^r e^{c_0m/q}$. Summing over $m$ gives
the useful uniform moment bound
$$
 \sum_m(m+jq)^r b_m^{(q)}\rho^m
 \le C_r(jq)^r B_q(z_q)=O((jq)^r).
$$

### Largest-size ties are summable

For a tree with largest size $q$ occurring $k$ times, mark
$j=2,\ldots,k$. Remove its $j$ largest branches, recording their
ordered list and the remaining tree, capped at $q$. This is
reversible up to isomorphism, so
$$
 \epsilon_n a_n\le\sum_{q\ge1,j\ge2}a_q^j b_{n-jq}^{(q)}.
$$
With $v_q=a_q\rho^q$, sum over $n$:
$$
 \sum_{n\ge2}\epsilon_n
 \le C\sum_{q\ge1,j\ge2}v_q^j
 \sum_m(m+jq)^{3/2}b_m^{(q)}\rho^m.
$$
By the uniform moment bound with $r=3/2$, the inner sum
is $O(q^{3/2}j^{3/2})$. Since $\sup_qv_q<1$ and
$v_q=O(q^{-3/2})$, uniformly
$\sum_{j\ge2}j^{3/2}v_q^j=O(v_q^2)$.
The total is bounded by a constant times $\sum_q q^{-3/2}$.

### Tall greatest branches are summable

If the selected largest branch is tall of size $q$, removing
that fixed shape injects into residual trees capped at $q$, so
their number is at most $\sum_q b_{n-q}^{(q)}$. Therefore
$$
 \sum_{n\ge2}\delta_n
 \le C\sum_{q\ge1}\rho^q\sum_m(m+q)^{5/2}b_m^{(q)}\rho^m
 =O\left(\sum_{q\ge1}\rho^q q^{5/2}\right)<\infty.
$$
This uses the same moment bound with $r=5/2$ and $j=1$.

The recurrence now gives
$$
 M_n\le\left(M_1+\sum_{j\ge2}\delta_j\right)
           \exp\left(\sum_{j\ge2}\epsilon_j\right).
$$
Thus $P_n=O(a_n)$ and the traversal takes $O(a_n)$ total
steps and $O(n)$ words including initialization. Both directions
traverse the same trie.

## 4. Replay

Run python3 verify.py 16. The independent reference constructs the
Kværnø–Verner order by its original nested loops over cached left
and right factors. The streaming generator itself uses only its
split array, continuation links and recursion frames; the optional
prefix counter is replay instrumentation. Both directions match
the reference sequence by sequence through order 16, which has
235,381 trees and 890,210 valid prefixes (about 3.781996 per tree).
The reference cache is not part of the proved generator's space.
