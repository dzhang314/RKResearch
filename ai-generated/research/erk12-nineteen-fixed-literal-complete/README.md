# Complete exclusion of the fixed-literal protected rank-seventeen chart

**Result.** A real strict order-twelve explicit Runge–Kutta
tableau with 19 stages cannot lie in the protected aligned
full-spread chart
\[
  (f_5,f_6;r,q)=(5,7;5,4), \qquad
  d\in U,\ Bw\in K,\ h\in K,\quad \dim E_8=17
\]
when \(\kappa=c_{18}\) is a fixed nonunit Lobatto clock and
\(h\) is a literal nonzero two-peer contrast at that clock.
This includes both values (zero or nonzero) of the original
square residue, and both honest and dirty literal peers.
The result is scoped to that chart, not a real width-19
exclusion without these guards.

Protected alignment means the original \(bA=b(I-C)\) with
literal \((bA)_{18}\ne0\).
The fixed clocks are the roots of
\(F=XD\), \(D=132X^5-330X^4+300X^3-120X^2+20X-1\),
together with the unit where relevant.
Use true rooted grades (size minus one).
The [literal fixed-pooling proof](../erk12-nineteen-uncoupled-literal-fixed-merge/README.md)
gives nine actual head labels and the exact scalar residue
\[
             F R^2-QS=\delta B_9/(X-p),\qquad p=c_4=c_5 .
\]
It proves the penultimate and last positive canonical honest
positions are exactly physical16/17 independent of \(\delta\).
The three earlier canonical positive honest positions
therefore force the first to be at most13.
The physical18 duplicate and terminal19 are retained,
even when a same-clock real counterpart is earlier.

## Exhaustive dispatch

| Exact branch | Elimination |
| --- | --- |
| \(\delta=0\) | The [complete zero-square dispatch](../erk12-nineteen-literal-zero-square-complete/README.md) handles both complementary and noncomplementary \(p\), both actual matches and all true missed heads. |
| \(\delta\ne0\), first positive honest at most10 | The [positive-square initial cut](../erk12-nineteen-literal-nine-donor-square/README.md) and its [true commutator follow-on](../erk12-nineteen-literal-positive-donor-commutator/README.md) force the first position at least11. |
| \(\delta\ne0\), first at11, second at12 or13 | The [adjacent case](../erk12-nineteen-fixed-literal-nonzero-square-eleven-twelve/README.md) and [one-gap case](../erk12-nineteen-fixed-literal-nonzero-square-eleven-thirteen/README.md) use the actual Cauchy kernel and the true fixed affine operator. |
| \(\delta\ne0\), first at11, second at14 | Both the [fixed clock overlap](../erk12-nineteen-fixed-literal-nonzero-square-second-fourteen-overlap/README.md) and [off-fixed last raw](../erk12-nineteen-fixed-literal-nonzero-square-second-fourteen-off-fixed/README.md) are excluded. The third must be by15, so this exhausts second placement after first11. |
| \(\delta\ne0\), first at12 | The [first-twelve reduction](../erk12-nineteen-fixed-literal-nonzero-square-first-twelve/README.md) leaves only a unit raw13 with a true zero tap from honest12, and exactly two scalar types. The [unit closure](../erk12-nineteen-fixed-literal-nonzero-square-unit-closure/README.md) transfers both types by a legitimate adjacent permutation to impossible first13 unit profiles. |
| \(\delta\ne0\), first at13 | The [actual honest eigenrelation and spectral gate](../erk12-nineteen-fixed-literal-nonzero-square-first-thirteen-unit-gate/README.md), with the [unit and zero-slope closure](../erk12-nineteen-fixed-literal-nonzero-square-unit-closure/README.md), leaves only nonzero \(\lambda\), a genuine nonzero tap \(A_{13,12}\), and the true repeat \(c_{12}=c_{13}=x\). This exact case is excluded by the [repeated-first-clock closure](../erk12-nineteen-fixed-literal-nonzero-square-repeat-closure/README.md). |

The branch reduction for the unit does not assume first12
was already excluded: it uses the earlier first12
*restriction*, then proves that both transferred profiles
are impossible before applying the exclusion to a zero
last tap at first13.
The two adjacent permutations only interchange independent
consecutive physical rows. Numerical equality of raw and
honest clocks is not used as equality of their profiles.
The optional re-anchor differs from those permutations:
it is the separately verified rooted-order-preserving
same-clock move at18.

No new arithmetic is in this join. The real rooted arguments
and exact fixed-field replays are in the individual leaves.
In particular fixed **nonliteral** \(h\), **nonfixed**
\(\kappa\), other pure ranks, and other protected/unprotected
chart choices are not ruled out by this result.
No complete native Lean proof or change in the unrestricted
real ERK12 stage floor is asserted.
