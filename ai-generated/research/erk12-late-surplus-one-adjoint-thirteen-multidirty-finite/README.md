# All multi-dirty thirteen-clock abscissae now form a finite algebraic set

**Theorem.** Under the real nineteen-stage [thirteen-clock minimal-donor hypotheses](../erk12-late-surplus-one-adjoint-thirteen-clock-mixed-recipients/README.md), if more than one numerical clock is dirty, all thirteen abscissae range over a finite algebraic set. This includes the six-dirty cases with two nonfixed mixed recipients. It does not assert that any particular candidate supports a tableau or that the tableau coefficients are finite in number.

Only six dirty labels remain to consider, by the [five-dirty finite census](../erk12-late-surplus-one-adjoint-thirteen-five-dirty-finite/README.md). Both mixed recipients are nonfixed by the [fixed-mixed exclusion](../erk12-late-surplus-one-adjoint-thirteen-fixed-mixed-closure/README.md). Besides the fixed seven and the minimal donor's Gauss triple, precisely three labels remain: the two mixed labels and the one additional purely dirty label. One of the three is the known half clock.

## Retain both free clocks, rather than fitting one at a time

In units of the minimal donor clock \(t\), the known Gauss labels are \((1\pm\sqrt{15}/5)/2,1/2\), and the known half ratio is \(k=(1-u/2)/t\), for one of 25 fixed pairs \((t,u)\). Denote the two remaining normalized labels by \(a,b\). There are two distinct possibilities:

* If \(k\) is purely dirty, \(a,b\) are the mixed labels. The two moment equations for the projective amplitude polynomial \(P\) use the factor \((X-a)(X-b)\).
* If \(k\) is mixed, name the other mixed label \(a\); now \(b\) is the remaining purely dirty label. The moment equations use \((X-a)(X-k)\).

The rank-two moment argument applies in both cases because the two mixed labels are distinct from the Gauss triple. In each case \(P\) is its actual amplitude polynomial up to nonzero scale, not a freely chosen quadratic. For each of the 120 orders of three distinct dirty labels among the six, the genuine inlet polynomial is zero. By the first-three alternative in the preceding five-dirty theorem, either its clean resultant or its fourth-dirty determinant must also vanish; both tests use only the first three labels. The theorem proving this alternative places no restriction on the value or identity of the fourth dirty label.

## Prove finite intersections after the actual half specialization

The replay first treats \(k\) as an indeterminate over \(\mathbb Q(\sqrt{15})\), in addition to \(a,b\). Only exact symbolic factors expressing forbidden clock coincidences are divided from the inlet (864 divisions across both role cases). Every such divisor remains forbidden at all of the actual half ratios. It then takes the verified degree-eight number field containing all fixed abscissae and the Gaussian radical and uses a **single compatible place** at \(10,000,019\) for both \(k\) and \(\sqrt{15}\).

For every specialization, the degree in \(a,b\) of each projected polynomial at that place equals its symbolic upper bound before specializing \(k\); there is no leading-degree loss to hide a component. All **12,000 bivariate pairs** are coprime at the place. The primitive-factor and affine Bézout argument of the preceding theorem therefore shows that the actual characteristic-zero intersections are finite. For each fixed \((t,u)\), the sum of degree products is at most **45,300** candidate pairs when the half is purely dirty and **14,392** when it is mixed. The remaining eleven labels were already fixed by \((t,u)\).

This is a joint finite reduction of the remaining two variable abscissae, not an enumeration of candidate coefficients or an existence claim. It does not cover the solitary-dirty-label branch; there is no change to the unrestricted real 19–20 interval. Run the shared verifier `python3 ../../tools/verify-inputs-v1.py .` at revision `0a2ba11be6c558fc3bb2c641fe80586041818df7`, then `python3 check.py | diff -u check.expected.txt -` with SymPy and python-flint. This is exact arithmetic and a written proof, not a native Lean result.
