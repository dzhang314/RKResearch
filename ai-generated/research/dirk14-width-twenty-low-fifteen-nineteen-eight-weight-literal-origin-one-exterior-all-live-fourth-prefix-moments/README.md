# The first weighted fourth debut has nonzero ghost tap and grade-five rank nine

In the normalized real width-twenty DIRK14 seven-pair chart with ranks \((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\), eight ordinary nonzero weights, a weighted literal first class, and one ordinarily weighted exterior singleton, suppose \(U=F_6^0\) is not clock-invariant and the first physically weighted nonorigin raw is itself the fourth proper retained debut. The [literal stage-ten prefix theorem](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-fourth-prefix-normal/README.md) then gives a true scaled order-seven prefix. Its ghost tap \(\kappa\alpha\) is nonzero, and its actual grade-five rank is nine. The sole extra input here is that the two paid scalar moments in that theorem cannot vanish simultaneously.

This does not assert a zero terminal diagonal, a nonzero separate adjoint Gram determinant, or an exclusion of the specified placement.

## 1. A pair of homogeneous equations on the original proper clocks

Let \(r\) be the original clock of the physical fourth debut under the prefix hypothesis, and \(a,b,c\) the original clocks of the first three proper debuts. The four are distinct nonzero roots of the ordinary proper hull \(W_\theta=J_7+\theta J_6\). Let \(s_1,s_2,s_3\) be the elementary symmetric polynomials in \(a,b,c\). The two normalized scalar moments would vanish together exactly if
\begin{equation}
     K\coloneqq 7r s_1-7s_2-6r^2=0,\qquad
     E\coloneqq 10s_3-5r s_2+3r^2s_1-2r^3=0.
\tag{1}
\end{equation}
These are the homogeneous identities from the prefix theorem, using the nonzero original \(r\) to clear the clock normalization. In particular no expression below uses the inverse of a residue clock.

Form the symmetric polynomial norm of \(K\), with a distinguished endpoint root and an unordered triple of distinct other root indices, 140 roles. Since its degree cap is \(100\) and \(W_\theta\) has fixed leading coefficient \(6435\), this norm belongs to \(\mathbb Z[1/6435][\theta]\) and has degree at most \(100\). The cap follows from the coordinate degrees two at the distinguished endpoint and one at each of the three earlier labels: a single far root occurs in 20 endpoint roles and 60 earlier roles.

## 2. Complete residue coverage at 107

Both modes compute the homogeneous norm on all 107 parameter residues, keeping multiplicities at repeated sampled roots, and compare those values against the degree-at-most-100 interpolant. The finite-difference and power-sum interpolants each give degree exactly \(100\) and leading coefficient \(6\). Their factors have degrees and multiplicities \((1,3),(2,1),(10,1),(19,1),(66,1)\), and the repeated linear factor is the residue \(\bar\theta=-1\). Since the reduction attains the degree cap with a unit leading coefficient, a characteristic-zero parameter making \(K=0\) is integral at every place above \(107\): otherwise the leading term of its vanishing norm would have uniquely smallest valuation. Extend such a place to the original proper roots. These are integral since their hull is monic after its unit leading coefficient rescaling. All hulls at the five residue factors are checked square-free, with nonzero constant coefficient.

For each **simple** factor the root-lifting argument of the [earlier ordered norm proof](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-dead-third-stage-seven-closed/README.md#3-the-unique-ordered-triple-is-in-the-factor-field) applies to the unordered norm: if a role vanishes in the reduced fiber, it contributes at least one positive parameter power under the formal lifts of the simple hull roots. Simplicity therefore gives exactly one vanishing role, with the distinguished endpoint fixed by Frobenius and its three-element unordered set stable. A stable triple is the entire union of irreducible hull factors of total degree three, disjoint from the endpoint. The elementary symmetric values in (1) are their product's coefficients. We test this complete short list directly in each factor field, not all elements of any field or an enlarged splitting field.

At the repeated norm root \(\bar\theta=-1\) there is **no** fixed-role assumption. Its hull factor degrees are \(1,1,1,1,1,2\), and the replay checks all 140 endpoint-plus-triple roles in the quadratic splitting field. Because this is a residue assertion, it is not deduced from any characteristic-zero exclusion of the exact parameter \(-1\).

There is one \(K=0\) role in each of the five checks; in all cases \(E\ne0\) on it. This excludes (1), including the repeated norm fiber, rather than excluding only a finite set of exactly known parameter values.

## 3. Consequence for the specified prefix

Under the stated physical placement the ghost row gives \((M_0,M_1)=\kappa(\alpha P(\mathbf c),\alpha C P(\mathbf c))\) in the original prefix theorem. The nonzero moment pair forces \(\kappa\ne0\) and its scalar \(P\)-direction outside the actual \(F_5\) ghost kernel. The prefix therefore has exact grade-five rank nine. The separate first-adjoint terminal equation and any deduction conditional on the terminal diagonal remain as in that theorem.

## Replay

Both exact modes verify the degree and all sample evaluations, the simple factor fields, the fully split repeated fiber, and the \(E\)-test on every \(K\)-zero role.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
