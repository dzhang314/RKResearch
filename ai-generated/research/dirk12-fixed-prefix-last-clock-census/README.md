# Finite normalized last clocks for four fixed DIRK12 openings

In the eleven-scalar-site, two-copy construction over \(S=\mathbb Z[1/12!]\), there are complete lists of **necessary** values of the normalized last old clock \(U\) for the three [fixed reflected prefixes](../dirk12-two-copy-old-prefix-classification/README.md) and the [fixed released-mini opening](../dirk12-two-copy-released-mini-tap/README.md). The lists need no height cutoff. They do not certify a continuation, apply to arbitrary prefixes, or tighten the general 19-stage upper bound.

| Fixed normalized opening | Exact paid last row | Also passes the body-collapse test |
| --- | ---: | ---: |
| Reflected, \(a=-1/2\) | 214 | 42 |
| Reflected, \(a=2/3\) | 256 | 40 |
| Reflected, \(a=4/5\) | 242 | 46 |
| Released mini tap | 262 | 64 |

## A finite exact last-row census

The last old row has literal donors at \(0,1,t,s,Z,U\).
Let \(P(X)=X(X-1)(X-t)(X-s)(X-Z)\) and \(J(U)=\int_0^U P(X)\,dX\), with the integral defined by rational monomial moments. Its normalized diagonal is exactly \(J(U)/P(U)\).

The physical scale \(g\) is a unit of \(S\). Indeed, \(g\) is an actual paid row sum, and it cannot vanish modulo an outside prime: every earlier decoder clock would vanish, and the actual two low last-row primitive identities would make the last copy vanish as well. [The two-zero-copy contradiction](../dirk12-two-copy-old-prefix-classification/README.md#two-zero-copies-cannot-occur-modulo-any-prime-above-12) uses the paid scalar and offset moments, so it applies unchanged to the released mini stencil. Hence \(U\) and each *normalized* last-row tap must be in \(S\).

For each opening there is a pin \(b\) such that \(J(1),J(b),1-b\) are \(S\)-units. Take \(b=t\) for all three reflected openings and \(b=s=1/5\) for the released opening. If either \(U-b\) or \(U-1\) had positive valuation at an outside prime, the numerator of the literal diagonal would be a unit there and the denominator a nonunit. Thus \(x=(U-b)/(1-b)\) and \(1-x\) are \(S\)-units.

The completeness input is [von Känel and Matschke's Table 1 at \(n=5\)](https://bmatschke.github.io/solving-classical-diophantine-equations/#data-for-s-unit-equations): their [S-unit computation](https://arxiv.org/abs/1605.06079) gives 190 positive primitive unordered triples \(A+B=C\) supported on \(2,3,5,7,11\). The replay independently generates 190 triples with \(C\le18225\), which exhausts the list by the published count. The six sign/permutation choices are \(A/C,B/C,C/A,C/B,-A/B,-B/A\). After deduplication there are 1,137 values of \(x\). Mapping to \(U\) and removing collisions with the five earlier donor clocks leaves 1,134 values for each opening. The literal six cardinal integrals give the exact denominator checks and the first column of counts.

## When a body label collapses, a fixed quintic splits

Work in \(\mathbb F_p\) with \(p>12\), and write \(Y=1-X\). The paid ordinary scalar rule is exact for degree eleven, and the paid offset weights multiplied by their body clock are exact through degree seven for the formal weight \(-XY^3/6\). Assume the six physical body slots reduce to at most five distinct nonzero labels. Choose a monic degree-five \(B\) with distinct nonzero roots containing all those labels. Choose a monic cubic \(H\) containing all remaining head labels outside the anchors and body support, adding unused dummy roots as necessary, with \(H(1)\ne0\).

The polynomials \(XYBH\) and \(XY^2BH\) vanish at every scalar label and have degrees ten and eleven. The weighted offset rule gives \(I(XY^3BQ)=0\) for \(\deg Q\le2\). Write \(H=Y^2L+aY+b\), where \(L\) is linear and \(b=H(1)\ne0\). By the two scalar equations and the offset equations,
\[
 aI(XY^2B)+bI(XYB)=0,\qquad bI(XY^2B)=0.
\]
It follows that \(B\) is orthogonal under weight \(XY\) to \(1,Y,Y^2,Y^3,Y^4\). The degree-four moment matrix determinant is \(1/31052236723200000\), a unit at every \(p>12\). Thus its monic degree-five orthogonal polynomial is unique. The replay verifies it is
\[
 B(X)=X^5-\tfrac52 X^4+\tfrac{25}{11}X^3-\tfrac{10}{11}X^2
      +\tfrac5{33}X-\tfrac1{132}
      =\frac{v(33v^4-30v^2+5)}{1056},\quad v=2X-1.
\]
Because any choice of padded \(B\) must equal this polynomial, there cannot have been fewer than five nonzero labels: in that case two different pads are available. Hence exactly five labels remain, all roots of this quintic.

Apply the result whenever an outside prime divides the numerator of \(U\) or \(U-Z\). Since \(g\) is a unit, these conditions respectively vanish one copy or identify the two copies. The surviving distinct nonzero body labels must be the five roots. The exact split test checks that \(33T^2-30T+5\) has two distinct roots, each a nonzero square. At a retained outside prime the surviving nonzero copy must itself be one of the roots. The counts above impose only the complete split test, not a choice of \(g\).

## Replay

Run the adjacent standard-library Python script with an output JSON argument to reproduce the full candidate lists and outside-prime flags. The script checks every exact cardinal moment on every paid candidate and verifies the Jacobi polynomial by rational arithmetic. The companion core Lean file checks the exact Jacobi moments, weighted degree-four Hankel determinant, and the small-prime support of its denominator on the four target Lean versions. The S-unit completeness theorem and its application to the tableaux are mathematical.
