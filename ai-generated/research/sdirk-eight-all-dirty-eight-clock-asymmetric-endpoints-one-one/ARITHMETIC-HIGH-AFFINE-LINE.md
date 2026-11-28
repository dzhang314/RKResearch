# High singular arithmetic curve: rank-safe affine h relation and degree-loss split

**Result (2026-11-28).** In the last singular arithmetic chart of the [different-visible-D eight-clock classification](ARITHMETIC-DISTINCT-AXIS-EQUAL-WIDTH.md), let \(W(p,q)\) be the remaining irreducible \((53,53)\) pure projection factor, and \(U(h,p,q),V(h,p,q)\) the two folded sextics. Every actual characteristic-zero candidate on \(W=0\) satisfies a single explicit relation \(A(p,q)+hB(p,q)=0\), with both coefficient polynomials of bidegree \((47,46)\). Either \(B\ne0\) and the actual \(h\) equals \(-A/B\), or \(A=B=0\) and the point is a singular point of \(W\). Simultaneous \(h^6\) leading loss is excluded. No exclusion of every singular point or every regular-line point is asserted here, and the independent reflected-star high/high chart is untouched.

## Affine relation without leading-degree or rank assumptions

For each folded sextic take \(h^jU\) and \(h^jV\) for \(0\le j\le4\) as ten columns, in the coefficient basis of degrees \(0,\ldots,10\) in \(h\). Denote the corresponding coefficient row vectors by \(R_i\). At a true finite common root \(h\) of \(U,V\), every shifted column vanishes there, so
\[
 R_0+hR_1=-\sum_{i=2}^{10} h^i R_i .
\]
Use the determinant on ten rows, keeping \(R_2,\ldots,R_{10}\) fixed, and take \(A_\mathrm{raw}\) and \(B_\mathrm{raw}\) as the alternatives with \(R_0\) or \(R_1\) first. Linearity in the first row and repeated-row vanishing prove \(A_\mathrm{raw}+hB_\mathrm{raw}=0\) in any coefficient field, including simultaneous leading-degree drops. This is a determinantal degree-one subresultant gate rather than a specialization claim from an intermediate divided pseudo-remainder.

The exact fraction-free determinant replay obtains bidegree \((50,49)\) for each raw coefficient, with an exact common gcd equal, up to a nonzero rational scalar, to \((p-q-1)^3\). This factor is genuinely nonzero because \(p-q-1=-(r-1)(s-1)\) for the nonpole reciprocal gaps. Divide **both** coefficients by that same factor and no others, preserving the displayed affine relation. The resulting coefficients \(A,B\) each have bidegree \((47,46)\), and neither is divisible by \(W\). This does not assert that \(B\) is nonzero at all points of \(W\). Its zero branch implies \(A=0\) and remains explicit below.

## Exclusion of simultaneous nominal sixth-degree loss

The two sixth-degree coefficients, after stripping the true factor \(p-q-1\), have bidegrees \((7,3),(6,3)\). If both vanish, their exact \(q\)-resultant has \(p\)-degree 21. Seven of its eight irreducible factors are excluded by exact guard lines in the characteristic-zero coefficient fields, with a stable degree cap checked before using the line. The remaining cubic is \(p^3+6p^2+9p+1\). For it, at the simple place \(\ell=17,\bar p=8\) the two leading polynomials and \(W\) have unit-preserved \(q\)-support with gcd \(q+14\): one original full nominal degree is retained, and hence \(\bar q=3\) is the only possible residue. Under the actual simultaneous leading-loss premise both sextics upstairs have degree at most five. At this residue, \(U,V\) have degrees five and four, with joint \(h\)-gcd one. In particular the degree-five leading coefficient is a unit at this place. This forces integrality of \(h\) after extension and contradicts the unit gcd even in the algebraic closure of the residue field. None of these finite tests inverts a true tableau guard in the residue field.

## What a vanishing slope still means

With at least one actual sextic retaining degree six, suppose \(B=0\) and the sextics have a genuine common finite root \(h\). If their \(h\)-gcd had degree one, the ten shifted columns would be independent: a syzygy \(a(h)U+b(h)V=0\) with \(\deg a,\deg b\le4\) forces each of the coprime cofactors of the gcd to divide the opposite coefficient, and one cofactor has degree five. Hence the ten columns form a basis of the ten-dimensional subspace of degree-\(\le10\) polynomials divisible by that linear gcd. Projection to rows \(1,\ldots,10\) (forgetting the constant coefficient) is injective there, since a nonzero constant is not divisible by a linear polynomial. This would give \(B\ne0\), a contradiction. If the other sextic is identically zero, the ordinary Sylvester rank is already at most six, so it is covered by the same derivative conclusion. Otherwise the actual \(h\)-gcd has degree at least two.

The full twelve-column Sylvester image therefore has rank at most ten, its codimension at least two coming from the common \(h\)-factor of degree at least two (or from the vanishing column block). Every \(11\times11\) cofactor vanishes, so both first derivatives of the full \(h\)-resultant with respect to \(p,q\) vanish. In this chart that resultant is a nonzero constant times \((p-q-1)^3 I(p,q) W(p,q)\), and \(p-q-1\) and the width factor \(I\) are both nonzero by the earlier exact exclusions. Since \(W=0\), the product rule forces \(W_p=W_q=0\) at a vanishing-slope candidate. This is a **necessary** restriction on the still-open slope-zero branch; no smoothness assumption on the high curve is made.

## Replay and native checks

Python 3, SymPy 1.14 and python-flint 0.8, with optional `RK_MP_LIB` as earlier:

    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python arithmetic_high_h_line.py
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python check_high_both_leading.py

The native scalar module `../../lean/RKCert/Research/SDIRKEightArithmeticHighAffineLine.lean` checks the linear-functional span and affine row transfer and the derivative product guard, with algebraic hypotheses explicit. It has no Mathlib or repository imports and passed stocks Lean **4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1** with only the standard axioms. The matrix construction and these exact resultant checks are separate source/replay proofs. At this point the \(B=0\) singular fibres and the \(B\ne0\) graph/scale/trace test are not closed.
