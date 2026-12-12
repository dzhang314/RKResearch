# Sharp degree cap for the same guarded role norm (source only)

This note strengthens just the degree statement from the exact
guarded-norm proof. It does not modify the frozen reconstruction
or quartic receipts. Use the padded marked/first-adjoint pair
\(M,F_u\) and \(R=\operatorname{Res}_{3,3}(M,F_u)\) of the
[two-cubic formulas](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-two-cubic-resultant-p19-preflight/README.md).
The [guarded proof](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-preflight/README.md#1-polynomial-inputs-and-earned-guards)
has the exact same factor \(B=r^{10}(r-u)^4(r-a)^2(r-b)^2(u-a)(u-b)u\)
and the fixed-denominator coefficient ring over which \(R/B\) is
polynomial. It gives the earlier raw separate bounds \(60,30,27,27\).
Here we improve only the second, for the selected third label \(u\).

Hold \(r,a,b\) fixed and let \(u\) be indeterminate. In the notation
of the two-cubic proof put
\[
                         Z_u=rP_u-DE_u .
\]
It is independent of \(u\), and is generically nonconstant affine in
\(D\) since \(E_u\) is not identically zero. We have
\(uS_u=-Z_u u^2+O(u)\) and \(V_u=7Z_u u^3+O(u^2)\):
indeed \(S_u=(r-u)Z_u-DrP_u\), and the cubic leading term
of \(L_u\) is \(7u^3\), while \(B_u^*\) has degree two.
In the summand of \(M=\sum_i u_iS_i\prod_{j\ne i}V_j\)
indexed by \(u\) the maximal \(u\)-degree is \(2+2+2\);
in the other summands it is \(1+3+2\).
Hence the coefficient of \(u^6\) in M is a multiple of \(Z_u\).

For the second cubic, with \(G_2(x)=x(rx-a)(rx-b)\) and
\(C_j=\int_0^1x^jG_2(x)\,dx\), the shared moments satisfy
\[
 \widehat A_j=rC_{j+1}-uC_j,\qquad
 \ell'(x)=(C_2-C_1)-(C_1-C_0)x .
\]
The \(-uC_j\) part of \(\widehat A_j\) contributes
\(-u\ell'(x)\) to \(\widehat\ell(x)\). Its contribution to
\(\widehat S_c=\int_0^1\widehat\ell(x)(x-1)G_2(x)\,dx\)
is zero: \(\int\ell' G_2=\int\ell' xG_2=C_0C_2-C_1^2\).
Thus \(\widehat S_c\) is independent of \(u\). The last term
\(D^2r^3u\tau'(u)\widehat S_c\) of \(F_u\) has \(u\)-degree at
most three. The first two have degree at most four, with their
\(u^4\)-coefficients divisible by \(Z_u\) from \(S_u\).
Therefore the \(u\)-top polynomial of \(F_u\) in degree four
shares this same factor.

The coefficient of \(u^{30}\) in R is precisely the
degree-\((3,3)\) **padded** determinant of these top polynomials,
since every determinant monomial uses three coefficients of each
cubic and \(3\cdot6+3\cdot4=30\).
They have a common finite root of \(Z_u\) over the generic remaining
field; if either top polynomial vanishes identically the determinant
is zero as well. This does not require either to retain full cubic
degree. Thus \(\deg_u R\le29\). After the same exact B division,
the four separate bounds are \(42,22,24,24\).

At parameter infinity six hull roots stay bounded, tending to the
simple \(J_6\) roots, and a single root grows at most linearly (from
the root sum). Across the symmetric 420 roles this distinguished
root is the endpoint in \(6\binom52=60\), the third label in 60,
and an unselected earlier label in \(6\cdot5\cdot4=120\).
The product \(\mathcal N\) therefore has degree at most
\[
                         60(42+22)+120(24)=6720 .
\]
The [verified residue norm](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-reconstruction-receipt/README.md)
has degree 6720 and leading coefficient 3. Together with coefficient
integrality at 19, this proves exact characteristic-zero degree 6720
and that its leading coefficient is a 19-adic unit.

No integrality of the **parameter** at 19 enters this proof. Given
the result, integrality would also follow independently in this
narrow chart: a negative valuation at a root of \(\mathcal N\) makes the
highest-degree term have strictly smaller valuation than every other
term. This optional implication does not replace the earlier broader
projective place theorem. No numeric replay is used here.
