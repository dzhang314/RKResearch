# At the midpoint host, a clean seventh cannot precede two distinct nonzero raw clocks

**Theorem.** In the real width-nineteen aligned full-spread two-escape multiclock six-quiet core with \(Bv=0,\lambda=\mu=0\) and the nonzero affine terminal marker sharing \(\eta=1/2\), suppose physical7 is clean. Then physical8 and physical9 cannot both be raw at distinct nonzero abscissae. This does not address an origin eighth with a coincident clean tenth, hosts other than the midpoint, or a prefix where physical7 is raw. The unrestricted ERK12 interval remains **19–20**. This is an exact original-tableau certificate, not native Lean.

## 1. Project the three actual equations

Use the [clean-tenth slope reconstruction](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-shared-marker-clean-seven-raw-nine-clean-ten-slope-recovery/README.md). The [degenerate-conic exclusion](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-shared-marker-clean-seven-raw-nine-degenerate-conic-exit/README.md) ensures \(d(S)\ne0\). The three true conditions for \(t=c_3\), \(S=X_6=X_7\), \(y=X_{10}\) are \(K(t,S)=R_1(t,S,y)=M(t,S,y)=0\). Here \(M\) is the raw-pair marker applied to the two **original** nonzero donors reconstructed by their sum and product. Since six raw slots are filled through physical9, physical10–12 are clean, and \(y\notin\{0,2,S\}\).

If \(S=4\), \(K\) has true degree three in \(t\), and the unstripped \(K,R_1,M\) have respective \(t\)-degrees \(3,4,4\). Their two exact \(t\)-resultants with \(K\) have constant gcd in \(y\). This treats the leading loss without a padded resultant.

Otherwise, use the quartic \(K\) to reduce \(M\) to degree at most three in \(t\) by Horner pseudodivision. The replay verifies that the content in \(t\) of the pseudoremainder consists only of actual frame, cone, amplitude, or old-clock guards, and the already treated \(S-4\). In particular its nonscalar factors are supported on the nonzero source quantities evaluated at the **reconstructed** slope, not arbitrary roots of a projection. Divide this content to obtain \(M_{\rm red}\). Both resultants
\[
 D=\operatorname{Res}_t(K,R_1),\qquad
 E=\frac{\operatorname{Res}_t(K,M_{\rm red})}{(S-4)^3 S^6}
\]
then vanish at the actual \(S,y\). The displayed denominator of \(E\) divides exactly and has no zero in this case. The actual degrees in \((y,S)\) are \((12,20)\) and \((12,36)\). The exact scale polynomial \(\operatorname{Res}_y(D,E)\) has degree 656, with divisor
\[
 S^{80}(S-1)^3(S-2)^{16}(S-3)^{16}(S-4)^7(3S-5)^{16}
 (9S^2-46S+60)^{16}(3S^2-6S-4)^3 .
\]
This degree-176 divisor leaves exactly two irreducible factors over \(\mathbb Q\), of degrees 108 and 372. No degree claim is obtained from modular sampling.

## 2. Remove the exact scale artifacts

The real guards already exclude \(S=0,1,2\) and \(9S^2-46S+60=0\); \(S=4\) was treated separately. At \(S=3\), the exact \(y\)-gcd is \((y-4)^4\), so \(B_*(3,y)=0\), contrary to the clean-tenth reconstruction. At \(S=5/3\) the exact gcd is \(y^4\), contrary to freshness.

For \(3S^2-6S-4=0\), take the monic polynomial
\[
 Y(y)=y^3-\frac{S+5}{2}y^2+\left(S-\frac23\right)y+\frac{S+4}{3}.
\]
It divides \(D,E\) in the actual quadratic coefficient field. Use its chosen place \(S\mapsto818\pmod{1697}\). At this place at least one projected \(y\)-polynomial has unit degree-12 leader and their gcd is precisely \(Y\). Thus all their exact common roots are integral and lie in the monic divisor \(Y\). The replay checks the exact identities \(K(0,S)=0\), and \(Y\mid R_1(0,S,y),M(0,S,y)\). Thus the actual \(y\) has an **exact** common \(t\)-witness \(t=0\). At all three residue conjugates of \(Y\) the actual quartic \(K\) has unit leader and the original three \(t\)-equations have gcd \(t\). No two distinct exact common \(t\)-roots can collapse to that simple residue factor: they are integral and would give a monic common divisor of degree two after reduction. Accordingly the actual \(t=0\), violating the inlet guard.

## 3. Test the two remaining fields on the actual tableau

For each irreducible factor use one chosen place over 1697 in the abstract scale field. Its unit leading coefficient makes \(S\) integral. These are not restrictions to selected real roots: any real root of the irreducible factor gives an embedding of the same abstract field, and the chosen place extends to the proposed algebraic tableau coordinates. The replay verifies the degree-12 leading-unit condition for the \(y\)-equations and linear residue gcd at each selected place; consequently the actual \(y\) is integral and reduces to the recovered value. The quartic \(K\) then has a unit leader. In the degree-372 field, the original equations \(K,R_1,M\) in \(t\) have constant residue gcd, immediately excluding its scale.

In the degree-108 field, their residue gcd is linear. Reconstruct \(t\), the slope and the true pair sum and product using unit denominators. The driver on the original clean tenth is the nonhost marker value proved in the slope packet. Retain the two distinct original raw donors as the two coordinates on \(1,x\) in their monic clock quadratic, so their aggregation uses neither an artificial stage nor a field choice for the two labels. The checker evaluates the raw marker and the original four high equations on clean10 before using its actual label and driver as one extra clean donor.

The four known early clean abscissae \(0,2t,St,yt\) now determine the remaining two clean clocks by the [exact Cauchy remainder condition](../erk12-nineteen-aligned-five-seven-two-escape-six-dirty-marker-census/README.md#6-exact-early-hull-remainder-condition-for-the-shared-marker). The corresponding two equations for the reflected monic quadratic have unit determinant. Thus the actual clean11 clock is integral and satisfies that quadratic. Its three grade-six conditions and original marker condition give an augmented determinant on the two original raw donor coordinates, the clean10 donor and the right-hand side, after solving only the five old paid input equations. That determinant has constant gcd with the true clean-clock quadratic in the selected residue field. Hence no actual clean11 can follow. Neither unknown raw or clean tap was presumed integral.

The bounded cold replay takes about nine seconds with python-flint.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
