# A proper-active terminal is tested in five small residue fields

## Scope and provenance of the roles

Consider the normalized real width-twenty order-fourteen DIRK eight-active-clock rank-two chart after the zero-weight Radau normalization. The remaining actual late tail is \(j_1,r,N\), the earlier extra has raw weight zero and \(c_{j_1}\ne c_r\), and \(r\) is the singleton final proper ordinary-bearing debut. Its ordinary weight is nonzero. The Radau argument gives
\[
                \tau\coloneqq c_r,\qquad c_N=(2+\tau)/3 ,
\]
with \(\tau\ne0,1,\ c_N\ne1,\ c_N\ne\tau\). No proof here assumes \(\lambda=0\). Original terminal zero is already excluded by the preceding square proof. Assume in this packet that \(c_N\) belongs to the remaining seven proper **active numerical** labels. This includes a terminal inactive physical group whose numerical clock happens to equal an active proper label. A private inactive numerical clock is outside the packet.

After deleting both extras, the Radau parent establishes that \(r\) is the first actual proper weighted reflected row, with its nonzero retained scalar entry. The synthetic zero only precedes it, not as a proper label. The only possibly scalar-weighted original-zero group is represented by the literal first stage, last in reverse. The other two proper role labels are thus distinct reflected images of original proper hull roots, different from \(r\). Repeated physical rows at one numerical clock do not add labels: before the third proper label their scalar and divided-head observations are proportional to the first at that clock by the square parent's paid prefix statement. That parent gives \((-b^2+4ab-a^2)c=ab(a+b)\) for the **actual ordered** first three proper labels \(a,b,c\), here with \(a=1-\tau\); no role may swap \(a\) with \(b\) or \(c\). This equation is valid for every affine root in the repaired bank.

## Integral parameter and hull

Let \(J_n=(L_{n+1}+L_n)/(2x)\), with the shifted Legendre normalization \(L_n(1)=1\). The seven proper original labels are exactly the distinct roots of \(W_\theta=J_7+\theta J_6\). Adjacent orthogonal polynomials \(J_6,J_7\) have no common real root, so \(\theta=-J_7(\tau)/J_6(\tau)\). Since \(W_\theta(c_N)=0\) in the proper-active case, the exact integer polynomial
\[
 H_{13}(x)\coloneqq 3J_7(x)[3^6J_6((x+2)/3)]
                  -J_6(x)[3^7J_7((x+2)/3)]
\]
vanishes at \(\tau\). Its degree thirteen leader is \(2\cdot1716\cdot6435=22084920\), a unit at 107. Both bracketed expressions are integer polynomials. Since \(J_n(1)=1\), \(H_{13}(1)=0\), and the actual \(\tau\ne1\) allows exact division by \(x-1\) to define \(H_{12}\). No other factor is removed.

In particular \(\tau\) is algebraic and integral at every place above 107. Pick a place on the field of \(\tau\), then extend to the splitting field of the actual hull. The five monic irreducible factors used by the program multiply to \(H_{12}\bmod107\) after multiplication by its checked leading coefficient 13. Every possible reduction of \(\tau\) therefore induces an embedding of one tested factor field. The checks cover all roots of a factor by this embedding; they do not require a preferred numerical lift or Galois transitivity of the characteristic-zero tableau. At each such factor field the code checks \(J_6(\overline\tau)\ne0\), so \(\theta\) is integral. The unit leading coefficient of \(W_\theta\) makes every original proper label integral. All seven residues are distinct by the proved squarefree reduction, and none is 0 or 1. Also \(\overline a=1-\overline\tau\ne0\), so normalization by \(a\) is permitted at the place. Neither the underlying tableau entries nor the actual auxiliary divided-head ratios need be integral.

## A single elimination without any splitting extension

Inside each factor field use
\[
 R(T)\coloneqq\frac{\overline W_\theta(1-\overline a T)}{T-1},
 \qquad G(T)\coloneqq -T^2+4T-1,\qquad H(T)\coloneqq T(T+1).
\]
The division is exact polynomial division; its leading coefficient and the tests \(R(0)R(1)\ne0\) and squarefreeness are checked. The candidate normalized labels \(t=b/a,\ z=c/a\) reduce to distinct roots of \(R\) in an algebraic closure. The square relation reduces to \(G(\overline t)\overline z=H(\overline t)\). The degree-six central polynomial has the homogeneous substitution
\[
       Q(T)\coloneqq\sum_{i=0}^6 R_i H(T)^iG(T)^{6-i},
       \qquad R(T)=\sum_{i=0}^6 R_i T^i .
\]
At any compatible role \(Q(\overline t)=G(\overline t)^6R(\overline z)=0\); none of the displayed eliminations divides by a guard. In fact \(G,H\) are relatively prime, excluding a simultaneous vanishing of these two factors. This proof does not discard \(2\overline t-1=0\), \(2-\overline t=0\), or any nonunit source denominator of the original resultant.

Every candidate \(\overline t\) is a root of the checked \(\gcd(R,Q)\) computed **over the factor field**; this includes candidate roots in every extension. The only dispensable root in that gcd is 2: \(H-TG=T(T-1)(T-2)\), \(G(2)=3\ne0\), so a root at 2 would force \(\overline z=\overline t\), impossible for two different actual roots of the squarefree-reduced hull. This is an exclusion of a duplicate role, not simply a failing reduction of a characteristic-zero guard. The test records the complete gcd, its removed \(T-2\) part, and the full remaining factor for each field.

An empty final residual list rules out this proper-active terminal case in the stated chart. A nonempty list retains every possible role in those exact factors; it is not an exclusion. The terminal-zero result is separate and characteristic zero. Private inactive terminal clock(s) remain open even if this screen has no surviving role, and the unrestricted real DIRK14 interval remains 20–21.

## Bounded exact replay

There are five fields of degrees \(1,1,3,3,4\), with no relative field extension. The script verifies the ground factor decomposition and exact guards, then computes \(Q\bmod R\) in two ways (by direct homogeneous polynomial construction and by modular Horner accumulation). It verifies a Bézout identity and exact common divisibility before recording the residual. All residue polynomials have degree at most twelve, except that the characteristic-zero construction begins at degree thirteen. There is no full hull splitting, role enumeration, unrelated parameter scan, or other prime.

~~~sh
set -euo pipefail
sha256sum -c SHA256SUMS
python3 -B ../../tools/verify-inputs-v1.py . >/dev/null
timeout 12s python3 -B role_gcd.py ..
~~~

The exact replay gives constant gcd in all five tested factor fields. There is no remaining proper-active terminal role in this chart. Compare the run to `role_gcd.expected.txt`.
