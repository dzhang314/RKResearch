# Exclusion of the fixed eight-weight left Gauss–Radau grid

**Theorem.** In the normalized real width-twenty DIRK14 seven-pair chart with ranks \((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\), eight ordinary nonzero weights, and a weighted literal origin, the parameter \(\theta\) of the [ordinary weighted hull](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-parametric-chronology/README.md) is not zero. Thus the ordinary grid of an actual tableau in this chart cannot be the eight-node left Gauss–Radau grid. No fixed terminal row, all-seven-debut assumption or chronology-exception condition is used.

For \(\theta=0\) the full weighted grid consists of zero and the seven roots of \(J_7=(L_8+L_7)/(2x)\), where \(L_j\) is shifted Legendre normalized by \(L_j(1)=1\). This is the left Gauss–Radau grid: \(J_7\) is orthogonal to all polynomials through degree six against \(x\,dx\) on \([0,1]\). Dividing a degree-fourteen test by \(xJ_7\) proves that the interpolatory quadrature is exact through degree fourteen. This quadrature fact by itself neither establishes nor refutes the existence of the required tableau.

## 1. Every five-root role can be put at one residue representative

At \(29\) the polynomial \(J_7=(-8)+252x-2520x^2+11550x^3-27720x^4+36036x^5-24024x^6+6435x^7\) remains irreducible. Modulo \(37\), its squarefree factor degrees are \(1,1,2,3\), with monic factors
\[
 x+16,\qquad x+17,\qquad x^2+24x+15,\qquad x^3+33x^2+13x+20 .
\]
Leading coefficients are units. The first check implies irreducibility over \(\mathbb Q\), so the Galois group of the splitting field is transitive on the seven roots. The second check gives a Frobenius permutation of cycle type \((1,1,2,3)\), whose cube is a transposition. Transitivity in prime degree implies primitivity: a block size divides seven. Draw the graph with one vertex per root and edges the supports of all conjugates of this transposition. Its connected components are blocks for the group; an edge and primitivity make the graph connected. Transpositions along the edges of a connected graph generate the full symmetric group, so the splitting-field group is \(S_7\).

The hull splits simply modulo \(77569\), with roots
\[
                1183,\ 3060,\ 5614,\ 14945,\ 34802,\ 41996,\ 58713 .
\tag{1}
\]
Take a place above \(77569\) on the splitting field. The roots are integral and their reductions give all seven distinct nodes of (1), since the full monic hull has simple reduction. For any ordered five distinct characteristic-zero roots there is a permutation sending them, in the stated order, to the five roots reducing to the first five entries of (1). Since the group is \(S_7\), precompose the place by a splitting-field automorphism with this permutation. The resulting place sends that actual ordered role tuple to the chosen residue representative. Extend the place to the field containing the head and diagonal data, by first using a Gauss valuation on a transcendence basis if needed and then extending algebraically. No part of this step permutes the physical real tableau or its order; it chooses where to reduce its equations.

Here are the required role orbits. In the early-dead case the labels are the live \(a\), the dead \(t\), the other live \(u\), then the true fourth and fifth debuts \(d,e\). The early-dead equations only use the named roles and the pre-fourth constraints, and do not require a specific position of the dead row within the first three. In the all-live case use the first three labels in chronological order, followed by \(d,e\). These are each ordered injections of five labels into seven, hence single orbits under \(S_7\). The fixed-completion cases attach \(r\in\{0,a_1,a_2,a_3\}\); zero is fixed, and the three other choices must be checked on the chosen role tuple, which the replay does. A completion at \(d\) is impossible in the \(L=1\) equations. The variable masked clock is eliminated before reduction, so it supplies no additional node role. The two omitted roots influence none of these equations: the fifth scalar probes use just zero and the five selected roots; the marked interpolants use the same nodes; the fixed grade-eight profile is \(v_r=rJ_6(r)\), with no omitted-node denominator. The latter formula is earned from the true ordinary quadrature before reduction. Thus there is no untested restriction on the images of the two omitted roots.

## 2. Exact exclusion at the chosen place

The [finite-spectrum proof](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-finite-parameter-spectrum/README.md) derived the necessary characteristic-zero equations for exactly this rank and mask chart. Use those equations at \(\theta=0\). All finite tests in this proof are of those polynomial identities, not an assumed reduction of subspace ranks or of a real tableau.

At the place of (1), every node denominator and every fixed primitive denominator used in the proof is a unit, and each \(rJ_6(r)\) is nonzero. The exact checks for the common five-root role are:

* **One dead head among the first three:** the fourth cubic has its full degree, so the normalized live-head ratio is integral. The fourth cubic and the two scalar fifth probes' affine eliminant are coprime at the residue place. This uses no test on the fifth head or on possible pre-fifth completions.
* **Three live heads:** divide the first four heads by a least-valuation first-three entry. The original monic fourth quadratic makes the fourth head integral. The two original scalar fifth probes exclude the nonintegral fourth diagonal at its pole triple and exclude the residue \(L=I=0\) by the coprime quadratic test. The normalized \(L=1\) heads are therefore integral.
* **Regular three-live cases:** for each of the four fixed unmasked completions the line test is coprime. With no completion the fourth, scalar and marked eliminants generate the unit ideal. With a masked completion the scalar, mark, feedback and masked-diagonal eliminants from the finite-spectrum proof generate the unit ideal as well. The masked calculation eliminates the free clock and fifth head polynomially, so it assumes integrality of neither.

These checks cover all characteristic-zero branches. In particular the common residue image can be arranged for the actual role regardless of which branch occurs. The contradiction proves the theorem. It uses neither the value of an origin weight in residue nor the separate comparison polynomial \(\Pi\).

## 3. Exact congruence consequence (not a neighborhood claim)

For a rational \(\theta\) integral at \(29,37,77569\), suppose it reduces to zero at all three primes. The reductions of \(W_\theta=J_7+\theta J_6\) are then exactly the three reductions in this proof. The first two again give \(S_7\) over \(\mathbb Q\), and the third gives the identical split-place arithmetic exclusion; the characteristic-zero equations still have the same scope. Such a rational parameter is impossible in the same actual chart. In terms of reduced numerator and denominator, this is the exact condition that the numerator be divisible by all three primes and the denominator be prime to them. It asserts nothing about a real interval around zero or about unconstrained neighboring values.

## Replay

The new replay pins the existing engines, substitutes the exact root polynomial and \(v\)-line, and checks only the single role representative justified by the Galois action. It checks the two small-prime factor patterns by direct factorization or by finite polynomial powers and explicit factors. For the RK equations it uses the already separate coefficient/GCD/Gröbner and interpolation/quotient/Macaulay procedures in the two modes. The masked adapter is assembled and content-checked against its pinned upstream source before the role substitution. This is a written specialized exclusion with exact modular arithmetic, not Lean-native and not an unrestricted DIRK14 stage-bound increase.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
