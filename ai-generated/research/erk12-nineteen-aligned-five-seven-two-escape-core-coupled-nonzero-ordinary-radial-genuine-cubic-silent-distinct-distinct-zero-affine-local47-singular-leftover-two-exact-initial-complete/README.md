# Exact order-28 initial forms exclude both leftover-root residues \(r\equiv2\)

**Theorem.** In the paid regular zero-affine real nineteen-stage \(F\) chart of the [exact resultant proof](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree/README.md), no actual point with integral coefficients \(t,r\) at a place over 47 has \((\bar t,\bar r)=(33,2)\) or \((38,2)\). The original characteristic-zero guard is \(r\ne2\); no assumption of boundedness of the leftover-root quotient \(\kappa\) is made. This is a conditional residue exclusion, not a change to the unrestricted real ERK12 interval **19–20**. Written exact proof with finite arithmetic replay, not native Lean.

The computation uses just the exact necessary equations \(F(t,r)=0\), vanishing of all maximal minors of the common integer four-by-three matrix \(M(t,r)\), and the stated place and residue assumptions. The original true paid zero-affine identity, coprime physical profile, harmonic-cubic parameter and regular input conditions of the pinned resultant proof are what make these necessary equations available for the tableau. We do not infer them for an unpaid tableau, or from a rank condition merely seen in residue.

## 1. Find the first nonzero class directly in the physical coordinates

Use the monic polynomial and exact root difference
\begin{equation}
 q(t)\coloneqq(528t^4-528t^3+180t^2-24t+1)/528,\qquad
 s\coloneqq r-2 .
\end{equation}
Both \(q(t)\) and \(s\) reduce to zero at the two proposed residues. The actual \(s\ne0\), since the chart excludes the actual leftover \(r=2\). The ratio \(q/s\) is the relevant physical scale: \(H_0(2)=-80t\cdot528q(t)\) and \(f(r)=r^2(2-r)\) in the original marker parametrization, so
\[
 \kappa=\frac{80t\cdot528}{3Ar^2}\frac{q(t)}{s}
       -\frac{H_0(r)-H_0(2)}{3Ar^2(r-2)} .
\]
The second term uses a polynomial divided difference and a unit \(3Ar^2\) at these residues. In particular the chart where \(q/s\) has a pole is not silently replaced by one with a bounded \(\kappa\).

Take the fixed primitive integer polynomial \(F\) and the common primitive integer matrix \(M\) of the [original exact normalization](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-late-product-pencil-discs/README.md). For each of the thirteen polynomials \(B(t,r)=\sum_{i,k}b_{ik}t^i r^k\), expand once in the actual \(s\) and write each coefficient as a power of \(q\) times a polynomial:
\begin{equation}
 B(t,2+s)=\sum_j B_j(t)s^j,\qquad
 B_j(t)=\sum_i\sum_{k\ge j} b_{ik}\binom{k}{j}2^{k-j}t^i
       =q(t)^{e_j}h_j(t)
\end{equation}
for the nonzero \(B_j\), with \(h_j\bmod q\ne0\). The replay reconstructs the original coefficients by applying the reverse shift, and the binomial expansion is exact. Successive monic divisions in \(t\) compute the exact factorizations \(B_j=q^{e_j}h_j\) and record the first nonzero remainder. The start is integer and the coefficients of the monic \(q\) have denominators prime to 47, so all quotients and remainders in this computation have coefficients integral at 47.

For \(F\) and **each** entry of \(M\), the first weight \(e_j+j\) is exactly 28. In \(F\) the first-class monomials are \(q^i s^{28-i}\) for \(0\le i\le28\); in each entry of \(M\) they are those for \(2\le i\le28\). In particular **every** degree smaller than 28 vanishes in characteristic zero in this exact expansion. This conclusion is not obtained by observing several zero residue jets or assuming the unproved higher-order terms vanish. In reduction after leaving the center, the coefficient of a first-class monomial is the corresponding \(h_j\bmod q\) evaluated at \(\bar t\). The test uses only this first nonzero exact class, with no successive residue-digit enumeration.

## 2. Separate the finite and pole directions at any extending place

Normalize \(v(47)=1\), also in ramified extensions. If \(v(s)\le v(q(t))\) (including a possible exact zero \(q(t)\)), divide the exact polynomials by \(s^{28}\). Each normalized term is integral: after replacing \(q\) by \(zs\) with \(z=q(t)/s\) integral, the term with weight \(d\) is a product of integral coefficients, \(z^{e_j}\) and \(s^{d-28}\). Terms of higher weight reduce to zero. The residue is therefore the computed first class specialized at \((\bar z,1)\). The same scalar division on all entries of \(M\) preserves the exact vanishing of its maximal minors.

In this finite chart, at each proposed \(\bar t\), the monic gcd of the four maximal minors of the residue leading matrix is \(z^6\). Meanwhile the first-class scalar polynomial from \(F\) at \(z=0\) is \(11\) for \(\bar t=33\) and \(44\) for \(\bar t=38\). The joint gcd is \(1\), so the required simultaneous vanishing is impossible over *every* residue extension, including the zero slope.

If \(v(q(t))<v(s)\), divide by \(q(t)^{28}\) instead. Now \(s/q(t)\) has zero residue. The residue of the normalized \(F\) is its computed top \(q^{28}\) coefficient, \(22\) or \(33\), both nonzero. The normalized \(M\) also independently has residue rank three at this direction. This rules out the pole chart with no bounded-\(\kappa\) premise.

Together these two cases exhaust the actual valued points at the two proposed residues. No root other than the already unpaid exact \(r=2\) was removed from the physical chart.

The replay computes the first exact ideal class once, with a 120-second resource cap.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    timeout 120 python -B replay.py | diff -u replay.expected.txt -
