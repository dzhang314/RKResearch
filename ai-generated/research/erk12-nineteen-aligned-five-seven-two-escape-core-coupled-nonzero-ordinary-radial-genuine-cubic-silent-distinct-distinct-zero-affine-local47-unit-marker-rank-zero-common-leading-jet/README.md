# The first common nonzero jet of an actual unit marker has rank two

**Proposition.** In the [paid actual zero-affine rank chart](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree/README.md) over a place above \(47\), assume unit \(t\), integral \(r\), and the [unit normalized marker remainder](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-nonzero-scale-marker-complement-and-reverse/README.md#1-integral-normalization-and-the-exact-complement). Let \(M\) be the evaluated **common** primitive integer four-by-three polynomial matrix, not a matrix of individually scaled minors. Put \(s=\min_{i,j}v(M_{ij})\), using \(v(0)=+\infty\). Then \(s\) is finite and
\[
 \operatorname{rank}_k\overline{\delta^{-1}M}=2
       \quad\text{for every actual nonzero }\delta\text{ with }v(\delta)=s,
 \qquad
 \min_{\text{all }2\times2\text{ minors }m} v(m)=2s .
\]
In particular \(\bar M=0\) guarantees \(s>0\), but an independently paid **first nonzero** common jet of rank one cannot come from this unit branch. This is a statement about actual valued matrices and common scaling, not a method for selecting a lift from a residue-zero matrix. No later clocks or midpoint normalization are assumed. Source only; unrestricted real ERK12 remains **19–20**.

## Proof

Let \(R\) be the integral primitive normalized remainder of the true \(H(Z/t)\) in the fixed monic quintic quotient. In the unit branch \(\bar R\) is invertible in that quotient. The true filled factor \(Z-2t\) is also a residue unit there: the inverse cubic's reduction is a fixed-marker unit and is divisible by that factor, so the filled residue cannot be a marker. The fixed inverse \(T_0^{-1}\) is integral with unit reduction. Thus multiplication by
\[
                       (Z-2t)R\,T_0^{-1}\pmod D
\]
is a residue isomorphism on the fixed five-dimensional algebra. Restrict to input \(\operatorname{span}\{1,Z,Z^2\}\) and project output modulo constants; this loses at most a one-dimensional kernel. The primitive division of the true inverse cubic by its filled factor supplies a nonzero reduced null vector, so the projected residue matrix \(\overline{M_R}\) has rank exactly two. This step holds even if either other clock is a pole or their residues coincide. It uses no assertion \(\bar H=\sigma\bar P\), no shallow or equal midpoint depth, no chosen literal marker residue, and no integral hypothesis on \(m,q\).

By the [exact common normalization and basis argument](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-finite-distinct-symmetric-reverse-gate/README.md#3-couple-to-the-original-common-integer-marker-matrix-without-an-evaluated-pivot), \(M=\lambda M_R\) for one actual nonzero scalar \(\lambda\); in particular the factor is the same in all four rows and three columns. \(M_R\) is integral and some entry is a unit, so \(s=v(\lambda)\). Then \(\delta^{-1}\lambda\) is a unit, and the reduced scaled matrices are unit multiples, proving rank two. The same rank proves that at least one two-by-two minor of \(M_R\) is a unit and all such minors are integral. Each exact minor of \(M\) is \(\lambda^2\) times the corresponding minor of \(M_R\), proving the claimed minimum \(2s\). This holds after any valid unimodular integral input and output basis changes, since they preserve both the primitive reduction and its rank; separately dividing individual rows can change the hypothesis.

In applications a proposed leading scale must be justified by an **actual common** divisibility of every entry and a unit in at least one normalized entry. If a computed reduction is still zero, it has not located \(s\), and neither this argument nor nonzero formal rank at another residue supplies that scale. Once it is paid, rank zero of the original residue is a route to the same projective kernel used by the finite distinct gate, using the common leading matrix in place of \(\bar M\). No such leading scale or residue outcome is provided here.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
