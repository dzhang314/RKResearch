# The one-exterior dead-second chart is impossible

In the normalized real width-twenty DIRK14 seven-pair chart with ranks \((12,15,19,20)\), eight ordinary nonzero weights, a weighted literal first class and one weighted exterior singleton, the second proper retained debut cannot be head-dead. Both possible first-live placements, physical stages \(5,6\), are covered by one quadratic-mask comparison. The dead-third chart and the unrestricted stage bound are unchanged.

## 1. Two genuine tap rows on the physical ghosts

By the [dead-prefix theorem](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-dead-prefix/README.md), the dead second proper row is the actual weighted row \(8\), with proper clock \(r\ne0\). The only non-ghost raws before it are the literal origin and the first proper live row, at clock \(a\ne0,r\). All five exterior ghosts occur in this prefix. Its actual tap row on those five axes is \(\kappa\alpha\) with \(\kappa\ne0\), where \(U=F_6^0=\ker_K\alpha\). The nonzero coefficient and the exceptional diagonal-zero fact for row \(8\) are not obtained by a projected triangular array: the former comes from \(AU\subset F_7\) and the actual endpoint scalar primitive test at the weighted row. Every \(F_7\) value there is zero because the row is physically weighted.

By the [invariant-cubic exclusion](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-dead-second-invariant-third/README.md), all five \(\alpha\) coefficients are nonzero and the five ghost clocks are distinct. The [dead-second tail theorem](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-dead-second-tail/README.md) places the ghost at stage \(7\) at the same clock \(r\), using the actual order-seven prefix adjoint equations. The [physical first-live placement](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-dead-second-low-clock/README.md#1-physical-prefix-and-real-affine-identities) is stage \(5\) or \(6\). Thus the ghost at stage \(7\) is physically later than this live row in either case.

At the live row, \(AF_4\subset F_5\) vanishes because \(F_5\) is supported on the five exterior ghost axes. The actual \(F_4\) on those axes is \(\ker(\alpha,\alpha C,\alpha C^2)\), by the noninvariant flag. Thus the live row's tap on these axes is a polynomial \(q\) of degree at most two multiplying \(\alpha\). Its entry at stage \(7\) is zero by lower triangularity, and \(\alpha_7\ne0\). Since that ghost has clock \(r\), we have
\[
                          q(x)=(x-r)(\mu+\lambda x)
\]
for scalars \(\mu,\lambda\). No second root of \(q\) is required; this uses exactly the same information in both first-live placements. Indeed \(q\) is not the zero polynomial: otherwise the live row would read only clocks \(0,a\), contradicting its true degree-two primitive at \(a\) for \(x(x-a)\), which is \(-a^3/6\ne0\).

## 2. Two row-moment sources are incompatible

For \(P=x(x-a)x^j\), \(j=0,1,2\), use the actual live row's \(C(5)\) condition: it applies to \(\deg P\le4\) because all pure discrepancies of grades at most five vanish at a non-ghost row. The scalar input is zero at \(0,a\), so only the earned ghost taps contribute, even if the live row has nonzero diagonal. For the degree-at-most-six input \(qP\), use the actual weighted row-eight scalar primitive, since all \(F_7\) values vanish there. This input is zero at \(0,a,r\). In particular it sees no own diagonal. The two row equalities give
\[
              \kappa\mathcal JP(a)=\mathcal J(qP)(r),
                 \qquad \mathcal JP(t)=\int_0^t P(x)\,dx .
\]
Changing time units by the nonzero \(r\) preserves all these exact statements, even for \(r<0\). Write \(z=a/r\), with \(z\ne0\). In these units the normalized quadratic has the factor \(x-1\), and its other factor is affine. Define
\[
 \begin{aligned}
 L_j&=-z^{j+3}/((j+2)(j+3)),\\
 N_j&=-1/((j+3)(j+4))+z/((j+2)(j+3)).
 \end{aligned}
\]
These are respectively the exact integrals of \(x(x-z)x^j\) on \([0,z]\) and \(x(x-z)(x-1)x^j\) on \([0,1]\). Thus the column \((L_j)_{j=0}^2\) lies in the span of the two columns \((N_j)_{j=0}^2,(N_{j+1})_{j=0}^2\). This implication does not divide by any individual integral or impose an order on the numerical clocks.

The exact determinant, checked by expansion in the replay, is
\[
 \det[L_j,N_j,N_{j+1}]_{j=0}^2
    =-\frac{z^3}{1512000}
      \left[20(1-z)^2(1-2z)^2+z^2(4-5z)^2\right].
\]
The bracket is strictly positive on the reals: the first term can vanish only at \(1,1/2\), and the second only at \(0,4/5\). Since \(z\ne0\), the determinant is nonzero, a contradiction. This contradiction closes both live placements. It uses no explicit-output assumption at the first live row and no additional residue computation.

## Replay

The short replay checks the determinant identity by exact rational polynomial expansion. It does not rerun the parent finite-field sweeps.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
~~~
