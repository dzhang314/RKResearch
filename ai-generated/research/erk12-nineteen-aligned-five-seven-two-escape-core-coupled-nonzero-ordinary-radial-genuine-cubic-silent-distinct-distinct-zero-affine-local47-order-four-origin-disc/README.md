# Fourth-order rank exclusion of the \((5,0)\) zero-affine residue disc

**Theorem.** In the [paid zero-affine regular nineteen-stage chart](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree/README.md), no actual real point has \(t\equiv5,\ r\equiv0\) in the same place over 47. This proof uses a finite polynomial jet of order four, not a rank-one approximation or a formal lift presumed to be an actual tableau. It neither covers the thin \((3,14)\) disc nor changes the unrestricted real ERK12 interval, **19–20**. Written exact proof with arithmetic replay, not native Lean.

Use the parent's primitive integer \(F\) and common primitive \(4\times3\) matrix \(M\) after removal of its common polynomial factor. At an actual point \(F=0\) and \(M\) has rank exactly two. The lower rank inequality follows from invertible quintic multiplication and loss of at most one independent direction on deleting the constant coefficient; the actual zero-affine quadratic kernel gives the reverse inequality. The residue \(r\)-leader of \(F\) is a unit (32), so \(r\) is integral once \(t\) is integral in this place.

## 1. Exact quartic coefficients for a finite jet

The replay checks that the polynomial
\[
             5808T^4-4224T^3+960T^2-72T+1
\]
is irreducible over \(\mathbb Q\), divides \(F(T,0)\) exactly, and has a simple root at \(T=5\) modulo 47. Choose its Hensel lift \(a\) in \(\mathbb Z_{47}\) and identify the abstract quartic field with its image under this embedding. The derivative \(F_t(a,0)\) is a unit with residue 17. Work exactly over the quartic field to compute
\begin{equation}
                 \tau(R)\coloneqq a+c_1 R+c_2 R^2+c_3 R^3+c_4 R^4 .
\end{equation}
Here \(c_j\) is found by cancelling the \(R^j\)-coefficient of \(F(\tau(R),R)\): after the earlier coefficients have been chosen, adding \(c_jR^j\) changes that coefficient by \(F_t(a,0)c_j\). The replay prints all four exact coefficient representatives of \(c_j\) in the quartic field. These coefficients are integral at the chosen place by the unit derivative and induction in the recurrence; the independent coefficient reductions are \(11,9,35,15\).

The exact substitutions in the quartic field check the polynomial divisibilities
\[
             F(\tau(R),R)\equiv0\pmod{R^5},\qquad
             M(\tau(R),R)\equiv R^4 M_4\pmod{R^5}.
\]
In particular each of the twelve matrix coefficients in orders zero through three vanishes in characteristic zero. The four maximal minors of \(\overline{M_4}\), in increasing row-triple order, are \(12,19,15,5\), so its rank is three.

## 2. Apply the jet to any actual point of the disc

Put an actual projected pair and the auxiliary point in a common valued algebraic closure of \(\mathbb Q_{47}\). At an actual point in this disc, \(t\) and \(\tau(r)\) both reduce to \(5\), and \(r\) reduces to zero. The polynomial divided difference gives
\[
 0=F(t,r)=F(\tau(r),r)
       +(t-\tau(r))\widetilde F_t(t,\tau(r),r).
\]
Its last factor is a unit, reducing to 17. The exact divisibility just proved therefore puts \(t-\tau(r)\) in \(r^5\) times the valuation ring. Applying the polynomial divided difference entrywise to \(M\) shows that \(M(t,r)-M(\tau(r),r)\) is likewise in \(r^5\) times the integral matrix ring. There is no use of an infinite-series convergence assertion.

If \(r\ne0\), it follows that \(M(t,r)/r^4\) reduces to \(\overline{M_4}\), giving rank three. If \(r=0\), the same identity for \(F\) forces \(t=a\), and \(M(a,0)=0\). Both contradict the true rank two, including in ramified extensions.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
