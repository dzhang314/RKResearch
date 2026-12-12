# Six smooth affine discs at zero reduced scale

**Theorem.** In the [paid regular real nineteen-stage zero-affine \(F\) chart](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree/README.md), with the genuine whole-middle identity \(a_8H+c_8I=0\) and all its original guards, no true point has integral \(t,r\) reducing at a place over \(47\) to
\[
               (0,19),\ (0,28),\ (0,36),\ (0,42),\ (0,43),\ (0,45).
\]
These are affine cases with a nonunit evaluated \(r\)-leader of \(F\); no assumption of \(r\)-integrality is inferred from that leader. The singular cells \((0,2),(0,9)\), nonintegral \(r\), and extension-residue cases not listed are outside this statement. The unrestricted real ERK12 interval is still **19–20**. Written characteristic-zero proof with arithmetic replay, not native Lean.

Use the same primitive integer \(F\) and primitive \(4\times3\) matrix \(M\) as the [earlier finite-jet argument](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-order-four-origin-disc/README.md). On a true paid point, \(F=0\) and \(\operatorname{rank}M=2\): the exact zero-affine kernel and the invertible quintic multiplication argument of the parent apply before reducing the parameters. The common polynomial factor removed in that construction is nonzero under the original guards. None of the algebraic centres used below needs to be a true tableau.

## 1. Compute one finite implicit jet in each exact centre field

The replay factors \(F(0,R)\) over \(\mathbb Q\) and checks exact divisibility of this polynomial and every one of the twelve \(M(0,R)\) entries by the following irreducible factors. The listed reduced roots are simple in their factors.

| Factor | Nominated residues |
|---|---|
| \(38R^5+77R^4+11R^3-10R^2-28R-8\) | \(19,36\) |
| \(2R^2+R+2\) | \(28,42\) |
| \(R+4\) | \(43\) |
| \(R+2\) | \(45\) |

In each field choose the abstract root \(b\) of the listed factor. At any nominated place the derivative \(F_r(0,b)\) is a unit. Define the coefficients of
\begin{equation}
                    \sigma(T)\coloneqq b+d_1T+\cdots+d_n T^n
\end{equation}
by cancelling the coefficients of \(F(T,\sigma(T))\) successively in that exact field. At order \(i\) the new unknown \(d_i\) has coefficient \(F_r(0,b)\), so each coefficient is also integral at the selected place. The replay computes each finite jet in characteristic zero and checks
\[
 F(T,\sigma(T))\equiv0\pmod{T^{n+1}},\qquad
 M(T,\sigma(T))\equiv T^n M_n\pmod{T^{n+1}} .
\]
In particular all lower coefficients of the matrix vanish **exactly along the implicit curve**. We do not infer this from separate coordinate derivatives at the centre, which can be nonzero.

| \(\bar b\) | \(n\) | \(F_r(0,b)\) in residue | Reduced coefficients of \(\sigma\), starting with \(b\) | Maximal minors of \(\overline{M_n}\) |
|---:|---:|---:|---|---|
| 19 | 3 | 7 | \(19,16,42,21\) | \(24,34,24,34\) |
| 36 | 3 | 37 | \(36,25,12,1\) | \(8,27,8,27\) |
| 28 | 1 | 46 | \(28,30\) | \(44,31,44,31\) |
| 42 | 1 | 46 | \(42,25\) | \(45,5,45,5\) |
| 43 | 3 | 21 | \(43,0,1,41\) | \(27,16,11,19\) |
| 45 | 2 | 11 | \(45,14,35\) | \(6,32,6,32\) |

The two shared computations are made once each over the corresponding degree-five and degree-two fields, then reduced at the two indicated simple places, rather than treating the two congruences as unrelated integer substitutions.

## 2. Transport the finite identities to the physical point

Take a true site in any of the six discs. Hensel gives a lift \(b\) of its indicated simple factor root; put this centre and the true coefficient field in a common valued extension. Since \(t\) has positive valuation, both \(r\) and \(\sigma(t)\) reduce to \(\bar b\). The exact polynomial divided difference in \(r\) satisfies
\[
 0=F(t,r)=F(t,\sigma(t))+(r-\sigma(t))\widetilde F_r(t,r,\sigma(t)).
\]
The last factor is a unit, reducing to the tabulated derivative. Thus \(r-\sigma(t)\) belongs to \(t^{n+1}\) times the valuation ring, using the exact first congruence. Entrywise divided difference in \(M\) preserves this same bound. Since actual \(t\ne0\) by the chart, \(t^{-n}M(t,r)\) therefore reduces to the tabulated full-column-rank \(\overline{M_n}\). A unit maximal minor forces actual rank three, contradicting rank two. This uses only the local integral point in the given disc and remains valid for any ramification at its place.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    timeout 145s python -B replay.py | diff -u replay.expected.txt -
