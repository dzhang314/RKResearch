# Local narrowing of nonintegral \(r\) in the paid zero-affine chart at 47

**Theorem.** In the [paid zero-affine regular nineteen-stage chart](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree/README.md), let \(v\) be a place over 47 normalized by \(v(47)=1\), also when ramified. If a real point in this chart has \(v(r)<0\), then it necessarily has
\[
     v(t)=1,\qquad v(r)=-1,\qquad
     \overline{t/47}=14,\quad \overline{47r}=33 .
\]
The other projective residue disc, \(t\equiv30\), is impossible. The surviving pair has not been proved to lift or to be realizable; this is not a nonintegral-\(r\) exclusion for the whole chart. The unrestricted real ERK12 interval remains **19–20**. Written exact proof with arithmetic replay, not native Lean.

## 1. Projectivize without assuming \(r\) integral

Work with the primitive integer \(F\) and common integral matrix \(M\) after removal of the exact common entry factor. True rank is exactly two as in the parent. Its resultant lemma gives \(t\) integral at every place over 47 on this paid chart, independently of \(r\)-integrality, and the original chart has \(t\ne0\). For nonintegral \(r\) put \(w=1/r\), which is defined, nonzero, integral and has positive valuation. Use the reciprocal polynomials
\begin{equation}
  F^\vee(t,w)\coloneqq w^{36}F(t,1/w),\qquad
  M^\vee(t,w)\coloneqq w^{33}M(t,1/w).
\end{equation}
Their entries are integral polynomials: the \(r\)-degree is 36 for \(F\) and at most 33 for every entry of \(M\). For a true point \(F^\vee=0\) and \(M^\vee\) has exactly the same rank as \(M\), since the latter is multiplied by the nonzero scalar \(w^{33}\).

Let \(L_F\) be the \(r^{36}\)-coefficient of \(F\). The parent computes that the gcd of the first two reduced resultants and \(\overline{L_F}\) has degree three. Its precise roots can be checked without rerunning the large resultants. The replay verifies \(t^2\mid\overline{L_F}\) and \(t^2\mid\overline{L_{G_i}}\) for the \(r^{99}\)-coefficients of the first two primitive minors \(G_i\). Thus the reciprocal polynomials of \(F,G_i\) both have the factor \(w\) modulo \(t^2\), making their Sylvester determinant zero modulo \(t^2\). Reversing both polynomials at their fixed degrees preserves the resultant up to sign, also over this quotient ring. At \(t=30\), the replay verifies \(\overline{L_F}(30)=0\) and that the original specialized \(F,G_i\) share a finite root for each of the first two minors, so \(t-30\) divides each reduced resultant. With the degree-three gcd this proves that its monic form is \(t^2(t-30)\).

An actual nonintegral-\(r\) point has \(\bar w=0\), hence its \(t\)-residue is a root of this gcd. At \((\bar t,\bar w)=(30,0)\) the four maximal minors of \(M^\vee\) reduce to \(4,35,4,5\). Integral reduction cannot increase rank from two to three, excluding this disc. Only \((0,0)\) remains.

## 2. The finite exact jet in the \((0,0)\) disc

The replay certifies that the octic
\[
 384W^8+2112W^7+5600W^6+10064W^5+13076W^4+
       11824W^3+8107W^2+3078W+235
\]
is irreducible, divides \(F^\vee(0,W)\) exactly, and has the simple root \(W=0\bmod47\). Choose its lift \(a\) in \(\mathbb Z_{47}\). The partial derivative \(F^\vee_w(0,a)\) is a unit with residue 26. In the exact octic field, cancel the coefficients through order two to find
\begin{equation}
                  \tau(T)\coloneqq a+c_1T+c_2T^2 .
\end{equation}
The recurrence uses the unit \(F^\vee_w(0,a)\), so the coefficients are integral at this place. The replay verifies \(F^\vee(T,\tau(T))\) is divisible by \(T^3\) exactly. The valuation and first unit digit pairs for \(a,c_1,c_2\) are \((1,10),(1,15),(0,27)\).

For any actual point reducing to \((0,0)\), in a common valued algebraic closure the polynomial divided difference in \(w\) between \(w\) and \(\tau(t)\) is a unit. Hence \(F^\vee(t,w)=0\) forces \(w-\tau(t)\) to be divisible by \(t^3\) in the valuation ring. The corresponding polynomial difference of \(M^\vee\) has integral coefficients in this evaluation and is divisible by \(t^3\) as well. If \(E_j\) denotes the coefficient of \(T^j\) in \(M^\vee(T,\tau(T))\), the exact finite jet therefore gives
\[
          M^\vee(t,w)=E_0+E_1t+E_2t^2+t^3N
\]
with integral \(N\). This last integrality follows from the exact polynomial remainder and unit divided difference, not from presuming convergence or a formal solution beyond degree two.

The minimum valuations of the entries of \(E_0,E_1,E_2\) are \(2,1,0\), respectively, and the reduction of each after dividing by its minimum power of 47 has rank three. These valuations and resulting matrices are checked by enough local digits of the exact octic coefficients. Since \(t\ne0\), the valuation comparison is exhaustive: for \(0<v(t)<1\), the quadratic term uniquely dominates; for \(v(t)>1\), the constant term uniquely dominates. The scaled matrix would reduce to rank three in either case, a contradiction. This comparison does not assume that \(v(t)\) is an integer.

At \(v(t)=1\) put \(z=t/47\). The reduction of \(M^\vee/47^2\) is the matrix polynomial with coefficients the normalized reductions of \(E_0,E_1,E_2\). The replay gives its four maximal-minor gcd exactly as \((z+33)^6\). Thus rank two requires \(\bar z=14\). Moreover \(w\equiv a\pmod{47^2}\): the two remaining jet terms and the remainder are all divisible by \(47^2\) in the valuation ring. Therefore \(v(w)=1\) and \(\overline{w/47}=10\), giving \(v(r)=-1\) and \(\overline{47r}=10^{-1}=33\). No full-rank result at that surviving residue is asserted.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
