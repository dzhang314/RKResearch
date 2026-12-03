# Common seventh-degree factor of the fourth diffuse double pole

Keep the real restored three-copy fold and actual original fourth
pole \(J_0(v)=S_0(v)=0\) of the
[projective discriminant proof](../dirk14-three-copy-diffuse-projective-double-pole-cap/README.md).
Here the preanchor four earlier physical labels are \(0,1,r,u\),
all distinct and live, and \(v\) is separated. Keep the original
third and fourth leading pivots \(a_2,a_4\ne0\). Write
\(t=G_r/w_r,\ k=G_u/w_u\).
This leaf treats the chart
\[
                     V_7\prod_{j=1}^3(r^j-6t)\ne0 ,
\]
where \(V_7\) is the degree-seven denominator factor already defined
in the projective proof. We do **not** require its other factor
\(R_9\) to be nonzero, or that the conjugate third height is live.

Let \(J=J_0(v)/v^3,\ S=kS_0(v)/v\), and
\(D=k\delta/v\), the finite signed discriminant expression of
the projective proof. Denote by \(C_7\) the degree-seven common
irreducible factor of the two quadratic-algebra norm numerators of
\(J,S\). It is unique and fixed by the exact normalized factor
extraction in this leaf. **If \(C_7=0\), then \(\delta=0\) on
the actual root**, so the cited projective obstruction applies
regardless of the actual fourth weight. This is one pole factor
case, not an exclusion of every double pole.

## Orienting the two actual zeros

The normalized coefficients of \(J,S,D\) in \(1,k\) have only
already live original denominator factors on this chart. In
particular using \(kS_0(v)/v\) removes the possible false pole when
the conjugate third height is zero. Let \(J_0^*,J_1^*\),
\(S_0^*,S_1^*\), \(D_0^*,D_1^*\) be the two ordinary polynomial
coefficients after taking one common denominator separately for
each element. These stars refer to cleared coefficient pairs, not
to a conjugation of a physical stage. The executable verifies
\[
 C_7\mid J_0^*D_1^*-J_1^*D_0^*,\qquad
 C_7\mid S_0^*D_1^*-S_1^*D_0^* .
\]
If either primitive coefficient pair is nonzero at the actual
\(r,t,u\), its linear coefficient must be nonzero, because the actual
pair kills \((1,k)\). The corresponding cross equation forces
\(D_0^*+kD_1^*=0\) in the **same physical orientation**. A
vanishing norm on the other root is not used in this argument.

## Both pairs zero: exact residual check

In the remaining rank-zero case all four \(J_i^*,S_i^*\)
vanish. The gcd of their four \(u\)-resultants with \(C_7\)
has, apart from already nonzero \(r^j-6t\), only the factors
\[
\begin{split}
 T&=r^4+18r^3t-48r^2t+18rt+36t^2,\\
 U&=r^4+54r^3t-120r^2t+54rt+36t^2 .
\end{split}
\]
The \(t\)-resultants of \(U,C_7\) and \(U,J_0^*\) have no common
zero except the excluded \(r=0,1\) or \(u=0\). This excludes \(U\).

With \(T=0=C_7\), the \(t\)-resultant forces
\(r(u-2)=2u^2/3-u\) after excluding \(r=0,1\). The equation
itself excludes \(u=2\), so this is an exact substitution for \(r\).
After it, the two \(t\)-polynomials have the common linear factor
\[
                        L=t(u-2)^3+u^4/27-u^3/18 .
\]
A multivariate gcd alone does not prove all simultaneous
zeros are on \(L=0\). The resultant of the two quotients by
that gcd has only the additional possible real zeros
\(u=0,1,2,3/2,3\): the remaining factor \(u^2-3u+3\)
has negative discriminant. The first three are already
excluded, \(u=3/2\) implies \(r=0\), and \(u=3\) implies
\(r=u\). Hence \(L=0\) in scope. Both cleared coefficients
\(D_0^*,D_1^*\) are divisible by \(L\) after the same
substitution. Hence \(D=0\) also in this rank-zero case.

The real fourth physical row is therefore in the already
verified live/erased zero-discriminant dispatcher. The separate
norm intersection where \(C_7\ne0\) is not addressed here.

## Exact replay

The projective leaf is published at `c1a49f5b`, and
the executable pins the generic fourth source at `b6ff1791`.
All operations are exact rational FLINT arithmetic.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python -B replay.py | diff -u expected.txt -
