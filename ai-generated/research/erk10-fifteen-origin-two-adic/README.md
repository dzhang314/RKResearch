# Two-adic exclusions for the moving origin-root outer gate

Consider the [moving origin-root chart](../erk10-fifteen-moving-outer/README.md)
of the order-ten, fifteen-stage construction with reverse sites
\((0,a,b,c,c,d,e,f,g,h,R)\). This note concerns its outer equations only.
It is **not** a nonexistence result for unrestricted rational ERK methods,
or for the separate non-origin affine-cofactor chart.

In this chart \(c\ne0\). If a rational outer split exists, then
\[
 v_2(c)\ne2,\qquad v_2(c)\le3 .
\]
If \(v_2(c)=3\), its terminal reverse site \(R\) is \(2\)-integral.
These necessities apply over \(\mathbb Q_2\) itself, with all other
coordinates allowed in \(\mathbb Q_2\). The selected
[width-fifteen \(\mathbb Q_3\) tableau](../erk10-fifteen-q3/README.md)
has \(c=4/3\), so its entire fixed-\(c\) origin-root section is
excluded over \(\mathbb Q_2\) and hence over \(\mathbb Q\).
This does not affect the \(\mathbb Q_3\) construction.

## Actual quadratic gate in \(f\)

As in the moving calculation, the three mixed moment forms on the
coefficients of the outer cubic
\(U(Y)=(Y-g)(Y-h)(Y-R)\) have signed maximal
minors \(\mathbf m(c,f)\). Multiply them all by the same fixed
integer \(160030080000\), giving integral polynomials \(m_j(c,f)\) of
bidegree at most \((8,2)\). Let
\[
 K(c,R,f)=\sum_{j=0}^3 m_j(c,f)R^j
         =K_0(c,R)+K_1(c,R)f+K_2(c,R)f^2 .
\]
An actual solution requires \(K=0\): if the moment matrix has
rank three, its nonzero signed-minor vector spans the coefficient
kernel of \(U\) and \(U(R)=0\). If its rank drops, every maximal
minor vanishes and the same necessary identity still holds.
No reconstruction pivot, denominator in \(R\), or nonzero
\(K_2\) is needed for this necessity.

Consequently the exact \((16,6)\) discriminant
\[
 \Delta(c,R)=K_1^2-4K_0K_2
\]
must be a square, since
\(\Delta=(2K_2f+K_1)^2\) when \(K=0\). The test genuinely
precedes splitting the residual quadratic for \(g,h\).
In particular no claim that this test alone constructs a tableau
is used. At the fixed section \(c=4/3\), \(K_2\) is a
projectively rootless cubic modulo \(7\), so \(K_2(R)\ne0\) for
every rational \(R\). There the transformation
\(f=(-K_1+4W)/(2K_2)\) is reversible with the primitive
fixed-section coefficients below.

## Fixed section and both projective charts

Remove the nonzero common rational scalar of \(K(4/3,R,f)\),
which squares out of the discriminant. The resulting \(K_0,K_1,K_2\)
have the following ascending coefficients in \(R\):
\[
\begin{pmatrix}
-201132&1194600&-2131656&1175400\\
-2139520&17160328&-37917848&24566280\\
-132561&-92238&1947198&-2087790
\end{pmatrix}.
\]
The discriminant is \(16P(R)\), where
\[
\begin{aligned}
 P(R)={}&279431049637-4554406781024R+28600367058824R^2\\
        &-88602057413920R^3+144244189321696R^4\\
        &-118122355523040R^5+38332379156400R^6 .
\end{aligned}
\]
The degree-six polynomial is squarefree, already modulo \(11\),
so \(W^2=P(R)\) is a genus-two model. There are **no**
rational points, including at infinity, by the following local
argument. If \(R\in\mathbb Z_2\), then \(P(R)\equiv5\bmod8\).
Otherwise write \(1/R=2u\) with \(u\in\mathbb Z_2\). For the binary
homogeneous form \(P_h\) of degree six, \(P_h(1,2u)\) differs from
\(P(R)\) by multiplication by a square. Its coefficients are
divisible by \(16\), and
\[
 P_h(1,2u)/16\equiv 3+4u+4u^6\equiv3 \pmod8.
\]
The second equality is the parity observation \(u^6\equiv u\bmod2\),
not a coefficientwise identity. It covers \(u=0\) at infinity.
The leading coefficient also has \(7\)-valuation one. A \(2\)-adic
unit square is \(1\bmod8\), so both projective charts fail. This
direct local obstruction avoids any assertion about Jacobian rank.

## Uniform \(2\)-adic coefficient classes

For the scaled integral **moving** minors define \(Q(c,R)=\Delta(c,R)/c^2\).
Exact polynomial division has zero remainder. No odd content is
discarded: the original discriminant has odd content \(3\), a
nonsquare modulo \(8\). Removal of the explicit nonzero square
\(c^2\) preserves the square condition.

Use \(R=v\in\mathbb Z_2\) in the affine chart. In the pole chart replace
\(Q(c,R)\) by \((2v)^6Q(c,1/(2v))\) for \(v\in\mathbb Z_2\), a polynomial
that is evaluated even at \(v=0\). The following exact power-of-two
divisibilities and residual units hold coefficientwise before the
evaluation of the units. All variable residues use \(t,v\in\mathbb Z_2\).

| \(c\) | \(R\) chart | Removed power | Unit modulo \(8\) |
|:---|:---|---:|---:|
| \(4+8t\) | affine | \(2^4\) | \(5\) |
| \(4+8t\) | pole | \(2^8\) | \(3\) |
| \(8+16t\) | pole | \(2^8\) | \(3\) |
| \(16+32t\) | affine | \(2^6\) | \(7\) |
| \(16+32t\) | pole | \(2^8\) | \(3\) |
| \(32t\), \(c\ne0\) | affine | \(2^6\) | \(3\) |
| \(32t\), \(c\ne0\) | pole | \(2^8\) | \(3\) |

The removed powers are all squares. The nonconstant residual
polynomials and all \(64\) pairs of residues are checked in the
replay. For example the affine row \(4+8t\) has residue
\(5+4t^2+4t\), and \(t^2+t\) is even. In the last two affine
classes the only nonconstant contribution modulo \(8\) is
\(4(v^6+v^4+v^3+v)\), again zero pointwise by parity.
Together the two last anchor classes cover every nonzero \(c\)
with \(v_2(c)\ge4\). Only the stated pole chart is excluded when
\(v_2(c)=3\); no omission of the affine case is intended.

## Replay and native scope

From this directory:

    python3 -B replay.py ../erk10-fifteen-moving-outer | diff -u exact.log -
    python3 -B replay.py ../erk10-fifteen-moving-outer --emit /tmp/ERK10OriginTwoAdic.lean
    lean /tmp/ERK10OriginTwoAdic.lean

The replay constructs the discriminants from the existing exact
moment-minor generator, checks the signed fixed model, and computes
each translated polynomial. The portable Lean file checks the
fixed discriminant coefficient equality, fixed unit residues,
and every listed integer coefficient divisibility and unit
residue for the actual moving discriminant data. The general
moment-to-square and \(2\)-adic transfer above are mathematical;
this packet does not claim a native Lean theorem over \(\mathbb Q_2\).
