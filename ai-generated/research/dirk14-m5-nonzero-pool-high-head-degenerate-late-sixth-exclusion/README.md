# Real DIRK14 late degenerate escape: no five-to-six head transition in the six-knot prefix

**Scope.** Assume the remaining real width-19 ordinary order-14
high-\(\gamma\) degenerate simultaneous local escape, with the
original full-\(E_{11}\) \(M_5\) gain, \((k,z)=(2,2)\),
saturated \(f_5=4\) and escaping \(f_4=2\), as in the
[paired-clean proof](../dirk14-m5-nonzero-pool-high-head-degenerate-paired-clean-exclusion/README.md).
Use the same actual reflected causal bank and let \(\alpha\)
be the first pooled-zero off-target of the four local classes.
Assume **exactly six** distinct nonzero ordinary-weighted
numerical clocks before \(\alpha\), **exactly six** distinct
head labels there (counting numeric 0), and only **five**
head labels before the clean at \(A\).
These hypotheses are impossible. In this six-knot branch with
one extra head, all six head labels must already precede the
actual other clean \(A\).
The prefix with both extra head labels (seven total), the
all-six-before-\(A\) case, seven or more nonzero weighted
clocks, and the all-four-live local branch remain separate.

## 1. The later sixth label is fixed before testing its histories

The six ordinary-weighted nonzero clocks consist of the two
fixed clocks \(\theta,A\), and four other headed clocks.
The compulsory head at \(\theta\) precedes \(A\).
Exactly one of reverse numeric 0 and \(A\) also carries a
head before \(\alpha\); call its numerical clock \(\xi\).
The missing sixth head at the earlier clean \(A\) therefore
has a first occurrence \(Z\) after that clean and before
\(\alpha\). Writing \(K_6=(y-Z)K_5\), §4 of the paired
proof gives \(D_{\rm late}(Z)=0\) for a fixed quadratic.
The exact nonzero values of that quadratic at \(0,A,\theta\)
exclude all special clocks for \(Z\). In particular
\(\theta,\xi\) both lie in \(K_5\).

Let \(P_0=D/[(y-\theta)(y-A)]\) and
\(\overline P=P_0/429\) monic.
The genuine constraints of §3 of the paired proof put the
four values \(K_6(\rho)\) at the four roots of \(\overline P\)
on one fixed line. Use the signed cofactors of the matrix
in its (6) to choose a generator; let \(U\in P_3\)
interpolate those four values.
Let \(B(y)\) be the linear interpolant of
\(U(\theta)/\overline P(\theta)\) and
\(U(\xi)/\overline P(\xi)\).
Then
\[
 T_3(y)=\frac{U(y)-\overline P(y)B(y)}
                         {(y-\theta)(y-\xi)}
\]
is polynomial of degree at most three. The true sextic
pencil, divided by its two fixed roots, is
\(\overline P+\lambda T_3\). Since the late label \(Z\)
is a genuine head, \(\overline P(Z)\ne0\).
Its zero in this pencil therefore gives the guarded value
\(\lambda=-\overline P(Z)/T_3(Z)\). The replay proves
this denominator coprime to the fixed quadratic as well.
The remaining three earlier moving labels are exactly the
roots of the monic cubic
\[
             R_3(y;Z)=
       \frac{\overline P(y)-(\overline P(Z)/T_3(Z))T_3(y)}{y-Z}.
                                                               \tag{1}
\]
This computation has not imputed a chronological position
to the sixth label beyond the paid assumption that it
comes after \(A\); it does not require \(Z\) to be numerically
larger than any earlier clock.

## 2. The first two proper weighted debuts cannot satisfy the exact ratio

The actual first two distinct nonzero ordinary-weighted
debut clocks \(x,y\) necessarily occur before the clean
at \(A\) (five headed labels have already occurred there,
at most one of which is numeric 0). Neither debut can
be \(Z\). Thus their choices are among the fixed
\(\theta,\xi\) and the roots of \(R_3\), dropping
\(\xi=0\) from the nonzero choices.
The literal first proper retained row is \(M\)-live,
so \(V_x=P(1-x)\ne0\).
The second has \(V_y=P(1-y)\) or is the actual \(\theta\)
clean with \(V_y=0\). In particular if \(\xi=A\)
is earlier, it is a head at the same numeric clock
as the later clean, not that clean itself.
The cubic scalar hull before the second debut has zero
input and only the constant \(M\)-error. Its exact ratio
from the [five-knot proof](../dirk14-m5-nonzero-pool-high-head-degenerate-four-five-exclusion/README.md)
requires either \(\theta=2x\) or
\[
          F(x,y)=x^3(2y-x)P_0(y)-y^3(2x-y)P_0(x)=0.            \tag{2}
\]
No nonzero scalar head ratio denominator is taken at a
clean row.

For every ordered pair of distinct proper \(D\)-roots
and each allowed \(\xi\), the exact replay rules out
all these alternatives at four split primes. In the
stdlib path, use the rank-two algebra
\(\mathbb F_p[Z]/(D_{\rm late})\) with monic quadratic
normalization, so both possible \(Z\) roots are covered
even if they are not in the residue base field.
Equation (1) has monic cubic \(R_3\) over this algebra.
The norms of one-moving-root tests are
multiplication determinants in its rank-six root
algebra, including both possible orders for fixed
versus moving heads and the fixed-clean half test.
For two distinct moving roots, adjoin \(y\) by the monic
quadratic divided difference of the cubic at the first
root \(x\). Its multiplication by \(u+v y\) has
relative determinant \(u(u-vD_1)+v^2D_0\), where
\(y^2+D_1 y+D_0=0\); this determinant is checked
in the existing rank-six algebra.
The independent FLINT path factors \(D_{\rm late}\)
and tests separately in \(\mathbb F_p\) and
\(\mathbb F_{p^2}\), comparing gcds and the same
divided-difference relation.
The fixed–fixed choices (if \(\xi=A\)) are covered
directly. The replay guards the two clocks' ordering
as ordered assignments, not as a sort by value.

All candidate polynomials are monic, and the checked
pivots remain units at the split places.
A real algebraic solution to the guarded equations
would specialize to a root in some residue extension;
the finite algebra units exclude it.
This is a contradiction for the stated chronological
slice only.

## Replay

```sh
bash replay.sh
lean -j1 M5HighHeadDegenerateLateSixth.lean
sha256sum -c SHA256SUMS
```

Input paths use colon-separated RK_M5_INPUT_ROOTS.
The Python certificate has independent stdlib and
optional FLINT finite-extension replays.
The stock module checks the cleared pencil pivot and
quadratic relative norm algebra. The chronological
grade payments are the mathematical argument above.
