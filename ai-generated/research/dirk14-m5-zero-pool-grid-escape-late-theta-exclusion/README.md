# Real DIRK14 M5 unmatched grid escape: the late two-parameter reverse case is impossible

**Scope.** Work in the original real width-19 order-14
ordinary \(M_5\) full-\(E_{11}\) gain, \((k,z)=(2,2)\),
every numerical \(q\)-pool zero, \(f_5=4,\ f_4=2,\ F_4\ne U_f\),
actual \(M_4\ne U_r\), and a fixed-grid overlap in
either of the two genuine grade-nine escape geometries
of the [classification](../dirk14-m5-zero-pool-escaping-grid-escape-classification/README.md).
Use exactly its causal reverse numerical trace and ordinary
shear. Let \(\theta=1-\tau\) be the inverse overlap clock.
If \(\theta\) is not one of the first three proper retained
ordinary clocks, this case is impossible. The
[first-three proof](../dirk14-m5-zero-pool-grid-escape-early-theta-exclusion/README.md)
covers the complementary placements. No invariant \(F_4\),
nonzero-pool or other gain exclusion is asserted here.

We retain the **quadratic** correction from the actual
local axis. There is no use of \(N\ell\in M_5\), an
affine \(N'W\), or \(E_9=D_\infty\).

## 1. One actual local quadratic, and an affine coefficient profile

Use \(\pi,E,Q,\beta,W,Y\) and the true \(M_4,M_5,M_6,M_7^0\)
caps of the classification. There is one ordinary
active coordinate at each of the eight fixed knots.
The literal reverse origin is at zero with \(W_0=0\);
the ordinary inverse clock 1 is last. All signed
support is at the six proper fixed inverse knots
and 1. The first five proper ordinary coordinates
are \(W\)-live, and there is no signed-only \(W\)-live
row before the second proper ordinary receiver.
Write \(a=y_1,y_2,\ldots,y_6\) for the proper ordinary
knots in actual retained reverse order. Here
\(\theta\in\{y_4,y_5,y_6,1\}\).

Normalize \(B_1=\beta_a/W_a=1\), and make the
constant-\(W\) update from the actual \(a\) source
in §1 of the first-three proof. It is causal since
\(W\) is zero before that row. As in that proof,
the scalar residual for anchored \(p\) is
\(\mathcal R[p](y)=\sum_j p_j T_j(y)\).
For \(j=1,2,3\) the multipliers are
\(C_j-\theta^j(\sigma y+\eta y^2)\), with
\[
 C_1=0,\quad C_2=a^3/6+\theta(\theta-a)(\sigma a+\eta a^2),
 \quad
 C_3=aC_2+a^4/12+\theta^2(\theta-a)(\sigma a+\eta a^2).
\]
At degree four \(T_4\) is affine minus
\(\theta^4\eta y^2\); \(T_5\) is quadratic.
At degree six the true projected intrinsic
residual is from \(M_7^0\), since the literal
reverse first row is zero, and the quadratic
debit is absorbed in a genuine \(T_6\) of degree
at most three.

Extend the determinant-free scalar profile of the
first-three proof through degree six. Let
\(P_i=y\prod_{j=1}^i(y-y_j)\), \(B_i=\beta_i/W_i\)
for \(i\le5\).
For every monic \(y^mP_i\) of degree at most six,
the actual scalar input is zero through ordinary
receiver \(i\), so
\[
                 B_i Jp(y_i)+\mathcal R[p](y_i)=0.
 \tag{1}
\]
Besides the previously paid \(T_4,T_5\) samples,
solve \(T_6\) at the first four proper \(y_i\) by
their monic degree-six equations with coefficient one,
and finally \(B_5\) by the degree-six prefix at
\(y_5\). All \(B_i\) pivots are the nonzero fixed
\(JP_i(y_i)\); interpolation uses distinct known knots.
Thus all required coefficient arrays and \(B_i\)
are affine in the genuinely unrestricted \(\sigma,\eta\);
their coefficients lie in the fixed real splitting
field. No division depends on either parameter.

The two headed advances used below remain genuinely
quadratic: \(N'W\in WP_2\) and \(N'(YW)\in WP_2\)
before the constant update, and afterwards as well.
These bounds come from the exact true
\(m\in M_4,\ Ym\in M_5\) lifts of \(W,YW\), and the
discarded advance contained in \(WP_2\).
Thus \(N'((Y-a)W)\in WP_2\) too.
The proof uses no advance of \(Y^2 W L(Y)\).

## 2. Actual signed-only prefixes through the fifth proper receiver

Consider first any signed-only \(W\)-live row before
the fourth proper receiver. If its clock equals any
of \(y_1,\ldots,y_4\), use \(P_3\) for the first three
or \(P_4\) for \(y_4\). This polynomial is zero on
its entire ordinary prefix and on the ordinary prefix
through the same-clock clean. The signed-only row
would force its residual zero at that clock, whereas
the clean output requires \(B_i JP_j(y_i)\ne0\).
The scalar guards are actual nonzero \(B_i\) and
the known fixed primitive.

For any remaining possible signed-only clock
\(\rho\in\{y_5,y_6,1\}\), the three prefix inputs
\(P_3,yP_3,y^2P_3\) would give three affine equations
in \((\sigma,\eta)\). Their coefficient triples
(constant, coefficient of \(\sigma\), coefficient
of \(\eta\)) have a nonzero three-by-three determinant
at all fixed choices. Hence no head interrupts the
actual first-four proper prefixes. This check spends
actual scalar degrees only through six.

Thus the \(W\) and \((Y-a)W\) advances at the
first four proper receivers can be read by anchored
scalar interpolation on their actual weighted prefixes.
Let \(\mathsf F,\mathsf G\) be their highest
four-point divided differences after clearing
\(\prod_{j\le4}B_j\); both must vanish.
The exact formula, including the third polynomial to
be used below, is in §3.

A signed-only head before the fifth proper at one
of \(y_1,\ldots,y_5\) is excluded by the same
shared-clock argument using \(P_4\) for the first
four and \(P_5\) for \(y_5\). The only other
candidate clocks are \(y_6,1\). The two real
prefix inputs \(P_4,yP_4\) would give two affine
equations at that clock. Their slope matrix in
\((\sigma,\eta)\) is nonsingular, so they force
one algebraic pair. The exact replay substitutes
this fixed pair into the **already paid** equations
\(\mathsf F=\mathsf G=0\) and finds at least one
nonzero value in every case. There is therefore
no signed-only \(W\)-live row in the true
first-five proper prefixes. All other earlier
coordinates have \(W=0\); no hypothesized head
input has been interpolated outside its causal support.

## 3. The three headed numerators and removal of actual forbidden denominators

For each used proper receiver \(i\), the usual anchored
cardinal \(P_{ij}\) on \(0,y_1,\ldots,y_i\) gives
the scalar interpolation of \(D(Y)W\) by
\[
                     p_i=\sum_{j\le i}D(y_j)P_{ij}/B_j .
\]
Use \(D=1\) or \(D(y)=y-a\).
It agrees with the actual headed input throughout
the prefix by §2 and has degree at most five.
The \(W\)-normalized output is
\(B_i Jp_i(y_i)+\mathcal R[p_i](y_i)\).
For a four-receiver set \(I\) with \(m=\max I\),
the cleared highest divided difference is
\[
 \sum_{i\in I}\!
 \frac{\displaystyle\sum_{j\le i}
    \big[B_i J P_{ij}(y_i)+\mathcal R[P_{ij}](y_i)\big]
    D(y_j)\!\prod_{k\le m,\ k\ne j} B_k}
      {\displaystyle\prod_{l\in I,\ l\ne i}(y_i-y_l)} .
 \tag{2}
\]
Take
\[
 \mathsf F:\ (I,D)=(\{1,2,3,4\},1),\quad
 \mathsf G:\ (\{1,2,3,4\},y-a),\quad
 \mathsf K:\ (\{1,2,3,5\},1).
\]
They are all genuine necessary zeros by the quadratic
head fits. Their total degrees in \((\sigma,\eta)\)
are at most \(4,3,5\) respectively. For
\(\mathsf G\), the term \(j=1\) vanishes by \(D(a)=0\),
and every remaining product retains the fixed \(B_1=1\),
so its degree drops by one from the general \(m=4\) bound.
No experimental leading coefficient vanishing
is used to obtain these degree bounds.

For each pair \(i<j\) from \(\{2,3,4\}\), the
actual two affine equations \(B_i=B_j=0\) have
a unique algebraic solution
\((\sigma_{ij},\eta_{ij})\), by the checked nonzero
slope determinant. The three \(\sigma_{ij}\)
are distinct. At each of these points **all
three numerators in (2) are identically zero**:
each product omits at most one \(B\), and retains
at least one of that pair. These points are not
physical because each \(B_i\) at its actual proper
receiver was nonzero. We account for them exactly,
rather than erase factors by observing modular zeros.

Form the two fixed-degree \(\eta\) Sylvester
polynomials
\[
 R_G(\sigma)=\operatorname{Res}_{\eta}(\mathsf F,\mathsf G),
 \qquad R_K(\sigma)=\operatorname{Res}_{\eta}(\mathsf F,\mathsf K)
\]
using degrees \((4,3)\) and \((4,5)\).
Their degrees in \(\sigma\) are at most 12 and 20:
in a Sylvester row of shift \(r\), a selected
column \(c\) contributes a coefficient of
\(\sigma\)-degree at most \(c-r\) by the total-degree
bound. Summing through a determinant permutation
gives precisely the product of the two input degree
bounds. This holds also when leading coefficients drop.

Each resultant vanishes at all three exact
\(\sigma_{ij}\) by the corresponding common
finite \(\eta_{ij}\). Thus both are divisible
**in the real splitting field** by
\[
                    U(\sigma)=\prod_{2\le i<j\le4}(\sigma-\sigma_{ij}).
\]
The padded \((9,17)\) Sylvester determinant of
\(R_G/U,R_K/U\) is nonzero by exact replay.
Any joint real zero of \(\mathsf F,\mathsf G,\mathsf K\)
must consequently have
\(\sigma=\sigma_{ij}\) for one of the three pairs.

On each such fixed \(\sigma\) fiber, both
\(\mathsf F(\sigma_{ij},\eta)\) and
\(\mathsf G(\sigma_{ij},\eta)\) have the exact
factor \(\eta-\eta_{ij}\) by the same
denominator-intersection identity. The padded
\((3,2)\) Sylvester determinant of their two
quotients is nonzero at every case. A common
zero must therefore be at \(\eta=\eta_{ij}\),
where \(B_i=B_j=0\), impossible for the original
physical receiver. This exhausts the centers
and proves the stated late-case exclusion.

## 4. Exact replay and finite-to-real scope

```sh
bash replay.sh
lean -j1 M5GridEscapeLateTheta.lean
sha256sum -c SHA256SUMS
```

At each split place the replay covers 720 proper
orders times four late overlap choices, 2880 profiles.
The \(\eta\) resultant polynomials are computed
without FLINT by integer Bareiss on their fixed
Sylvester matrices at 13 and 21 distinct
\(\sigma\) samples; exact Newton interpolation
recovers their whole coefficient lists using the
degree bounds above. Optional FLINT independently
computes the multivariate resultant and agrees
on both lists. The final padded determinant tests
and the three exact linear divisions are checked
independently as well. No real unknown is reduced:
all input coefficients are obtained by guarded
rational operations on fixed knot labels (including
the three **known algebraic** bad points). Their
real identities and degrees are proved before
reduction. Every true root tuple maps to an
enumerated permutation at each of the two fixed
simply split primes.

For all fixed-degree matrices, a shared finite
root would annihilate the whole image of their
multiplication map under evaluation.
Thus the test applies even for degree drops,
including the shorter second resultant after
division. No inference requires modular
nonvanishing to prevent an actual leading-degree
drop in the smaller polynomial. Lean checks the
cleared degree/denominator geometry and timing
identities, not a native original-tableau theorem.

The two local E9 escape geometries are exactly
the alternatives paid in the classification.
Together with the first-three theta proof this
closes their unmatched fixed-grid escape, not
the invariant fourth or any nonzero-pool case.
