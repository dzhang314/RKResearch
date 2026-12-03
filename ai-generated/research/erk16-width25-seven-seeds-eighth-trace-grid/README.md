# Exact seven seed labels and eighth pure rank ten: the seventh-eight chart is closed

Let an original strictly explicit 25-stage tableau have ordinary
order sixteen over a field \(K\) of characteristic zero or \(103\).
Use rooted grades equal to size minus one, with original pure and
full spaces \(F_j,E_j\), \(f_j=\dim F_j\). Put \(c=A\mathbf1\),
\(y=1-c\), \(C=\operatorname{diag}(c)\), \(d=2A^{\mathsf T}(yb)-y^2b\),
and \(S=\{y_i:d_i\ne0\}\). Suppose
\[
                              f_7=8,\qquad f_8=10,\qquad |S|=7.
\]
This original chart is impossible. The physical fixed-grid result
below holds in every field with \(16!\ne0\); the final six/seven
contrast arithmetic is specifically in characteristic zero and
\(103\). This does not treat \(f_7=7\), another eighth rank or an
unrestricted width-25 exclusion.

## 1. The seven physical fibre rows earn every live axis model

The [original lower-middle census](../erk16-width25-full-eighth-lower-middle-census/README.md)
gives the live zero-seed unit-clock terminal \(t\), the full band
\(E_8^\perp=dK[Y]_{\le5}(y)\), and \(f_5=5,\ f_6=6\).
No physical seed distinctness is obtained or needed.
For each numerical \(a\in S\), write \(d_{[a]}\) for the row
equal to \(d\) at its original fibre and zero elsewhere.
These seven rows are independent by disjoint nonempty supports.
Their signed pools vanish by paid Lagrange isolation. In addition,
each individually kills \(E_7\): the degree-six Lagrange multiplier
and the genuine \(d\)-test cost \(7+6+3=16\).
Write \(\Theta\) for their simultaneous restriction map.
Their span intersects \(E_8^\perp\) in exactly the six-dimensional
full band, so \(\Theta\) has rank one on \(E_8\).
Since scalar evaluations are killed by the zero pools,
it has rank one on \(F_8\) too. In particular
\(\dim (F_8\cap\ker\Theta)=9\).

The original products give \(CF_7\subseteq F_8\), and
\(\Theta(CF_7)=0\) fibre by fibre. If \(F_7\) were invariant
under \(C\), the [paid outgoing Hermite gain](../erk-native-paid-forward-primitives-and-hermite/README.md)
at grade seven would require \(f_8\ge f_7+4\).
Grade-seven polynomial separation is paid through size fifteen;
the outgoing primitive and advance degrees are at most eight.
Therefore \(F_7+CF_7\) has dimension at least nine, and
\[
                         F_8\cap\ker\Theta=F_7+CF_7.           \tag{1}
\]
Every vector on the right vanishes at every live zero-seed stage:
\(F_7\) already has this property by the original product with
the physical axis in \(E_8\) at size \(7+8+1=16\), and \(C\)
preserves those physical zeros.

If \(d_i=0\), write the true axis \(e_i=p_i(c)+g_i\) with
\(\deg p_i\le8,\ g_i\in F_8\); it belongs to \(E_8\) by the
full band. Both the axis and its scalar model are killed by
\(\Theta\). By (1) its pure correction \(g_i\) vanishes at
every live zero-seed row. It follows that
\[
              p_i(c_j)=\delta_{ij}
         \quad\text{for every original live zero-seed row }j. \tag{2}
\]
In particular these live rows have distinct physical clock labels
(including the terminal), and a live zero-seed row other than
the original origin cannot have \(c_j=0\): its own model is
anchored at zero from the true pure origin value.

The terminal model \(p_t\) is anchored at zero and \(p_t(1)=1\)
by (2). Its eight ordinary moments against \(X^k\), \(0\le k\le7\),
equal \(b_t\), since the pure correction has zero such moments.
Differences show that \(p_t/X\) is orthogonal to all powers
through six under \(X(1-X)\). The
[pinned paid Jacobi calculation](../erk16-paid-reflected-rank-one-quotient-grid/README.md)
therefore gives \(p_t(X)=X D(X)/D(1)\), where \(D\) is the
monic degree-seven Jacobi polynomial for this weight.
Every other live zero-seed nonorigin clock is thus a root of
\(D\), in either orientation, by (2) and \(D(1-X)=-D(X)\).

The physical origin \(o\) cannot have \(d_o=b_o=0\).
Otherwise \(p_o(0)=1\), and the eight moments against \(X^k\),
\(0\le k\le7\), are zero. Their unique degree-eight normalized
model is the shifted Legendre polynomial of degree eight.
Indeed \(\frac1{8!}\frac{d^8}{dX^8}[X^8(X-1)^8]\) has unit
value at both endpoints by the endpoint coefficients, its
eight zero moments follow by formal integration by parts,
and the degree-seven Cauchy Gram gives uniqueness after
normalization. All costs and denominators are paid.
This gives \(p_o(1)=1\), contrary to (2) at the terminal.
None of this argument assumes a rank-two relative quotient:
the actual use is the rank-one signed fibre map at grade eight.

## 2. Preparing the exact five-, six- and seven-label systems

Zero fifth fit at seven labels is excluded over every paid
field by the
[separate zero-fit proof](../erk16-width25-single-step-zero-fit-seven-seeds/README.md).
Positive fifth fit in the lower-middle census earns an actual
quartic/tertiary pair \((Q,P)\) and its contrast
\(V=ybQ(y)-dP(y)\). All true contrast rows are live zero-seed.
There are at least five numerical contrast labels, and
\(m+h+|\operatorname{supp}V|+1\le25\), with \(m\ge14,\ h\ge3\).
By (2) all these contrast clocks are distinct physically.
Thus \(v\), their number, is five, six or seven. The only
possible label \(1\) in the contrast is the physical origin,
and if the origin is outside contrast then \(Q(1)=0\)
(by actual pure value at a seed origin, or by \(V_o=0\)
at a live zero-seed origin; a dead zero-seed origin was excluded).

Let \(Z_v\) be the monic numerical contrast hull. The genuine
multipliers \(Z_vY^j\), \(0\le j\le10-v\), give
\(I_{0,1}(YQZ_vY^j)=0\). The scalar degrees are at most
fifteen. The pinned Jacobi packet proves ordinary quadrature
through degree fifteen at \(0,1\) and the seven roots of \(D\),
with all cardinal weights nonzero in every paid field.
The endpoint terms vanish by \(Y\) and \(Q(1)Z_v(1)=0\).
The indicated moment count isolates each unused internal
node by degree-at-most-\((10-v)\) interpolation.
Consequently \(Q=Q_0 L\), with \(L\ne0\) of degree
at most \(v-4\), where \(Q_0\) is the degree-\((8-v)\)
product of the unused internal factors and the factor \(Y-1\)
if the origin is outside contrast.

At the latest actual contrast with reflected clock \(a\),
and the preceding one with clock \(b\), we have three true
grade-eight reverse ports:
\[
                    I_{0,a}(YQ)=I_{0,a}(Y^2Q)
                              =I_{0,b}(Y(Y-a)Q)=0.
\]
They follow from the
[paid original reverse stop](../erk16-paid-physical-weak-ingress/README.md),
with degree bounds \(\deg(YRQ)\le6,\ \deg(RP)\le4\)
on both multipliers. There is no need to refund a degree-two
reverse multiplier into the grade-seven annihilator.
For \(v=5\) these are exactly the
[all-paid five-label scalar checks](../erk16-width25-codim-two-positive-fit-rank/README.md),
with the same nodal factor and true last two labels.
Thus five contrasts are excluded in every paid field.

For \(v=6\) the three reverse tests act on the three columns
\(Q_0,YQ_0,Y^2Q_0\). For \(v=7\), saturation forces
\(m=14,h=3\) and seven distinct physical contrasts.
The original \(F_4\) mask from the lower-middle census has
its whole blind carrier compensated. If the physical origin
is seed, \(q(X)=Q(1-X)=XL(X)\) with \(\deg L\le3\);
the first forward \(1,X,X^2\) ports and the first
different forward \(X-u,X(X-u)\) ports, where \(u\) is
the first forward clock, give the paid cubic veto.
Hence the origin is in contrast. At the first nonorigin
contrast with reflected clock \(u\), the two actual masks
\(X,X^2\) kill the only earlier supported coordinate and
give the additional tests
\[
            I_{u,1}((1-Y)Q)=I_{u,1}((1-Y)^2Q)=0.
\]
The correction is in \(F_7\), so vanishes at the actual
receiver. These five tests act on \(Q_0,YQ_0,Y^2Q_0,Y^3Q_0\).
Only these two forward outer tests are needed; no
additional inner forward stop is used.

## 3. Direct geometric checks and characteristic-zero transfer

The self-contained replay constructs \(D\) from its
Rodrigues derivative and checks the seven weighted moments
and all nine nonzero cardinal weights at both primes.
It checks all the following configurations of internal roots:

| Test | Chosen support and marked labels | Cases |
|---|---|---:|
| \(v=6\), true origin | Five internal nodes, ordered last and previous | \(420\) |
| \(v=6\), exterior origin | Six internal nodes, ordered last and previous | \(210\) |
| \(v=7\), true origin | Six internal nodes, ordered first nonorigin, last and previous | \(840\) |

At characteristic \(103\) the seven internal roots are
checked in their degree-four splitting field. At \(1033\)
they split already in the prime field. Every \(v=6\)
three-row determinant is nonzero at both primes.
Every \(v=7\) five-row matrix has full rank four; at \(1033\)
there is one vanishing first-four minor, covered by another
minor using the second forward row. All geometric choices
within each row have been included, independent of the
order of the unmarked members of the support.

For characteristic zero use the finite free ordered-root
algebra over \(\mathbf Z_{(1033)}\): adjoin a root of
the monic \(D\), then successive roots of its monic divided
remainders, as many as the chosen support needs. Its special
fibre is the product over all ordered lists of distinct
roots, since the polynomial splits simply at that prime.
The relevant maximal minors generate the unit ideal in this
product by the exact checks. Lift a combination that is
one modulo \(1033\); its multiplication determinant is a
unit, so the combination itself is a unit in the finite
free algebra. Thus at every characteristic-zero choice of
geometric root tuple at least one maximal minor is nonzero.
This does not specialize any original tableau entries.
All original possible \(v\) are therefore eliminated in
characteristic zero and \(103\).

Run with Python and python-flint:

    python3 replay.py
