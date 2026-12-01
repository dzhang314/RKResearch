# Removing the midpoint from the exact ERK12 splice: a real obstruction

Remove the truthful midpoint stage from the [published exact order-twelve
21-stage method](../erk12-twenty-one-real/README.md), but keep the
seven-stage actual ordinary-six head and its eighth (output) row.
Use its **cubic** forward decoder, the six-row reverse architecture
below, and eight scalar quadrature sites. The prescribed physical
folds leave \(8+12+8-6-2=20\) rows. Here the actual fifth source is
a *quartic*, unlike the [earlier two-fold cubic-source
chart](../erk12-twenty-rough-five-signed-mixed-lock/README.md) with
a six-stage ordinary-five head and a retained midpoint. Its old
size-six **mean defects are zero**, so that earlier mixed-tree
obstruction does not apply.

We exclude ordinary order twelve in this new chart. The theorem
allows every real distinct live eight-site mesh with endpoints,
exterior sites and signed scalar masses, arbitrary chronological
ordering of the interior sites, and arbitrary strict scalar taps.
It excludes all locations of the mixed clock: the true paired
unary tests force that clock to be the first interior site.
The proof is not a nonexistence claim for all 20-stage ERK methods.

## The prescribed actual stage and word hypotheses

For a true rooted tree \(t\), use the nominal derivative
\(g_t(X)=|t|X^{|t|-1}/t!\), with \(t!\) the tree factorial, and
let \(\Phi_t\) be the actual Butcher vector. The forward eight rows
are seven strict rows with a literal ordinary-six output \(b_F\)
and the appended row equal to \(b_F\) at clock one. Its cubic
decoder \(D_F\) has literal endpoint evaluations at those rows
and the actual moments \(b_F,b_F C_F\). It pays all sizes at most
four: the read \(b_F C_F\Phi_t\) is the genuine tree with an extra
leaf at the root, not a free nominal moment. The appended row is
truthful as needed by actual order six. The distinct physical
old forward rows from the published witness can be used,
including the entire first-clock deformation of the
[stage mixing packet](../erk12-twenty-one-stage-mixing/README.md).

For \(\rho_t=g_t-D_F\Phi_{t,F}\), define a *prime source* here to
mean a tree whose children all have size at most four. The
following **actual spans** are the forward hypotheses:
\[
 \begin{split}
 H&=\operatorname{span}\{\rho_t:|t|=5\}=\langle h\rangle,
       \qquad h=X(X-1)(X^2-X+1/5),\\
 U_6&=\operatorname{span}\{\rho_t:|t|=6,\ t\text{ prime}\}\\
    &=\{f=aX^5+p_3(X): f(0)=f(1)=\int_0^1 f=0\},\\
 U_7&=\operatorname{span}\{\rho_t:|t|=7,\ t\text{ prime}\}\\
    &=\{f=aX^6+p_3(X): f(0)=f(1)=0\}.
 \end{split}                                                    \tag{1}
\]
Here \(\deg p_3\le3\). The exact rooted check gives
ranks \(1,2,3\) from \(9,11,19\) actual sources, uniformly
for the nonzero first clock in the published forward
deformation. The quartic \(h\) has both zeroth and first
moment zero, and every unary size-six source also lies
in \(U_6\) by old ordinary six. Define
\(B_m=X(X-1)\mathbb R[X]_{\le m-2}\), using \(Y\) on the
reverse side. Then
\[
 F=H+U_6=\{f\in B_5:\int f=0\},\qquad
 H+U_6+U_7=B_6.                                                \tag{2}
\]

The old reverse data are six actual strict rows and a cubic
decoder \(D_R\), true for all words of length at most three in
primitive \(L\) and clock multiplication. Its values at \(0,1\)
are single literal old endpoint reads. Set \(\sigma=w-D_RW\)
for an actual old length-four word \(W\), where \(w\) is its
nominal polynomial. We require its actual span to be
\[
 V=\langle
 \sigma_1=Y^2(Y-1)^2,\quad
 \sigma_2=Y(Y-1)(Y-1/2)(Y-r)\rangle                            \tag{3}
\]
for the nonendpoint mixed old reverse clock \(r\). The old
length-four and clock-prefixed discrepancies together span
the actual space \(B_5\). The old discrepancy of \(LW\)
has endpoint values \(0,\int\sigma\) at \(Y=0,1\).
These are the conventional old \(R_6\) hypotheses from the
published assembly. An optional independent check on the
known source reconstructs \(D_R\) and the selected actual
lower-bound minors there, at both square-root signs of two
good primes. No rank-one reverse replacement bank is covered.

Each old row is used twice with identical incoming reads
and masses \(M_j,-M_j\), \(M_j\ne0\). Its clock is on the
scalar mesh. The eight scalar masses \(\lambda_i\ne0\) pay
degrees through eleven at \(x_i=1-y_i\).
In strict reverse chronology, the scalar rows use
\(I_yD_R\) plus earlier scalar innovations
\(\Gamma_{ij}\) (actual value at \(y_j\) minus \(D_R\)
evaluation). In innovation \(j\), add the usual
\(M_k/\lambda_j\) times the positive-minus-negative old
pair when its clock is \(y_j\). This changes no actual
reverse word, since the old copies agree. It makes the
normalized column of each old negative row equal to that
of its matching scalar stage: a scalar receiver sees
\(-M_k\Gamma_{ij}/\lambda_j\) on the negative column,
and \(\Gamma_{ij}\) on the scalar column. The other
receivers see zero on these columns. Thus the signed weighted
transpose \(T\) gives **equal incoming primal rows** on each
pair to be folded, not merely repeated clocks. The two
scalar endpoint columns do not transmit; their primal
rows are \(I_0D_F=0\) and \(I_1D_F=b_F\), and fold
with the actual forward origin and appended row. Use
the original attachment \(B=(I-TE)D_F\) and zero forward
raw output weights. Summing columns and output weights
across the six signed merges and two endpoint merges gives
at most 20 physical rows. Any further accidental merge
is immaterial: all these surgery steps preserve the original
rooted outputs.

## Necessary debts from original tree shapes

Number the six nonendpoint scalar sites \(i=0,\ldots,5\) in
reverse chronology, even for exterior or nonmonotone real
clocks. Plain subscript \(i\) refers to that order, not their
abscissa. When endpoint labels are needed use \(x=0,1\)
explicitly. Write \(I_z f=\int_0^z f\), and
\[
 C_{f,j}=\sum_i\lambda_i f(x_i)\Gamma_{ij},\quad
 {\cal E}_f(p)=\sum_j C_{f,j}p(y_j)-\sum_i\lambda_i f(x_i)I_{y_i}p,
 \quad
 \delta_i(p)=-I_{y_i}p+\sum_{j<i}\Gamma_{ij}p(y_j).                \tag{4}
\]
In expressions where \(f\) vanishes at endpoints their rows
do not contribute. For a prime source the actual child
derivative on the suffix is ideal, since all of its small
children are truthful. Its primitive error is therefore
\(K_f=(TE-I)f\), with scalar value
\[
 K_f(S_j)=C_{f,j}/\lambda_j-I_{x_j}f .
\]
At primal endpoints this is \(0,-I_1f\). For the degrees
below, exact quadrature and polynomial Fubini give
\[
 {\cal E}_f(p)=\sum_i\lambda_i K_f(S_i)p(y_i)
              =\sum_i\lambda_i f(x_i)\delta_i(p).                \tag{5}
\]
One uses \(\deg f+\deg p+1\le11\) (in particular
\(\deg p\le4\) for the true size-seven sources).

Assume order twelve. A root with one true prime child,
possibly extra leaves, and successive unary wraps gives
literal context words in \(X=1-Y,L\) under the weighted
transpose. These trees have only one error branch:
all other attached children are leaves. There is no
proper earlier source inside the chosen prime child.
For a context of length four, later source terms have
length at most three and vanish by true scalar word
and one-step primitive values. Thus the exposed source
must pay \(V\). For a context of length five whose
innermost action adds a leaf to that first parent,
the next source is two grades higher and again has
context length at most three. This exposes the
clock-prefixed old discrepancies. The size budgets for
a source of size \(n\) and a context of length \(d\)
are \(n+d+1\), so these tests are available for
\(n\le7,d=4\) and \(n\le6,d=5\). Finally the true
root with a size-five child and six leaves has size
twelve. Its old clock-word discrepancy has degree six,
leading coefficient one, and both endpoint values zero.
It adds the sixth-degree direction to the already paid
\(B_5\); no other source enters this tree.
These exact old spans give
\[
        {\cal E}_{H}(B_6)=0,\qquad
        {\cal E}_{U_6}(B_5)=0,\qquad
        {\cal E}_{U_7}(V)=0.                                  \tag{6}
\]
In particular the full genuine sum in (2) gives
\({\cal E}_{B_6}(V)=0\). No arbitrary length-six reverse
word assumption appears in (6).

Let \(G_k\) be the monic degree-\(k\) orthogonal polynomial
for the positive measure \(X(1-X)dX\).
Interpolate the actual \(K_f\) values on the six
nonendpoint sites by a polynomial of degree at most five.
By (5) and exact quadrature, (6) forces \(K_h\) on those
sites to be \(\kappa G_5\) and \(K_f\) for \(f\in F\) to
belong to \(\langle G_4,G_5\rangle\). Indeed the tested
polynomial products reach degree at most eleven, and no
sign of a \(\lambda_i\) is needed for this interpolation
argument. Similarly \({\cal E}_{B_6}(V)=0\) implies that
each six-site \(\delta(\sigma)\), \(\sigma\in V\), is a
multiple of the values of \(G_5\). This last annihilator
has dimension one by interpolation on six distinct sites.

## Orthogonal mesh guards, and the third-last test

Let \(N_x(X)=\prod_i(X-x_i)\) on the six interior-labelled sites.
Degree-eleven quadrature implies \(N_x\) is orthogonal through
degree three for \(X(1-X)dX\); multiply \(N_x\) by
\(X(1-X)q_3\) and apply the actual rule. In either \(X\) or
\(Y\) coordinates we can therefore write
\[
 N(Y)=(Y-z)G_5(Y)+\epsilon G_4(Y).
\]
If \(\epsilon=0\), the five \(G_5\) roots and the two
endpoints themselves give the seven-site quadrature exact
through eleven (divide by \(Y(Y-1)G_5(Y)\), then use
orthogonality). The extra eighth site would have zero
cardinal weight, contradiction. Since \(G_4,G_5\) are
coprime, no nonendpoint site is a root of \(G_5\).
In particular none is \(1/2\). Chronology gives
\(K_h(S_5)=-I_{x_5}h\) and
\(I_Xh=X^2(X-1)^2(2X-1)/10\). Thus \(\kappa\ne0\).
All these arguments allow signed weights and exterior roots.

The nonzero weights \(\eta_i G_5(x_i)\), with
\(\eta_i=\lambda_i x_i(1-x_i)\), annihilate all
polynomials of degree at most four. By leading
coefficients in degree-five interpolation they equal
\(q/N_x'(x_i)\) for one \(q\ne0\).
Put \(\ell_0=1-X,\ell_1=X\),
\(a_j=\int_0^1\ell_jG_5\), and
\(u_j=a_j-\lambda_{x=j}G_5(j)\). Partial fractions give
\[
        u_0=-q/N_x(0),\qquad u_1=q/N_x(1).                     \tag{7}
\]
Neither is zero, since both are distinct endpoints and
all nonendpoint roots are distinct.

Take \(a=x_4,b=x_5\) and the particular \(f\in F\)
\[
 f(X)=X(X-1)(X-a)(X-b)(D X-N_*),\quad
 D=\tfrac1{20}-\tfrac{a+b}{12}+\tfrac{ab}{6},\quad
 N_*=\tfrac1{30}-\tfrac{a+b}{20}+\tfrac{ab}{12}.
\]
These constants integrate \(X(1-X)(X-a)(X-b)\) and
its product with \(X\), respectively, so no denominator
or rank assumption on \(D,N_*\) is made. The last three
causal columns have \(C_{f,3}=C_{f,4}=C_{f,5}=0\)
because their later receivers have \(f=0\). Thus
\(K_f(S_j)=-I_{x_j}f\) there. On all mesh sites
\(K_f/G_5\) is affine by the span
\(\langle G_4,G_5\rangle\) and the node equation,
using \(\epsilon\ne0\) and \(G_5\ne0\).
Consequently the true divided-slope condition
\[
 \frac{p(x_3)-p(a)}{x_3-a}-\frac{p(a)-p(b)}{a-b}=0,
 \qquad p(x)=I_x f/G_5(x),                                   \tag{8}
\]
is necessary. Swapping \(a,b\) does not change the
condition that the three points are collinear.

## The true paired length-five unary forces the mixed clock first

Choose any actual size-five source nonzero in \(H\)
and scale its residual to \(h\). For an old length-four
word \(W\), put \(\sigma=w-D_RW\). The actual root
context with innermost primitive has two linked sources:
the size-five child in reverse context \(LW\) and its
unary size-six parent with context \(W\).
The parent's source \(\rho_{[t]}\) lies in \(U_6\)
and pays its true \(V\) test by (6). All subsequently
arising sources have context length at most three.
For the child, the scalar value of \(LW\) is nominal
plus \(\delta(\sigma)\); one more primitive reads
this added disturbance with the literal \(\Gamma\)
column. The old discrepancy for \(LW\) is
\(Y\int\sigma\) modulo \(B_5\) by its two stated
endpoint values. Subtracting the two nominal Fubini
terms therefore leaves precisely
\[
 {\cal E}_h(Y)\int\sigma+
   \sum_i (C_{h,i}-\lambda_i I_{x_i}h)\,\delta_i(\sigma)=0.       \tag{9}
\]
This is the actual paired test, not a separate
zero assumption on the child and the unary parent.
The latter separate term happens to be paid here for the
specific (1). By linearity and the actual rank in (3),
(9) holds for both basis polynomials.

Write \(l=y_0\) for the first nonendpoint reverse clock.
From its strict chronological primitive and the paid
annihilator for \(V\),
\[
 \delta_i(\sigma)=-I_l\sigma\,G_5(x_i)/G_5(x_0).
\]
The scalar \(K_h\) vanishes at both endpoints. Substitute
\(K_h=\kappa G_5\) on the six other sites and use (7).
Equation (9) is equivalent to
\[
 u_0\int\sigma = Q_{\!I} I_l\sigma/G_5(x_0),\qquad
 Q_{\!I}=\sum_{i\ \mathrm{nonend}}\lambda_i G_5(x_i)^2.           \tag{10}
\]
For \(\sigma_1\), \(\int\sigma_1=1/30\), so \(Q_{\!I}\ne0\)
here even for signed quadrature. The \(\sigma_2\) integral
is \(-1/120\); combining the two equations gives
\[
 0=I_l\sigma_2+\tfrac14 I_l\sigma_1
   =l^2(l-1)^2(l-r)/4.
\]
As \(l\ne0,1\), this forces \(l=r\). Thus no late
placement of a distinct mixed clock is left out.

Take \(t=y_1\) as the second nonendpoint reverse clock.
Since \(\sigma_2(r)=0\), its strict row at \(t\)
has \(\delta_1(\sigma_2)=-I_t\sigma_2\).
The same \(G_5\) profile gives the necessary equality
\[
 G_5(r)I_t\sigma_2-G_5(t)I_r\sigma_2=0                         \tag{11}
\]
using \(G_5(1-Y)=-G_5(Y)\). This division can only fail
at a \(G_5\) mesh contact, already excluded by liveness.

## A finite, exact real elimination

Use \(N(Y)=(Y-z)G_5(Y)+\epsilon G_4(Y)\) in reverse
coordinates, so \(z=r+\epsilon G_4(r)/G_5(r)\).
Write \(J(r)=I_r\sigma_1\),
\(g=G_5(1)=1/132\), and \(m=G_4(1)=1/42\).
Orthogonality gives
\(\int G_5^2=G_5(0)a_0+G_5(1)a_1\),
hence \(Q_{\!I}=G_5(0)u_0+G_5(1)u_1\).
Substitute (7) in the first of (10), and use
\(N_x(0)=N(1), N_x(1)=N(0)\). It yields
\[
 G_5(r)\,[z+\epsilon\,m/g]=30J(r)[g+2\epsilon m].
\]
There is no division by \(N(0)+N(1)\) here.
The coefficient of \(\epsilon\) is
\(d=r(r-1)(20r-3)(3r^2-3r+1)/21\).
The right side in the resulting affine equation
is \(n=30gJ(r)-rG_5(r)\). At \(r=3/20\) it is
nonzero, \(3r^2-3r+1>0\), and \(r=0,1\) are
forbidden; there is no lost singular real branch.
Thus \(\epsilon=n/d\).

The code computes the resultant in the distinct
second clock \(t\) of the cleared \(N(t)/(t-r)\)
and (11) divided by \(t-r\). Its only factors
apart from a nonzero constant are \(r^2\), the
excluded \(G_5(r)\) factors \(2r-1\) and its
quartic cofactor (with their indicated powers
in the replay), the positive factor \(6r^2-15r+10\),
one endpoint-collision quartic, and one irreducible
degree-29 factor. The endpoint-collision quartic
forces \(N(1)=0\) exactly after substitution.
All denominators used in this elimination are the
nonzero guards above. The degree-29 factor has
**11 real roots** by exact rational isolation
and a real Sturm count. For each such first clock
the six rational disjoint brackets certify all six
roots of the actual mesh by strict outward signs
and degree. Of the other five boxes, four are
rigorously incompatible with (11), so only the
fifth can be the second clock. On the four
remaining nodes there are four choices of the
third-last node and three choices of the unordered
last pair, with the unused node necessarily placed
third. This covers all choices of chronology relevant
to (8) without a positivity or interior assumption.
Each of the **132** outward divided differences in
(8) has magnitude \(>49/10000\). This is an
exhaustive real contradiction in the stated chart.

## Separate true quadratic payments (not used in the veto)

The two rooted tests with two actual \(h\)-children, and
with or without one further leaf, have sizes eleven and
twelve. Subtracting the genuine single-child and leaf
tests gives \(bK_h^2=bCK_h^2=0\) on the raw suffix.
For a source \(f\), the actual old positive-minus-negative
primitive error at a matched clock is
\(-{\cal E}_f(D_{R,j})/M_j\), from the normalized
transpose. By (6) it is zero off the two designated
endpoint decoder donors for \(f\in F\), since the
decoder coefficients have degree at most three and
their endpoint interpolation remainder lies in \(B_5\).
The actual two endpoint-affine square payments become
\(\kappa^2u_j(G_5(j)+u_j/M_j)=0\) at \(j=0,1\):
the scalar part is \(\kappa^2 G_5(j)u_j\) by
orthogonality, and the old endpoint contributes
\(\kappa^2u_j^2/M_j\). Equation (7) forces
\(M_j=\lambda_{x=j}-1/42\), with \(K_h\) of the
positive endpoint donor equal to \(\kappa G_5(j)\).
These formulas need no sign premise on \(M_j\).
For \(g\in U_6\), both its scalar endpoint errors
vanish by its true zero mean, and the same payment
gives \(b K_h K_g=0\): after substituting the two
endpoint donors the integral is \(G_5\) minus its
endpoint interpolation paired with the interpolant
of \(K_g\), zero by the \(B_5\) moments.

This does not automatically pay the actual mixed tree
with children \(t,[t]\) (sizes five and six).
The unary child's incoming error is
\(K_{\rho_{[t]}}+T K_{\rho_t}\).
After the same original leaf tests and zero-mean mixed
payment, this size-twelve tree would still require
\(b(K_h\odot T K_h)=b(K_h\odot L K_h)=0\).
Here the equality is the actual signed weighted
transpose identity. It is a separate genuine high gate,
not assumed in the real obstruction; (6), (9) and the
finite elimination already rule out every mesh in scope.

## Replay

Run the following from this directory with Python 3,
SymPy and python-flint (checked using SymPy 1.14 and
python-flint 0.9). The resultant and outward root replay
use no floating fit.

    python3 -B sources.py
    SYMPY_GROUND_TYPES=flint python3 -B eliminate.py
    sha256sum -c MANIFEST.sha256

The optional command **python3 -B bank.py LITERAL TRACE**
uses the immutable upstream gzip files generated by
**build21.py** to audit the canonical actual old word
ranks. The generic obstruction takes those true algebraic
requirements as hypotheses, not as an inference from just
four specializations. No native theorem or new upper bound
is claimed here.
