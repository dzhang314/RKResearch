# A physical 11+8 Gaussian contact with three bad old primitive sites

There is an eleven-row real dense-six ERK inlet with five actual evaluation
sites, three genuinely bad primitive sites acting through two independent
modes, and an eight-row strict attachment that **retains** a bad old clock.
Its two actual actuator columns satisfy all six pure moments and the
full cost-two order-twelve tests. These conditions are stronger than
the order of the particular completed tableau prescribed here: that
tableau has **exactly order ten**, not twelve. No stage-count bound changes.

## Which old inlets can support the retained contact?

Use the canonical first raw adjoint, eight distinct nonzero-weight raw
rows, a single retained contact at a bad site z, a separate terminal
at 1, and a distinct off-site penultimate row. Write y for the one
nonzero truthful old primitive site; a,b for the two other bad sites;
mu_s for the two actual primitive discrepancies at s; and assume the
three mu_s are pairwise independent. Put
\[
 K_2=X(X-y),\quad S=(X-a)(X-b),\quad L=S(X-z),\quad K=K_2 L.
\]
Let N be the monic polynomial of the seven off-site raw clocks, including
1, and let N6=N/(X-1). Since there are twelve distinct old-plus-raw sites,
degree-eleven exactness fixes their scalar cardinal weights. Only at z are
the old and raw weights pooled: write W_z=b_z+lambda_z. They remain
different physical rows. At an off-site clock t put
\[
 G(t)=\lambda_t K(t) N'(t)=\int_0^1 K(X)N(X)/(X-t)\,dX.
\]
With T=1-X, let the second raw covector be
v=lambda T B-lambda T²/2. It kills the safe K times polynomials
through degree four, hence off-site it is p(t)/(K(t)N'(t)), with p
affine by seven-node interpolation. Strictness at the terminal and
the separate penultimate force p to be a nonzero multiple of X-1.
Normalize it to p=X-1 and put omega=v_z/lambda_z in this normalization.

On each physical mode suppress its index. The six pure conditions on
U give a polynomial P of degree at most three:
\[
 P(t)=S(t)[(X-z)N]'(t)
      [\lambda_t U_t-\mathbf1_{t=z}b_z\mu_z],\qquad
 P(s)=-b_s\mu_s S'(s)(s-z)N(s)\quad(s=a,b).
\]
Indeed subtract the two interpolation cardinals of a,b on all eight raw
nodes, and the separate old mass at z; the residual annihilator of
degrees zero through five has affine barycentric numerator. This also
proves the converse when these equations are used to prescribe U.

Interpolate Q=pP/G on the seven off-site nodes. The four cost-two
marked tests apply to every test polynomial F of degree at most three:
\[
 \sum_t v_t F(t)U_t
 =\sum_{s=a,b,z}\mu_s F(s)
 \left[\frac{p(s)}{K'(s)N(s)}-\mathbf1_{s=z} v_z\right].
\]
They follow by subtracting the old cardinal interpolants from the
actual seventh-grade decoder error and multiplying by the appropriate
number of direct leaf children, as in the
[three-bad head](../erk12-f11-three-bad-coupled-scale-and-second-factor).
Testing L gives deg Q <= 5. Testing the three degree-two cardinals of
a,b,z separately gives Q(s)=-mu_s p(s)/K2(s) at a,b and
\[
 Q(z)-\omega P(z)=-\mu_z[p(z)-\omega I]/K_2(z),\qquad
                 I=W_zK'(z)N(z).                                      \tag{1}
\]
In particular (1) has not identified the old and new rows at z.

The integrated Bezout identity, an interpolation identity of degree at
most six on seven nodes, is
\[
 p(Y)P(Y)=\int_0^1 K(X)
        \frac{Q(Y)N(X)-Q(X)N(Y)}{X-Y}\,dX.                           \tag{2}
\]
Its highest two coefficients give Q orthogonal to K and XK.
At a,b, the cardinal scalar masses and the specified P(s), Q(s) give
Q orthogonal to K/(X-a) and K/(X-b). These four test polynomials span
K2(X-z) times all polynomials of degree at most three. As 1 is a
live off-site raw node, Q=(X-1)R with deg R <= 4. Thus (X-y)(X-z)R
is orthogonal to degrees zero through three for the positive weight
X(1-X). The two R's must be independent by their values at a,b.
Writing J_n for the monic orthogonal polynomials for that weight, this
requires a two-dimensional nullspace on imposing y and z in the span
of J4,J5,J6. Their nondegenerate three-term recurrence and y != z give
J5(y)=J5(z)=0: proportional evaluation vectors have vanishing middle
component, and two consecutive orthogonal polynomials have no common
zero. Conversely the eligible polynomials are precisely J5 times an
affine polynomial. Consequently
\[
 D=J_5/[(X-y)(X-z)],\qquad Q=(X-1)Df,\qquad
        f(s)=-\mu_s/[K_2(s)D(s)]\quad(s=a,b)                           \tag{3}
\]
for an affine f in each component; the two f's span all affines.

After cancellation of X-1 at the terminal in (2), five-node Gaussian
quadrature for X(1-X) is exact (the remaining integrand after this
weight is removed has degree at most nine in X). At y,z the factor
(X-y)(X-z) vanishes, and at the three other Gaussian nodes D vanishes.
If g_t are the positive Gaussian weights, this proves the key common
factor for both modes:
\[
 P(Y)=f(Y)P_0(Y),\qquad
 P_0(Y)=\sum_{D(t)=0} g_t(t-y)(t-z)S(t)N_6(t)\,D(Y)/(Y-t).             \tag{4}
\]
The factor is the same quadratic (degree at most two), not two independently
chosen cubics. Moreover
\[
 \int_0^1 (K/(X-z))Q=-S(z)f(z)\int_0^1
                X(1-X)J_5(X)/(X-z)\,dX .
\]
The last integral is g_z J5'(z), nonzero. Since f(z) cannot vanish
in both modes, (2) at z together with (1) rules out p(z)-omega I=0.
Equations (1),(3),(4) now imply that the vector f(z) is proportional
to mu_z. Equivalently the **old-inlet gate**, before any raw mesh is
chosen, is
\[
 \det\left(\mu_z,\;\frac{\mu_b}{bJ_5(b)}-
                         \frac{\mu_a}{aJ_5(a)}\right)=0.             \tag{5}
\]

## An actual simple crossing and its original physical coefficients

Choose z and y to be the second and fourth Gaussian nodes, respectively,
and the dilation rho=z. Allow the original opening parameter theta to
move in the [movable three-bad head](../erk12-f11-movable-three-bad-two-mode-head).
Use its two grade-six source polynomials h_A,h_B with normalised old
clock sigma, and take the positive-radical root x of
\[
 [I_{y/\rho}(h_B)h_A-I_{y/\rho}(h_A)h_B]/[X(X-1)(X-\sigma)] .
\]
The physical a,b are rho sigma and rho x. The sign bracket around
theta=.94912946643856 is evaluated with rational endpoints. After
subdivision the derivative on a continuing sign bracket is strictly
negative. This defines an actual real algebraic solution to (5).
The physical incoming rows and decoder are rebuilt from the pinned
original opening; the two last old rows are the primitive of the
nine-row decoder at x and its causally corrected primitive at y/rho.
The scalar guards, cardinal pivots, pairwise primitive minors and safe
seventh-grade rank are checked at the new root, not transferred from
the older fixed sample by an assumption of continuity. The literal
five evaluation sites in row order are approximately 0, .2655756033,
.6475279215, .3401774701, .7344243967. Only 0 and the last site y
retain a literal primitive.

Take raw clocks, in strict physical order,
\[
 3/50,\quad19/100,\quad z,\quad21/50,\quad11/20,\quad
                    81/100,\quad93/100,\quad 1.
\]
Use the degree-eleven scalar cardinal rule and split W_z as
4W_z/7 on the old row, 3W_z/7 on the new one. Both masses are nonzero.
Compute the two f's from (3). With mu_z=d f(z) in vector form,
\[
 \omega=(z-1)\frac{D(z)+d/K_2(z)}{P_0(z)+dI/K_2(z)} .
\]
The denominator is separated from zero, and p(z)-omega I is about
-.597079. Define U on all eight physical rows by the original P
formula above with (4), **including** the b_z mu_z addend at z.
The Gaussian identity ensures the pure residue prescriptions at a,b;
(1) holds by the old gate and the displayed omega. The four original
paired equations follow by reassembling the three cardinal tests and
L. The six pure equations and five safe equations are also replayed.
Scale v so that its penultimate entry is -lambda_i T_i²/2.

For clarity about the chronology, there is a real source that
disappears on *all seven nonterminal raw rows*. Take the linear
combination of the two modes giving f=X-z, and the seventh-grade
source polynomial h=-X J5. It has the correct values on all five
old sites and differs from their cardinal lift by K times an affine
polynomial. At a nonterminal off-site node t the same Gaussian
rule gives G(t)=P0(t)/D(t); none is a root of D here. Thus U on
that mode is K2(t)D(t)(t-z)=t J5(t). At the retained row the
mode is zero by f(z)=0=mu_z on that mode. The corrected source
is therefore supported at the terminal; there it is genuinely
nonzero. Also the continuous third primitive of h has zero output
because J5 is orthogonal to (1-X)² for X(1-X).

The script solves 19 independent real linear equations for the 28
strict entries of B, setting free variables to zero: thirteen entries
of the two raw covectors lambda B=lambda T and
lambda T B=lambda T²/2+v, and the two remaining cubic-word
rows on each of three generators. These generators are K, XK, and
the old cardinal lift of the modal affine f=1; with the preceding
invisible source they span the entire seventh-grade scalar/mode space.
For a source (h,m), write its corrected column as E h+U m; the two
cubic-word conditions are lambda T² B on that column equals the
integral of T³h/3, and (lambda TB)B equals the integral of T³h/6.
Their other generator holds exactly, since the raw last column of B
vanishes. The resulting raw-to-old part is the actual table row
\((I_t-B E)D_{11}+U_{t,1}q_A+U_{t,2}q_B\), with I_t integration
from zero. All 19 padded rows are different.

## What the completed tableau proves

The [dense-six recurrence proof for order ten](../erk12-f11-dense-six-five-eval-actuation-order10)
applies with the actual two discrepancies instead of one per bad site.
Briefly, once a child has size at least six it is unique through order
ten. If its ideal stage polynomial minus the old decoder is h, the
parent's corresponding error is m J h+k, where m is the product of
the smaller child primitives. In the raw corrected column the parent
is m(C)B times the child's corrected column, plus E k and m(C)U
times the child's two contrast coordinates. At every old bad site
k(s)=m(s)mu_s times those coordinates, and k vanishes at 0,y.
Hence the scalar and six pure moments integrate every canonical term;
the cost-two safe/cardinal tests annihilate its noncanonical remainder
(up to one extra leaf is needed through order ten). At cost three the
bottom has size seven and the two displayed cubic-word rows suffice:
a terminal mark reduces to the cost-two marked case, and outside
integration uses lambda B=lambda T. Lower grade-six inputs are exact.
These are algebraic identities at the prescribed root. Independently,
the direct ordinary rooted recursion checks all 1,205 elementary
weights through order ten and separates 959 failures at size eleven
for **this** chosen B. None of the stronger grade-twelve marked tests
alone proves order eleven or twelve.

Use Python 3 and python-flint; set RK_RESEARCH_DIR to the repository's
ai-generated/research directory for out-of-tree replay.

    sha256sum -c MANIFEST.sha256
    python3 -B check.py | cmp - check.log
