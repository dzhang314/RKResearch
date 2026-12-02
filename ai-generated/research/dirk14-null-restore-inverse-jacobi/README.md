# Inverse Jacobi reconstruction of the scalar hull in the null-restore fold

This is an exact scalar reduction for the outstanding
real 8+12 ordinary DIRK14 search. It does not establish
a new high row or a 20-stage method. The pure late scalar
equations can be solved before assigning either old
physical copy site.

## Exact scalar equivalence

Let $Y_i,h_i$ be $n$ already prescribed nonzero proper
normalized labels and their signed, live heights.
Here $n=6$ after eight literal rows, or $n=7$ after
adjoining the regular ninth target. The single repeated
pair is pooled only for this scalar calculation, with
equal individual weights and the average actual height.
Keep $\eta\ne0$, $X_i=\eta Y_i$ and
$E_Y=\prod_i(Y-Y_i)$, $E=\prod_i(X-X_i)$.
The two fixed numerical labels are $0,1$. Do **not**
assign the other old labels yet. Write the full monic
hull as
\[
 \Omega=X(X-1) E K,\qquad \deg K=d=11-n .
\]
For the moment calculation it is enough to look for
a monic real $K$, all remaining roots and assignments
being separately checked.

Define
\[
 m_j=\sum_i\frac{Y_i^{j+1}}{h_i E_Y'(Y_i)},\qquad
 \beta=U/\eta^{n-2},\qquad
 S_k(\eta)=\sum_{j=0}^k [X^j]G_k\,\eta^j m_j ,
\]
where $G_k$ is the **monic** shifted $(1,1)$ Jacobi
polynomial for the strictly positive interior weight
$X(1-X)$ on $[0,1]$. Equivalently the $m_j$ can all
be multiplied by the same nonzero factor, with the
inverse scaling of $\beta$. The
[division-free cofactor source](../dirk14-null-restore-fifth-delay-confluent-moments/README.md)
provides a suitable common normalization.

The original cardinal numerators at the $n$ actual
contacts are $\int_0^1 \Omega/(X-X_i)$, and are required
to equal $X_i U/h_i$. By evaluating the $n$ cardinal
basis tests for $E$, these equations are equivalent
to
\[
 \int_0^1 X(X-1)K X^j=\beta\eta^j m_j,\qquad
               0\le j<n .
\]
Using $E(X_i)=0$ adds the last test $\int_0^1\Omega=0$
exactly when this equality also holds for $j=n$.
These are the original scalar equations, not trial
weighted moment replacements. The factor $\eta^{n-2}$
comes from the leading scaling of $E'_Y$ and the
physical numerator $X_i$.

Let $g_k=\int_0^1 X(1-X)G_k^2>0$. The scalar equations
in the Jacobi basis reduce to the **necessary and
sufficient** scalar identities
\[
 S_{d+1}=\cdots=S_n=0,\qquad S_d\ne0,\qquad
 \beta=-g_d/S_d,\qquad
 K=G_d-\sum_{k<d}\frac{\beta S_k}{g_k}G_k .
\]
Indeed the left side on $G_k$ is $0$ for $k>d$ and
exactly $-g_d$ for $k=d$, because $K$ is monic.
For $k<d$, orthogonality reads off the written
coefficient. All these steps reverse. In particular
there is no solution at a vanishing amplitude pivot
$S_d=0$. These proofs are purely real and exact.
For $n=6$ there is just the single polynomial test
$S_6(\eta)=0$ with a live $S_5$; for $n=7$ there are
the **three** tests $S_5=S_6=S_7=0$ with a live $S_4$.

When every root of $K$ is real, distinct and disjoint
from $0,1,X_i$, the cardinal weights on the total 13
labels are exact through scalar degree 12; the proved
$\int\Omega=0$ extends through degree 13. Nonzero
individual cardinal numerators and nonzero denominators
must still be checked at every site; the repeated pair
receives two half shares. The actual height values at
additional non-origin new sites are then the same
constant-cofactor values $X U/\int \Omega/(X-\text{site})$.
The two old labels have not been fixed by this argument.

## Old assignment and the actual next-row conditions

Choose two distinct roots $X_b,X_*$ of $K$ for the
second weighted old copy and the last-reverse first
forward restore. Set $s=1-X_b$, $as=1-X_*$. In the
null-restore subfamily the actual old rank orientation
is $G_6(as)=\mathrm{foot}(a)G_6(s)$ with live feet,
where
\[
 \mathrm{foot}(a)=a^4(2a^2-7a+7)/(7a^2-7a+2).
\]
For $u=s,v=as$ with the original denominators live,
the orientation is the symmetric degree-eleven
polynomial test
\[
 \frac{u^4(7v^2-7uv+2u^2)G_6(v)
       -v^4(2v^2-7uv+7u^2)G_6(u)}{u-v}=0 .
\]
The numerator is antisymmetric, so the displayed
quotient is a polynomial, and no distinct-root
factor is discarded. This condition is a test of
an assignment, not existence of a literal old bank.
The old embedding, both true forward restores and
their causal support must still be checked.

For the regular ninth first compute its necessary
normalized clock $t$ and height $h_*=-f(t)/(t-m)$
from the
[actual projected two-gate theorem](../dirk14-null-restore-projected-budget/README.md).
The helper in this leaf implements the same linear
quotient of $fC-(Y-m)Jf$ by the original origin/proper
hull; it uses the live leading coefficient
$[Y^5]f\,[Y^3]C$. Guard all the prior divisors,
$t$, $t-m$, $f(t)$ and separation from the six proper
labels. Apply the $n=7$ scalar reduction to this
adjoined contact, not a freely chosen scalar root.
After assigning two old slots, $X=\eta t$ is one
of the three projected receivers, the other two
coming from the unused roots of $K$. The old
signed receiver determinant $\Lambda(L_3)$ and
the actual remaining coefficient of the projected
input relation must be live as in that theorem.
Only then do the clock/height matches suffice for
the ninth target line. Use the live $P_6+g+h$ square,
including the true projected $Y^6$ output, to obtain
the literal row. Indeed at this forced clock
$f+(Y-m)(h+\kappa g)=0$ on all nine inputs, so the
nine lower columns alone have rank eight, not nine.
Directly verify its remaining unpooled outputs; a
regular ninth additionally needs its actual self
nonzero. The separate zero-self and polar regimes are not
excluded by the regular reduction. Any tenth
compatibility, literal completion and full weighted
ordinary conditions are additional obligations.

The executable checks the exact Jacobi pairings,
the symmetric orientation identity, full rational
inversions at $n=6,7$ (including one negative scale)
and arithmetic reconstruction on the
[existing exact scalar/eighth root](../dirk14-null-restore-fifth-delay-opposite-moved-ingress/README.md).
The rational rule tests the scalar equivalence, not
a new physical reverse prefix.

## Replay

SymPy and python-flint; the actual joined input is
manifest-pinned.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
