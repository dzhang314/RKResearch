# Seven literal reverse rows and an exact signed scalar rule on the quartic null-restore bank

This is a real **strict scalar attachment** for the
[genuinely quartic eight-old bank](../dirk14-eight-old-quartic-nonpromoting-single/README.md).
It pays the actual old-scale orientation, degree-thirteen scalar
quadrature on thirteen distinct numerical labels, the two true
initial forward restore rows at their assigned physical clocks,
and all nine reads of seven actual reverse rows. The two forward
and seven reverse rows occupy disjoint portions of the twelve-new
chronology. This is not a complete width-twenty tableau or an
ordinary order-fourteen result.

## A live old orientation on the smaller eighth-clock embedding

Use the smaller old $z$ root in $(.15,.16)$ and the null
old-unit forward clock $a=1/2-\sqrt2/8$.
The actual rank-four residual space $Z_7$ vanishing at either
integrated old copy has its three-dimensional subspace $U'$
vanishing at $a$. The verified pair $\sigma,(xF)'$ in $U'$
has both primitive values at $1,a$ zero. To extract a third
direction, start with the actual recorded rooted residuals and
subtract an exact multiple of the known member $x^2\sigma-L_7$
with nonzero value at $a$ (where $L_7$ is the distinct old hull).
Some resulting $p\in U'$ has nonzero primitive foot. On the
selected embedding both $\lambda_1=Jp(1)$ and
$\lambda_a=Jp(a)$ are strictly live.
This is extracted from actual old rooted vectors, not stipulated.

Let $G_6$ be the monic shifted Jacobi polynomial for weight
$X(1-X)$ on $[0,1]$, and let $J_6$ be the monic one for $X^2$.
The exact identity
\[
           \int_X^1 J_6(t)\,dt=(1-X)G_6(X)/7
\]
is checked in the replay. With $x$ the old unit clock,
$X=1-sx$, the necessary old orientation is
\[
        G_6(a s)/G_6(s)=\lambda_a/(a\lambda_1).
\]
Indeed the derivative subspace of $\Phi P_4$ for
$\Phi=x(x-1)(x-a)$ is exactly the common kernel of
these two primitive feet on $P_6$. Adding $U'$ contributes
the one checked pair of feet. This is the geometry condition
for the [projected higher pairing](../dirk14-null-restore-projected-budget/README.md),
not the high receiver equations themselves.

The target ratio is strictly between $a^6$ and $1$.
For $s=-t<0$, positivity and symmetry of the six simple
Jacobi roots show that $G_6(-at)/G_6(-t)$ is a strictly
decreasing product of $(at+u_j)/(t+u_j)$, with all
$u_j>0$. It runs from $1$ to $a^6$; hence there is a unique
negative scale. Strict original signs at $(-.265,-.264)$
and the nonzero derivative certify the used simple root
by interval bisection. Both individual feet are live, and
the two exceptional reflected labels obey
$1<X_*=1-as<X_b=1-s$.

## A genuine signed scalar attachment at fixed old scale

Use the seven physical low rows from the
[exact repeated-pair entrance](../dirk13-eighteen-repeated-pair-real/README.md),
including its first guarded marked fifth proper contact.
Their actual normalized clocks begin $0,1,7/5,1,14/11,-3/10$,
then the selected fifth proper $v$. The original two rows at $1$
have opposite $g$ and equal physical weights, so their pooled
height is half the second true $h$ value.
The independent actual row solve checks all 63 scalar and marked
reads, including both nonpolynomial marks at the seventh.

Let the five proper normalized support values be $Y_i$, with
actual pooled heights $h_i$. Put $E_Y(Y)=\prod_i(Y-Y_i)$,
$X_i=\eta Y_i$, $E(X)=\prod_i(X-X_i)$, and
$W=X(X-1)(X-X_b)(X-X_*)$.
For a monic quartic $L$ and constant cofactor numerator
$U=\eta^3\alpha$, the desired signed attachment is equivalent to
\[
 \int_0^1 W L X^j
     =\alpha\eta^j m_j\quad(0\le j\le5),\qquad
 m_j=\sum_i\frac{Y_i^{j+1}}{h_i E_Y'(Y_i)} .
\]
The first five equations are precisely the five assigned cardinal
integral conditions. The last is equivalent to $\int WLE=0$
after using the other five, since $E$ is monic degree five
and vanishes on the assigned sites. This is a lifted moment
condition, not merely a numerical fit of separate heights.

The $4\times4$ Gram on $P_3$ for $W$ is strictly invertible
because $-W>0$ on $(0,1)$; this uses the actual exterior old
placement above. Solve the first four equations to express
$L=L_0+\alpha V_\eta$ with $L_0$ monic and $V_\eta\in P_3$.
The last two equations become
$\alpha A_j(\eta)=C_j$ for $j=0,1$,
where $C_0=-\int W L_0X^4=-\int W L_0^2>0$.
The exact linear elimination polynomial
$C_1 A_0-C_0 A_1$ has opposite signs in $(.2745,.2747)$
and a simple selected real root there. On this root
$A_0$, $\alpha$, and $U$ are strictly live. The four
filler roots have strict independent brackets near
$.09364,.31102,.59511,.85462$ and are all simple.
All thirteen label gaps and all cardinal masses are
strictly nonzero.

For $\Omega=W E L$, the thirteen actual scalar weights
are the true degree-twelve cardinal integrals. Since
$\int\Omega=0$, they are exact through degree thirteen.
At the ten distinct proper new labels (including the
null site) let $K$ be their hull. The true pooled
height-weight product is
$U/[B_2(X_i)K'(X_i)]$ with $B_2=(X-1)(X-X_b)$.
This kills $B_2P_8$ exactly by the degree-eight
cardinal identity; the origin height is zero.
The two actual equal shares at the repeat are both live.
This binds the already paid reverse rows to the signed
rule, without asserting any yet unassigned late row.

## The actual forward restore slots on the same rule

Assign $X_*$ to the first forward new row, and the
largest unused filler root to the second. The old-unit
clock of the latter is $(1-X_{\mathrm{fill}})/s<0$,
and its actual $\sigma$ pivot is strictly live.
The literal folded rows at both positions use normalized
diagonal $1/10$ at the double null, and the exact
$J\sigma/\sigma$ at the second position, with earlier tap
$1/7$, scaled by the true old $s$. Their physical row sums
and actual restore identities are checked. Both slots are
outside the seven paid reverse rows. No hypothetical
rank on a future eighth reverse row is claimed.

## Replay

With SymPy and python-flint:

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py | diff -u expected.txt -
```

Exact equality follows from the isolated old and scalar equations,
the literal finite solves and the pinned chronological identities.
The outward arithmetic checks roots, nonzero pivots, signed masses,
and every scalar and marked read on those physical rows.
