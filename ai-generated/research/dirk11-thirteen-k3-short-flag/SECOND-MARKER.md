# An independent exact second-ghost marker on the D360 branch

The existing [D360 two-root projection](../dirk11-thirteen-weighted-first-two-ghost-degree360/)
says the genuine second quadratic has the same two roots $r,s$ as
the $\Gamma$ contact. It does **not by itself** say that the independent
second-power $V$ read at $s$ holds. Here is a separate exact resultant
certificate for that read. The other exact proof of the weighted
moments does not require this additional marker.

Use the notation of the [compact second marker](../dirk11-thirteen-invisible-weighted-first-k3-marked/).
All sample polynomials are taken in the four-dimensional algebra
$K[X]/T_4$, $T_4=(X-1)S$. A barred symbol denotes the unique
representative of degree at most three *after division by $P_g$*
in this algebra. For example, $\overline H_c=A_3$ and
$\overline\delta-\varepsilon A_3=\Gamma$.
Let $M=I(X^2P)$, $\Lambda=\overline M-\nu A_3$ and define
$$
 \mathcal H(X)=X^2B(X)-(X+r)C(X)
                  +(r-1)(X-1)\kappa K_0(X)-\Lambda(X).
$$
$K_0$ is quadratic, so this is a cubic. At the genuine first ghost
$\mathcal H(r)=0$ by the first cubic and the choice of $\nu$
(also verified in the compact algebra replay). The desired extra
identity is $\mathcal H(s)=0$.

Put $D=p+6$, $H=12[p^2(s_2-p)-(p+6)s_0]$, $\Pi=DP$, and define
the polynomial affine in $r$
$$
 U_r = H B(r)\big[(X-1)I^2\Pi-2I^3\Pi\big]
                       -H(r-1)I^3\Pi .
$$
The four ordinary sample identities imply the polynomial identity
in $K[X]/T_4$
$$
 B(1)\mathcal H P_g
   = U_r/(DH)-(1-r)\lambda\delta+B(1)\nu H_c .
$$
One may simply check it by clearing the stated denominators:
[audit_small.py](audit_small.py) does so generically for the old
cubic coefficients with their one conditional equation, not at
specialized roots. At our pair $r,s$ the evaluations of
$\overline\delta$ are proportional to those of $A_3$. Therefore,
with $A_3(r)\ne0$, the target $\mathcal H(s)=0$ is equivalent
to the determinant of the two evaluations of $A_3,\overline{U_r}$
at $r,s$ being zero.

## Shorter proof from the existing ordinary squared-diagonal identity

There is also a direct way to read the earlier [squared-diagonal
identity](../dirk11-thirteen-weighted-first-second-ghost-zero-diagonal/)
**in the opposite direction**, without the new norm below. To avoid
confusing a clock with a slope, write $t_0=(r-1)/B(r)$, put
$L_2=(X-1)B-(1+t_0)C$, and let $D_L=L_2/(X-r)$. In the rank-four
sample algebra the earlier exact polynomial identity is
$$
 P_g(X-r)D_L^2=U_\\delta\\,\\delta
                 +U_F[(X-1)I^2P-(2+t_0)I^3P],
 \\quad U_F=1-\\ell t_0+[X^2]L_2 .
$$
Its only first-driver relation is the first cubic after the change
$r=(1-\\mu t_0)/(1-\\ell t_0)$, with denominators live on this
branch. The ordinary quotient identity just above expresses
$\\mathcal H$ as $\\rho$ times the barred bracket plus a linear
combination of $\\overline\\delta,A_3$, with $\\rho=B(r)/B(1)$.
Thus $(X-r)D_L^2$ is a combination of
$\\Gamma,(U_F/\\rho)\\mathcal H,A_3$ with coefficient one on
the indicated marked term. All degrees are at most three, so this
is literal polynomial equality, not just equality at the four
samples. At $r$ the left side and both marks vanish, whereas
$A_3(r)\\ne0$, so the last coefficient is zero. At $s$ we know
$D_L(s)=\\Gamma(s)=0$. Since $U_F\\equiv288\\pmod{331}$ on the
pinned branch, this gives $\\mathcal H(s)=0$ exactly. This use of
the older polynomial identity does not assume that the candidate is
an actual order-eleven tableau; it uses no order condition. The
new norm below is an independent check on this decisive implication.

## Division-free projection

Use the same deflated complementary minors of multiplication by the
cleared $P_g$ as in the old projection, now with $H_c,U_r$ as the
two right-hand sides. If $w_{ij}$ are the resulting six minors,
the determinant divided by $s-r$ is encoded by
$$
 w_{01}l_2^2-w_{02}l_1l_2+w_{03}(l_1^2-l_0l_2)
       +w_{12}l_0l_2-w_{13}l_0l_1+w_{23}l_0^2 .
$$
Here $l_i$ are the coefficients of the genuine second quadratic,
so $r+s=-l_1/l_2, rs=l_0/l_2$. This is the previous divided
difference, with a new right-hand column. Each minor is now affine
in $r$ and each $l_i$ is also affine in $r$; call the resulting
polynomial $P_3(r)$ (degree at most three). The determinant factors
removed in this construction are the same nonzero four-sample
guards as in the earlier projection. In particular $r\ne s$,
the second leader and $A_3(r)$ are nonzero at the pinned residue.

With exact rational-polynomial arithmetic the independent
[projection replay](project_second_marker.py) computes
$$
       \operatorname{Nm}_{a,p}\operatorname{Res}_{3,3}(F^\#,P_3).
$$
Here $a$ satisfies the monic ordinary quartic, $p$ its monic
conditional cubic, and $F^\#$ is the genuine first-ghost cubic
before dividing by its leader. The numerator in the separately
normalized $z,J_4(z)$ denominator representation is nonzero, has
degree **2396**, and is **exactly divisible by D360**.
The denominator is prime to D360. A full, fixed-cap Sylvester
determinant retains potential leader losses.

## Why this is the very same algebraic branch

Divisibility alone does not identify the desired tuple. At $109$
take the simple D360 root $z=43$. In the full residue cubic/quartic
tower, take successive gcds:
* the ordinary quartic with the $p$-norm of the marked resultant:
  $a+13$;
* the $p$-cubic after $a=96$, with the relative marked resultant:
  $p+48$;
* the first cubic at $(96,61)$ with the new marked polynomial:
  $r+55$.

All gcds have degree one, all three roots of their respective
triangular defining polynomials are simple, and both polynomials
in the final Sylvester determinant have degree three in this residue.
The old first-contact wedge gives the same final gcd $r+55$;
$(a,p,r)=(96,61,54)$ is precisely the earlier pinned
[degree-one place](../dirk11-thirteen-weighted-first-two-ghost-degree360/).

For clarity, extend this place to an algebraic closure. Because the
exact outer norm vanishes, some root of the monic ordinary quartic
kills the inner norm, and some root of the monic $p$-cubic above it
kills the relative resultant. Their monic equations make both roots
integral at this place (the ordinary leader is a unit). The first
two gcds force their indicated residues. The exact first cubic
therefore has a *unit* leader, so the vanishing resultant supplies
a common **finite** root $r$, integral at this place. The last gcd
forces its residue. A simple residue root has at most one integral
lift, even in an algebraic extension of the local field: the divided
difference of two such roots reduces to the nonzero derivative.
Apply this successively to $a,p,r$. The branch satisfying the new
marker is thus exactly the already reconstructed branch. The guarded
wedge and the compact identity yield $\mathcal H(s)=0$ in
characteristic zero. This is not an inference from modular
vanishing of the marker.

Replay with SymPy and python-flint 0.9.0 in this directory:

    python3 -B project_second_marker.py --exact
    python3 -B project_second_marker.py --prime 109 --sample 43
    python3 -B audit_small.py
