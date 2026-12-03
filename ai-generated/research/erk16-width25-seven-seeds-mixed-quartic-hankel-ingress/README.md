# Quartic mixed nine-pool fit: a three-node Hankel reconstruction

In the original strictly explicit width-25 order-sixteen
chart of
[first contrast leakage](../erk16-width25-seven-seeds-rank-four-first-leak-required/README.md),
use the same \(f_7=7,f_8=10\), seven reflected seed labels,
rank-four blind carrier, six distinct actual contrast labels,
nine signed nonzero \(yb\)-pools, and actual contrast origin.
Assume that the actual \(Q\) has degree four and the
degree-eight beta hull belongs to the **mixed** pencil,
meaning its \(J_6\) coefficient in the basis
\((YJ_7,J_7,J_6)\) is nonzero.
The cubic and reducible hypotheses are discussed separately
in public proofs; this is an exact algebraic reduction for
the remaining quartic case, not its exclusion.

The Hankel reconstruction below works over every field
where \(16!\ne0\). The subsequent monic \(J_8,J_9\)
recurrence calculation is used over characteristic zero
or \(103\); no transfer is presumed to every paid
characteristic, since these extra orthogonal bases use
further denominators.

## 1. Exactly three actual providers and a unit Hankel matrix

The five nonorigin true contrast labels are outside
the reflected endpoints. The other three nonzero
\(yb\)-pool labels are exactly distinct roots of \(Q\).
Write \(a,b\) for the last two physical true contrasts
in reflected orientation, and \(Z_3\) for the monic
hull of the other three nonorigin true contrasts.
Let
\[
 \begin{split}
 R(Y)&=Q(Y)(Y-a)(Y-b),\\
 M_j&=I_{0,1}\bigl(Y(1-Y)R(Y)Y^j\bigr),\qquad 0\le j\le7 .
 \end{split}
\]
These are genuinely paid by the original \(yb\)
moments through degree fourteen: divide out the
one \(Y\) in the integrand to apply the \(yb\)
rule. The factor \(1-Y\) kills the original
endpoint pool, \(Q\) kills all three missing
pool labels, and \((Y-a)(Y-b)\) kills both marked
contrast pools. Thus the signed quadrature
for \(M_j\) is supported at **exactly** the three
roots of \(Z_3\). Each resulting physical
pool weight is nonzero: its original \(yb\)-pool
is nonzero, its clock is not \(1\), it is not
\(a\) or \(b\), and \(Q\) is nonzero at every
true contrast.

Consequently the leading \(3\)-by-\(3\) Hankel
matrix \(K=(M_{i+j})_{0\le i,j\le2}\) has
nonzero determinant \(\Delta\); its determinant
is the product of those three weights times
the squared Vandermonde. The true \(Z_3\)
is uniquely reconstructed by solving its
first three monic moment equations. Equivalently
take the Cramer numerator
\[
                  Z_3^\sharp
                   =\Delta Y^3+z_2^\sharp Y^2
                                    +z_1^\sharp Y+z_0^\sharp .
\]
The coefficients are cubic in the true fit
coefficients at fixed \(a,b\), and the two
remaining moments, for \(j=3,4\), are the
degree-four residuals
\[
               \sum_{k=0}^3 z_k^\sharp M_{j+k}=0,
                     \qquad z_3^\sharp=\Delta.
\]
Unlike an arbitrary Hankel nullvector,
the monic normalization here is earned
from the actual signed three-node support.

## 2. Exact mixed splitting equation

The monic hull \(F\) of all eight nonendpoint
\(yb\)-pools is a genuine beta polynomial
\(YJ_7+\mu J_7+\eta J_6\), with \(\eta\ne0\).
The three missing roots of \(Q\) are their
monic cubic, times a nonzero affine factor
\(Q=q_4(Y-\xi)M_3^{\rm miss}\), with \(q_4\ne0\).
Thus
\[
            H^\sharp=R Z_3^\sharp
                     =q_4\Delta\,(Y-\xi)F .
\]
The two residuals in Section 1, together
with the three equations solved to build
\(Z_3^\sharp\), put \(H^\sharp\) in the
span of \(J_5,\ldots,J_9\), i.e. orthogonal
through degree four for the weight \(Y(1-Y)\).
Write \(h_j^\sharp\) for its five Jacobi
coefficients; its leading \(h_9^\sharp=q_4\Delta\)
is nonzero.

For clarity write the monic \(F=J_8+sJ_7+tJ_6\),
where \(t=\beta_7+\eta\). The needed monic symmetric
recurrences are
\[
    YJ_n=J_{n+1}+\tfrac12J_n+\beta_nJ_{n-1},\qquad
       (\beta_6,\beta_7,\beta_8)=(4/65,21/340,20/323).
\]
These are checked exactly by Rodrigues in the replay.
Write \(z=1/2-\xi\). The normalized four trailing
coefficients \(h_j=h_j^\sharp/h_9^\sharp\)
of \((Y-\xi)F\) are
\[
     h_8=s+z,\qquad h_7=\beta_8+s z+t,\qquad
     h_6=\beta_7s+t z,\qquad h_5=\beta_6t.
\]
Thus \(t=h_5/\beta_6\), and \(t-\beta_7\ne0\)
is precisely the mixed-pencil condition.
Put \(T=h_5^\sharp/\beta_6\), and set
\[
 E=T-\beta_7 h_9^\sharp,\qquad
 D=h_6^\sharp-\beta_7 h_8^\sharp,\qquad
 L=h_7^\sharp-\beta_8 h_9^\sharp-T .
\]
In actual coordinates \(E\ne0,\ D=zE\), and the
entire extra split condition is the homogeneous gate
\[
                  L E^2-D(h_8^\sharp E-Dh_9^\sharp)=0 .
\]
Conversely, in coefficient space with \(E h_9^\sharp\ne0\),
this identity recovers the displayed factorization by
\(z=D/E,\ s=h_8-z,\ t=T/h_9^\sharp\).
This algebraic converse does not recover which factor
belongs to a particular physical contrast or prove
that a reconstructed scalar packet is an actual tableau.

The two reconstructed Hankel residuals and this exact
cubic condition on the coefficients of \(H^\sharp\)
avoid projecting a large degree-six multiple-root
discriminant. They can be combined with the two
actual last and one prior masked reverse equations,
using the previously normalized \(S_j,U_j\) reverse
plane. They also preserve the distinction between
leading Hankel \(\Delta\ne0\) and the mixed pencil
guard \(E\ne0\).

In the more restricted
[exact-ninth cancelling two-site cell](../erk16-width25-seven-seeds-first-nine-radau-gate/README.md),
the separate earned Radau gate may be tested on the
first genuine forward mark \(u\); \(1-u\) is a root
of the same reconstructed \(Z_3^\sharp\). That
retains a true scalar root condition, but no
complete elimination of the resulting system
is asserted here.

Run the exact rational recurrence and homogeneous
identity check with Python and python-flint:

    python3 replay.py
