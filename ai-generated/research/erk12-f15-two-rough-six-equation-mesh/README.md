# A certified interior mesh for the two-rough degree-eight continuation

This is an exact positive **six-equation scalar
fixture** in the
[two-rough 15+4 family](../erk12-f15-two-rough-ordinary11-reduction).
It earns both safe-delay singleton payments, the
genuine high midpoint condition and the scalar
compatibility of the lower amplitude. It does **not**
give a complete old causal lower bank, an ordinary
order-eleven tableau, or an order-twelve bound.
The outstanding conditions are stated below.

## 1. Physical scalar gates and the actual old high tap

Let \(T=1-X\), \(I_s f=\int_0^s f(X)\,dX\) and
\(I=I_1\). \(J_j\) denotes the monic Jacobi polynomial
for the positive continuous weight \(X(1-X)\).
Take \(Q=J_5+\beta J_4\). Write \(L_4\) for a monic
quartic with cubic coefficient \(c\), and \(K_5=XL_4\).
Given \((h,e,c,\beta,z,w)\), its other three
coefficients are solved by the exact linear equations
\[
 I_z((X-h)(X-e)K_5)=
 I_z(X(X-h)(X-e)K_5)=
 I_w((X-h)(X-e)(X-z)K_5)=0 .
\]
These are the three real causal self/future
primitive equations for the two truthful horizons
\(z,w\). The checked \(3\)-by-\(3\) determinant is
nonzero. The four roots of \(L_4\), together with
\(0,h,e,z,w\), give nine distinct old labels.
Let \(C_e,C_z,C_w\) denote their genuine old
degree-eight cardinals.

For \(i=0,1,2\) put
\[
 P_i=I_X(X^iK_5)-I_z(X^iK_5)C_z-I_w(X^iK_5)C_w,\qquad
 {\cal F}(P)_j=I(TX^jP)\quad(0\le j\le2).
\]
Before fitting the physical earlier \(e\)-tap,
these are the high primitive polynomials for
the inputs \(K_5X^i\). With one literal earlier
tap \(\kappa q_h\) at \(e\), replace
\(P_i\) by \(P_i-\eta h^i C_e\), where
\(\eta=\kappa K_5(h)\).
This factor comes from the actual old contrast
read \(q_h=K_5(h)h^i\) on that modeled source,
not from a free scalar weight at \(e\).

Set \(S_i={\cal F}(P_i)\), \(Y={\cal F}(C_e)\)
and \(D=S_1-h S_0\).
Compute \(a=D_1/D_0\) and
\(\eta=(S_{0,1}-a S_{0,0})/(Y_1-aY_0)\)
with both original denominators guarded.
Let \(M=S_2-h^2\eta Y\),
\(x_*=(1+a)/2\), and \(A=M_1-aM_0\).
The six original equations are:
\[
\begin{split}
 D_2-a^2 D_0&=0,\\
 S_{0,2}-\eta Y_2-a^2(S_{0,0}-\eta Y_0)&=0,\\
 M_2-(a+x_*)M_1+ax_* M_0&=0,\\
 A Q(a)-(1-a)^2\beta (z-a)(w-a)/(6\cdot582120)&=0,\\
 Q(z)&=0,\qquad Q(w)=0 .
\end{split}
\]
The first two make the two safe modeled
high directions' moments geometric at the
same \(a\). The third is the **signed** high
midpoint condition of the original fourth
adjoint. The fourth is the necessary scalar
compatibility below, not a replacement
for reconstructing the physical low primitive
maps. The last pair is part of the original
system, not a post-hoc nearest-root assignment.

## 2. Why the scalar amplitude equation is the right one

A possible low polynomial \(L=XG\) of degree
at most seven, with lower singleton amplitude
\(\omega=I(TL)\) on marks through degree three,
has monic-Jacobi expansion
\[
 G = d J_6 + \gamma Q+\tau J_4+\omega S_a,\qquad
 S_a(X)=\sum_{j=0}^{3}\frac{J_j(a)J_j(X)}{I(X(1-X)J_j^2)},
 \quad d=[X^7]L .
\]
This is equivalent to the first four reflected
moment conditions by orthogonality. At
either true horizon \(s=z,w\), \(G(s)=0\).
The consecutive Jacobi recurrence gives
\(J_6(s)/J_4(s)=-\beta(s-\frac12)-H_5/H_4\),
where \(H_j=I(X(1-X)J_j^2)\).
The consecutive \(J_4,J_5\) have no common
root, so \(J_4(s)\ne0\).
The Christoffel–Darboux identity and the
previous Jacobi recurrence give
\[
 \frac{S_a(z)}{J_4(z)}-\frac{S_a(w)}{J_4(w)}
    =\frac{(z-w)Q(a)}{H_4(z-a)(w-a)}.
\]
All three clock differences in this equation
are guarded. Subtracting the two old truth
conditions yields the exact undivided identity
\(\omega Q(a)=d\,\beta H_4(z-a)(w-a)\).
Thus the true feeder amplitude
\(A d=(1-a)^2\omega/6\) requires
the fourth displayed scalar equation,
and \(H_4=1/582120\).
For \(\beta=0\) and \(\omega\ne0\) the undivided
identity forces \(a\) to be an actual third
pencil root; that boundary is not used here.
In this fixture \(\beta\), \(A\), and
\(Q(a)\) are nonzero.

## 3. Outward existence and scope

The rational reference center and proof
are frozen. The replay proves a fixed point
of \(X\mapsto X-M^{-1}F(X)\) in the
closed box of radius \(10^{-110}\) in
maximum norm, with exact rational invertible
preconditioner and outward derivatives
on the entire box. The center displacement
is less than \(10^{-215}\) and the
contraction factor less than \(10^{-88}\).
It is a self-map and contraction, so
all six real equations hold exactly at
the resulting point. The numerical
refinement is not used in the replay.

The resulting clocks include
\(h\approx .2843066853,\ e\approx .9643907798,\)
\(z\approx .8998295070,\ w\approx .1844146853,\)
and \(a\approx .7812603855,\ b_*=(1+2a)/3
\approx .8541735903\). All twelve distinct
scalar sites (nine old and three offsite
raw labels \(a,b_*,1\)) are separated by
more than .034. All nonendpoint sites
are interior, the four rough roots are
real and simple by disjoint outward sign
brackets, and the individual listed scalar
divisors have absolute value greater than
\(8.7\cdot10^{-9}\). The actual
\(e\)-tap required by this geometry is
\(\kappa\approx -19.0115491867\), strictly
nonzero. None of these conditions uses
nonnegative ordinary weights.

A complete original-order-eleven candidate
still needs the actual eleven-stage base
decoder and both original lower degree/mark
columns matching this mesh, with strict
primitive chronology. In particular the
first three rough primitive readings of
those lower columns cannot be freely set
by the later \(h,e\) taps. The scalar
fixture proves none of those ingress
equalities, no actual rooted census and
no new method by itself.

## Replay

Python 3, SymPy and python-flint. No
random search or numerical root finder
is used by the checks.

    set -o pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B identity.py | cmp - identity.log
    python3 -B bound.py | cmp - bound.log
