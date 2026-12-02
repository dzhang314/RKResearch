# The first rough read in the three-pole pencil is neither zero-clock nor unit-clock

**Result.** In the exact real
[three-pole pencil](../erk12-nineteen-quiet-complementary-three-pole-pencil/README.md)
for the quiet complementary rank-seventeen chart, the actual
first rough clock \(x=c_{11}\) is neither 0 nor 1.
This applies to its three triples with \(i_a\ge13\).
The proof at 1 is a direct real inequality and the proof
at 0 is an exact finite-algebra gate. No other clocks are
excluded, and the two \(i_a=12\) triples are outside its scope.

## 1. A true polynomial for the original left pencil

Use the notation of the cited packet, including \(\mathsf B\)
with off-diagonal \(1/(k-z)\), \(H\) the hull of the four later
honest clocks, and the nonzero left read \(R\) from its (6).
Write \(\lambda=132/\mu\ne0\), and interpolate a degree-at-most-three
polynomial \(P_*\) by \(P_*(k)=H'(k)R_k\) at the four honest
labels. Thus \(P_*(k)\ne0\) at each and
\[
                   \mathsf B^{\mathsf T} R
                               =\lambda(\mathsf D-xI)^{-1} R .
\]
By the ordinary derivative of the scalar Lagrange cardinal, the
\(k\)-coordinate after multiplication by \(H'(k)\) gives
\[
 -P_*'(k)+\frac{2}{1-k}P_*(k)=\frac{\lambda}{k-x}P_*(k).
\]
Indeed the diagonal of \(\mathsf B\) plus \(H''/(2H')\) at \(k\)
is \(2/(1-k)\), by the same explicit fixed differential identity
for \(D\) in the pencil proof.
Since the numerator polynomial has degree at most four and four
roots, this says in the original field that
\[
 (X-1)(X-x)P_*'(X)
     +[2(X-x)+\lambda(X-1)]P_*(X)=\kappa H(X)                   \tag{1}
\]
for some scalar \(\kappa\).
If \(x\ne1\), then \(\kappa\ne0\): were the left identically
zero, its coefficient at the initial order \(m\) of \(P_*\)
at 1 would be its nonzero local coefficient times
\((1-x)(m+2)\ne0\).
It follows that \(P_*\) is genuinely cubic and \(\lambda\ne-5\)
by the leading coefficient of (1). Its values at 1 and \(x\)
are nonzero by evaluation of (1), using \(H(1)H(x)\ne0\).
These extra statements distinguish the exactly collapsed \(x=1\)
case below.

For the true quadratic transport \(\mathcal T\) of the parent
packet, insert its normalized fixed inverse matrix to remove the
unneeded primitive denominators. Up to the common nonzero
scalar 132, the actual operator on numerical honest site vectors is
\[
 \mathcal T_0
   =\operatorname{diag}\big(P_*(k)/(k-x)\big)\,
            \mathsf B^{-1}\,\operatorname{diag}\big(1/P_*(z)\big).
                                                                  \tag{2}
\]
All divisions hold on actual honest sites.
Equation (2) follows directly from
\(S_{kk}=x_k^2 H'(k)/U(k)\),
\(R_k=x_k^2 n(k)/U(k)\) of the actual pencil;
the factors \(x_k^2,U(k)\) cancel.
In particular the two genuine polynomials
\(\mathcal T_0(X-x)\) and \(\mathcal T_0((X-x)^2)\) lie
in \(P_2\) and must have the **common actual root** \(\rho\ne x\).

## 2. Unit-clock exclusion without a modular calculation

If \(x=1\), evaluate (1) at 1 to get \(\kappa=0\), since \(H(1)\ne0\).
Cancel one factor \(X-1\); this gives the identity
\((X-1)P_*'+(2+\lambda)P_*=0\).
Comparing powers of \(X-1\) shows
\(P_*(X)\) is a nonzero multiple of \((X-1)^m\)
for some \(m\in\{0,1,2,3\}\) (with \(\lambda=-(m+2)\)).
The multiple cancels in (2). Write \(t=X-1\),
\(S_1=\sum_{k\in\mathcal H}(k-1)\),
\(S_2=\sum_{k\in\mathcal H}(k-1)^2\).
For a scalar table \(q\), the exact \(\mathsf B\) action can be
written
\[
        (\mathsf B q)_k
            =\frac{2}{1-k}q(k)
                         -\sum_{z\ne k}\frac{q(z)-q(k)}{z-k}.
\]
Consequently
\[
 \mathsf B{\bf1}=-2/t,\quad
 \mathsf B t=-5,\quad
 \mathsf B t^2=-4t-S_1,\quad
 \mathsf B t^3=-3t^2-S_1t-S_2 .                                \tag{3}
\]
All equalities in (3) are actual four-site table identities.
As \(\mathsf B\) is invertible and \(t(k)\ne0\), they determine
the indicated inverse reads.

For \(m=1\), (2) applied to \(t\) equals \(-t/5\), since its
inner read is \(1\).
For \(m=2\), it applied to \(t\) equals \(-t/2\), since the
inner read \(1/t\) advances to \(-1/2\).
For \(m=3\), it applied to \(t^2\) equals \(-t^2/2\) by the
same inner read. In each case its only possible root is 1,
contrary to distinct actual \(\rho,x\).

For \(m=0\), solve the two inverse reads in (3) and divide
by \(t\) as prescribed by (2). This gives
\[
 \mathcal T_0 t=-t/4+S_1/20,\qquad
 \mathcal T_0 t^2=-t^2/3+S_1t/12+S_2/15-S_1^2/60 .
\]
These are true quadratic-or-lower polynomials: the four exact
fixed values determine them. At the only possible common root
candidate \(t=S_1/5\), the second value is
\((5S_2-S_1^2)/75>0\).
Here \(S_2>0\) and \(S_1^2\le4S_2\) because there are four
real sites. This last flow uses the ordered real field,
and closes \(x=1\) in its entire stated scope.

## 3. Zero-clock exclusion in the complete monic quartic algebra

For \(x=0\), the exact pencil implies
\[
                \mathsf D\mathsf B^{\mathsf T}R=\lambda R .
\]
Let \(\chi\) be the monic characteristic polynomial of this
fixed four-by-four matrix and let \(r(\lambda)\) be column zero
of \(\operatorname{adj}(\lambda I-\mathsf D\mathsf B^{\mathsf T})\).
The exact replay below proves that **each** \(r_k\) is a unit in
the whole quartic algebra at a complete split prime, hence each
is a nonzero value at any actual root of \(\chi\).
In particular the original eigenvalue has a nonzero
three-by-three cofactor and the eigenspace is exactly one
dimensional; the adjugate column is a representative of the
actual \(R\)-line. This does not assume simple eigenvalues.
The choice of zero-th column may be made in any ordering that
matches the selected split residue orientation.

Compute the two four-site outputs of (2) on \(X\) and \(X^2\),
using \(P_*(k)=H'(k)r_k(\lambda)\).
Their genuine interpolated degree is at most two from the
actual preserved \(P_2\). Equivalently in any specialization
in the quartic algebra, the exact adjugate eigenvector identity
at \(\chi=0\) and the same barycentric \(P_2\) argument give
that degree bound. Thus the padded \(4\times4\) Sylvester
determinant of the two quadratic tables is a necessary
zero at the hypothesized actual eigenvalue.

[replay.py](replay.py) checks all original denominators at the
chosen split prime, the four adjugate-component inverses in
\(\mathbf F_\ell[\lambda]/(\chi)\), and the two cubic
interpolation coefficients as a cross-check.
The final padded determinant is a unit in the full algebra
in all five \(p\)-residue cases; the products of its degree-four
norms are **47** modulo 181 and **366** modulo 479.
The monic \(\chi\) is finite free over the local ring of the
fixed clock field at any extending place; determinant units
lift to the original algebra (also when it is reducible).
All five \(D/132\) roots reduce distinctly, so this test covers
every actual chronological orientation, with no separate
assumption of an irreducible \(\chi\).
The actual rough time \(\rho\) is not reduced.
It would give a common real root of the two true quadratics
and force the padded determinant to vanish, contradiction.

This excludes the two endpoint clocks for the mandatory first
rough tap in the three-pole pencil. It does not assume any
other actual raw time is an endpoint, nor does it remove a
complete remaining physical tuple or prove a new width bound.
