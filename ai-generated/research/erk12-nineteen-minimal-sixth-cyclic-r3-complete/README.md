# Two actual mismatch ends close the cyclic rank-three ERK12 head

**Result.** Real explicit width nineteen, ordinary rooted order twelve,
\(f_5=5,f_6=6\), full nonaligned cyclic
\[
                  W=L_5=\operatorname{Ann}(E_6)=\ell P_5,\qquad
                  \ell=bA-b(I-C)\ne0,
\]
cannot have forward head length \(r=3\). This completes precisely the
rank-three branch of the
[literal cyclic core](../erk12-nineteen-minimal-sixth-cyclic-core/README.md).
It is not a width-nineteen exclusion, nor an assertion about the
noncyclic adjoint or other ranks. The unrestricted real interval stays
**19–21**. The tableau proof is written; the companion stock Lean
module checks the finite coefficient certificate and literal grade caps.

## 1. The two literal mismatches exist and are distinct

Use grade (rooted size minus one), ordinary scalar model equal to the
exact continuous-stage model, and \(J F(X)=\int_0^X F\). The
[true two-donor theorem](../erk12-nineteen-minimal-sixth-cyclic-r3-taps/README.md)
reduces the real \(r=3\) chart to
\[
  U=\langle e_2,e_3\rangle=F_3,\quad
  F_4=U+wP_1,\quad F_5=U+wP_2,\quad F_6=U+wP_3,
  \quad \ell_i w_i=\ell_i P(c_i),
\]
where \(P\) is exactly quartic, \(P(0)b_1\ne0\), \(w\) is gauged to
vanish on the masks, and all active heads \(w_i\ne0\) are \(\ell\)-active
at at least eight distinct **actual** clocks. Here \(e_i\) denotes the
literal original coordinate axis. As in that theorem all of \(F_6\)
vanishes at an off-mask \(w\)-silent site, and \(W\) has no nonzero row
supported on a single numerical clock. No other tableaux widths or
forms of weighted reversal enter.

Let \(g\) have genuine model \(P\), with genuine grade-four column
\(P(c)-w\) cleared at physical 2 and 3 by subtracting true pure vectors
in \(U=F_3\). The fit makes this zero on all active head stages. At
the physical origin its value is \(P(0)\), so the fit gives
\(\ell_1=0\). All other nonzero reads are off-mask, \(w\)-silent,
\(\ell\)-silent, and have \(P(c_i)\ne0\). Consequently their literal
axes and \(e_1\) lie in the actual \(E_6\). Every such nonorigin
mismatch has nonzero individual \(b_i\), since every internal
zero-weight \(\ell\)-silent axis is one of the masks. No two of these
silent off-mask sites can have the same clock, including a possible
second zero-clock site: their full actual \(E_6=P_6(c)+U+wP_3\) reads
would agree and give a forbidden single-clock row of \(W\).

Let \(p_0\) be the true degree-at-most-six model of the grade-six
literal axis \(e_1\). Its anchor is \(p_0(0)=1\).
Its ordinary marked moments through \(P_5\) are
\(\int_0^1 p_0(X)q(X)dX=b_1q(0)\).
On the actual active heads \(p_0\) agrees with \(P\) times a cubic,
by the numerical \(E_6\) decomposition and the zero reads of \(e_1\)
there. The compared degree is at most seven, against at least eight
distinct clocks, so \(P\mid p_0\). More generally the same common
quartic divides the true model \(F_i\) of every one of the literal
mismatch axes \(e_i\), because each has zero numerical read at all
active heads and the same genuine \(E_6\) room. At each nonorigin
mismatch \(p_0(c_i)=0\), since \(F_6\) vanishes there and the literal
\(e_1\) read is zero. Thus there are at most two nonorigin mismatches:
they are distinct nonzero roots of \(p_0/P\) and are not roots of \(P\).

There must be two. If there were zero or one, take \(S(X)\) to be
the product of \(X-c_i\) over those nonorigin mismatches, with empty
product 1. The genuine grade-five \(Cg\) has model \(XP\),
numerical support only on those mismatches (zero at the origin),
and vanishes after pointwise multiplying by the numerical
\(P(c)S(c)^2\). That model has degree at most six, so the total
grade is at most eleven and the true ordinary paired moment gives
\[
                         \int_0^1 X P(X)^2 S(X)^2\,dX=0 .
\]
This is impossible by strict positivity for a nonzero real polynomial.
This is the sole additional ordered-field step in the end argument.

Write \(x,y\) for the two clocks in **physical order of those two
mismatch rows**, not in increasing numerical order. Write \(i_x<i_y\)
for their original stage indices and \(F_x,F_y\) for the actual
models of \(e_{i_x},e_{i_y}\). Both mismatch axes have genuine
grade six, not necessarily five. No restriction on \(x=1\) or \(y=1\)
is imposed.

## 2. Two genuinely paid primitives with different endpoints

At physical stage \(i_x\), all predecessors of \(Cg\) have
zero read, including the two raw masks and the origin. Accordingly
\(A(Cg)\) has zero numerical read there. Its true primitive model
\(J[XP]\) is grade six, and the entire \(F_6\) reads zero there.
Therefore
\[
                              \int_0^x X P(X)\,dX=0.          \tag{1}
\]

For the other end, \(Ae_{i_y}\) has grade seven and model \(JF_y\).
By literal strict triangularity it has zero numerical read up to
and including \(i_y\). There is no support of \(g\) after \(i_y\).
The actual pointwise pair \(g\odot Ae_{i_y}\) therefore has zero
ordinary output, with genuine grade \(4+7=11\). Its model pairing
gives, with each integration over the fixed ordinary unit interval,
\[
 0=\int_0^1 P(X)\left(\int_0^X F_y(T)\,dT\right)dX
   =\int_0^1 F_y(T)\left(\int_T^1 P(X)\,dX\right)dT
   =b_{i_y}\int_y^1 P(X)\,dX.                                \tag{2}
\]
The middle equality is polynomial integration over the unit triangle.
In the last equality the upper primitive has degree five, so this
is exactly the genuine ordinary marked moment of literal \(e_{i_y}\)
through grade \(6+5=11\). Its coefficient is the physical weight
\(b_{i_y}\ne0\), not an adjoint weight or pooled fibre. Thus the upper
primitive on the right is zero. This proof does not infer a pure
defect paid beyond grade six, does not delete any original raw tap,
and does not assume \(0<x<y<1\).

## 3. Exact pencil and degree-preserving certificate

The origin anchor and moments give
\(\int_0^1 Xp_0(X)q(X)dX=0\) for \(\deg q\le4\).
Thus \(p_0\in\operatorname{span}(J_5,J_6)\), where \(J_j\) are
the \(X\,dX\) weighted shifted Jacobi polynomials in the replay.
Since \(P\mid p_0\) and \(x,y\) are two distinct omitted roots,
\(\deg p_0=6\); in particular the fixed \(J_5\) branch is impossible.
If \(J_5(x)=0\), the nonzero coefficient of \(J_6\) would give
\(J_6(x)=0\), impossible by exact coprimeness. Up to nonzero
scale the origin model is therefore \(J_5(x)J_6(X)-J_6(x)J_5(X)\).

For indeterminates \(x,y,X\), define \(R_x(X)\) by division of
that numerator by \(X-x\) (zero remainder identically). Let
\(Q_{x,y}(X)\) be the quotient of \(R_x(X)\) by \(X-y\). At the
actual mismatch clocks, the remainder \(D=R_x(y)\) is zero, and
\(Q_{x,y}\) is a nonzero scalar multiple of the original \(P\):
its leading coefficient is \(1716J_5(x)\ne0\). Take
\[
 I(x,y)=60\,x^{-2}\!\int_0^x X Q_{x,y}(X)\,dX,\qquad
 H(x,y)=60\!\int_y^1 Q_{x,y}(X)\,dX .
\]
These are integer polynomials; \(x^2\) cancels identically in \(I\).
Passing from (1) to \(I=0\) uses only \(x\ne0\).
Equation (2) gives \(H=0\) without cancelling \(y-1\).
Together \(D=I=H=0\) requires both actual resultants
\(\mathcal A=\operatorname{Res}_y(D,I)\) and
\(\mathcal B=\operatorname{Res}_y(D,H)\) to vanish at \(x\).

Here are the degree and coefficient guards:

| polynomial | degree in \(x\) | degree in \(y\) |
| --- | ---: | ---: |
| \(D\) | 5 | 5 |
| \(I\) | 9 | 4 |
| \(H\) | 5 | 5 |
| \(\mathcal A\) | 65 | – |
| \(\mathcal B\) | 50 | – |

The Sylvester degree bounds are \(4\cdot5+5\cdot9=65\) and
\(5\cdot5+5\cdot5=50\). Modulo \(71\) their leading coefficients
are respectively \(12,14\), so both preserve the full degrees
before and after reduction. Their modular gcd is the monic
reduction of \(J_5\), of degree five; \(J_5,J_6\) themselves
remain coprime mod \(71\). Over the rationals, \(J_5\) divides
both resultants: the tops in \(y\) of \(D,I,H\) are
\(1716J_5(x)\) times \(1,30,-137\), respectively, so in both
Sylvester determinants the first column is zero modulo \(J_5\).
The degree-preserving reduction bounds the characteristic-zero
gcd by five (a primitive common factor's leading coefficient
cannot drop), hence the rational gcd is precisely \(J_5\) up to
scale. The exact replay also calculates the rational gcd directly.
Either way the common-root conditions force \(J_5(x)=0\), a
contradiction. No degree, endpoint, repeat-clock or \(y-1\) case
is discarded by this certificate.

Run the exact source with \(\texttt{python3 replay.py}\) (SymPy).
[TailPencil.lean](TailPencil.lean) checks the finite modular
interpolation grid, resultants' residues/degree guards and the
paid grade bounds on stock Lean. The graded tableau deductions
and the characteristic-zero transfer are written here.
