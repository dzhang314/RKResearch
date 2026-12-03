# A quartic gives the next true contact payments, but the fixed causal fibre fails

For the new [five-evaluation-contact F11+8 tableau](../erk12-f11-dense-six-five-eval-actuation-order10),
keep the old head, scalar clocks and weights, and the
canonical first weighted row \(\lambda B=\lambda T\).
Allow both old contact actuator columns and every strict
scalar tap to change. The six pure marked moments on
each actuator are imposed (they are necessary through
ordinary order twelve). We identify all **moment-rank
two** possibilities for the next exact contact
conditions and check that the fixed scalar mesh has
no completing causal rows in this chart. This is not
a fixed-*head* or unrestricted nineteen-stage veto:
moving the scalar mesh, rank drop in the stated moment
system, and a noncanonical first weighted row remain
outside this argument.

## 1. Why the next original tests have a quartic solution

Keep the notation of the positive tableau, in particular
the five-site and three-site polynomials \(K_5,K_3\),
the two nonliteral primitive sites \(a,b\), their old
ordinary weights \(b_s\), their degree-four cardinals
\(\ell_s\), and the raw nodal \(N\). The pure six
moment rows are
\(\lambda C^jU_s=b_s s^j\) for \(0\le j\le5\).
They come from the original marked unary parent of a
size-six child and the two independent actual old
primitive responses, with the old contact contributions
subtracted. The old source rank is checked directly.

Let \(\delta=\lambda TB-\lambda T^2/2\).
The true safe sources, with all children of size at
most five, vanish at the five old evaluation sites.
The original safe size-seven rank is two, so they
fill \(K_5P_1\); the successive size-eight and size-nine
bushes give their new leading powers.
The ordinary cost-two reads consequently require
\(\delta E(K_5P_3)=0\). There is at most one size-six
child in each of the other eligible roots of the
relevant sizes. On an old bad contact its actual root
defect is \(s^m R_s(\Phi_6)\), and on the raw rows
the actual response is \(C^m U_s R_s(\Phi_6)\)
for \(m=0,1,2\). Subtracting the already paid
\(K_5P_3\) part gives the additional true equations
\[
        \delta\bigl(s^m E\ell_s+C^m U_s\bigr)=0
                       \quad(s=a,b,\ 0\le m\le2).
                                                                \tag{1}
\]
The last raw clock is 1. On the last raw column
\(\delta=0\); on the penultimate it is the negative
of \(\lambda T^2/2\). Leading interpolation on the
eight raw sites gives a polynomial \(p_3\in P_3\) with
\[
  \delta_i=\frac{p_3(c_i)}{K_5(c_i)N'(c_i)},\qquad
                             p_3(1)=0 .
\]
The penultimate guard makes \(p_3\ne0\).

The pure six moments mean there is a degree-at-most-two
polynomial \(P_s\) for each contact with
\[
  (c_i-s)\lambda_i N'(c_i)U_{i,s}=P_s(c_i),
                        \qquad P_s(s)=-b_s N(s)\ne0 .
\]
Indeed one particular solution is raw cardinal evaluation
at \(s\) divided by the ordinary raw weight, and the
homogeneous two-dimensional remainder has affine
numerator over \(\lambda_i N'(c_i)\).
Subtracting \(s\) times a smaller equation from the
next in (1) gives the common moment kernel
\[
        \sum_i \omega_i P_s(c_i)
         =\sum_i c_i \omega_i P_s(c_i)=0,\qquad
        \omega_i=\frac{\delta_i}{\lambda_i N'(c_i)} .
\]
In the stated rank-two case this kernel is a line:
\(P_s=-b_s N(s) P/P(s)\) for a common \(P\in P_2\).

For \(G\) interpolating \(G(c_i)=\lambda_i K_5(c_i)N'(c_i)\),
define \(Q\) to interpolate \(p_3P/G\) on the eight
raw nodes. The two leading coefficients are zero by
the moment kernel, so \(\deg Q\le5\).
Moreover \(Q(1)=0\). The exact scalar quadrature gives
\(\int_0^1 K_5 Q P_1=0\) by leading interpolation of
\(p_3P\). For the remaining \(m=0\) identity at contact
\(s\), leading interpolation gives
\[
 \delta E\ell_s=-\frac{p_3(s)}{K_5'(s)N(s)},\qquad
 \delta U_s=\frac{b_s Q(s)}{P(s)} .
\]
Using scalar quadrature on \(\ell_s Q\), the sum in
(1) is zero exactly when \(\int \ell_s Q=0\).
The span of \(K_5P_1\) and the two cardinals is exactly
\(K_3P_3\). Thus up to a scale \(Q\) is given by
\[
               Q(1)=0,\qquad
               \int_0^1 K_3 Q\,P_3=0 .
\]
Writing \(Q=(X-1)Q_4\) with monic \(Q_4\), the original
four-by-four integral matrix is invertible on this
mesh, as checked outward. It gives the unique line
for \(Q\), not a small numerical fit.

Consequently the product \(p_3P\), up to scale, is the
polynomial \(\Phi=(GQ)\bmod N\). It has degree five
on this exact mesh and contains \(X-1\).
The remaining quartic has four simple real roots,
with four disjoint rational brackets near
\(.14421,.32707,.41365,.46241\).
Every regular split takes the factor \(X-1\) and
two of the four roots for \(p_3\), and the complementary
pair for \(P\). There are exactly six such splits.
Its scale is fixed by the actual penultimate \(\delta\).
All guarded splits **do** pay all six pure signed
and all three corrected contact rows. The proof
above is reversible when the guards hold, or the
same follows directly by leading interpolation.

## 2. What fails on the fixed physical mesh

Consider either actual cost-three rows
\(\lambda T^2B\) or \((\lambda TB)B\). Their canonical
models are \(\lambda T^3/3\) and \(\lambda T^3/6\),
respectively. Their deviations must kill \(E(K_5P_2)\)
and the two true corrected contact rows with \(m=0,1\).
These are the actual size-seven/eight gates.
For the row with two physical primitives, subtract
the intervening contact-zero bracket from the true
one-primitive parent read; it is already paid by (1).
This gives the same tested rows rather than a guessed
extra order condition.

On each quartic split the exact tests have rank six.
Both \(\delta\) and \(C\delta\) (coordinatewise clock
mark) kill them by the preceding degree-two-contact
phase. They are independent, so the two cost-three
deviations must each be \(\delta\) times an affine
polynomial. Their values at the last two **nonunit**
raw donor columns determine these affine polynomials:
at the penultimate actual donor the only receiver
has \(T=0\); at the preceding donor the \(\lambda T^2B\)
read is exactly \(T_{\rm penult}\) times the
\(\lambda TB\) read, while \((\lambda TB)B\) is zero
on that column. All divided deviation coordinates
are outward nonzero.

At the next earlier donor (the fourth from the end),
the only two nonzero reflected receiver clocks
determine the relevant tap from the original
\(\lambda TB,\lambda T^2B\) equations. The original
\((\lambda TB)B\) value must equal that tap times the
one remaining nonzero \(W_1\) receiver weight.
All six exact corrected-contact splits violate this
equality on the fixed scalar mesh: five positive
and one negative residual, each magnitude above
\(10^{-8}\). No other causal column can change that
test. This is a fixed-mesh exclusion only under the
pinned first-row and regularity hypotheses, while
the four-root corrected phase is a positive
exact ingredient for moving meshes.

The source coefficient prescription is pinned.
Run Python 3 with SymPy and python-flint, setting
RK_RESEARCH_DIR for an out-of-tree replay:

    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log

This is written exact mathematics and outward
literal algebra arithmetic, not a Lean endpoint.
