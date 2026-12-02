# Full true grade-five scalar rank forces a midpoint collision in the off-mesh F9 splice

This is a necessary-test obstruction for the guarded literal
20-stage, off-mesh half-terminal F9 architecture of the
[exact rational order-eleven tableau](../erk12-f9-offmesh-half-terminal-eleven).
It allows arbitrary real regular taps and signed scalar
weights under the stated true-source hypotheses. It does
not exclude the lower true scalar rank branch or a different
20-stage architecture. In particular no unrestricted
ERK12 bound changes.

## Assumptions

Use the actual nine-stage forward decoder of degree at most
four, with actual size-at-most-five truth and literal
evaluation and incoming identities at \(X=0,\rho/2,\rho\),
where \(\rho\ne0\). The actual source spans are
\[
  H_6=K_\rho\langle1,(2X/\rho-1)^2\rangle,\qquad
  H_6+H_{7,\mathrm{eligible}}=K_\rho P_3,\qquad
  K_\rho=X(X-\rho)(2X-\rho).
\]
Eligible means all children have size at most five. These
are true properties of the pinned F9 source, and remain
true under nonzero scaling. The only two scalar labels
at forward contacts are the last two actual reverse
receivers, \(k=1-\rho/2,1\). The other forward contact
\(a=1-\rho\) is **off** the eleven-label scalar mesh.
The nine other receivers are called regular, with last
actual regular label \(v\). All scalar labels are distinct,
with nonzero bare cardinal numerators \(g_i\). The actual
scalar weights \(\lambda_i\) integrate degree eleven,
with no sign or interior assumption.

The actual causal reverse matrix is \(L\) in physical
clock \(T\). Its old block consists of a literal origin
and one nonzero Euler, with equal signed old partners
and the equal-clock matching gauges. The positive and
negative old rows give identical original word profiles
before folding, so their contributions cancel. For
word inputs, the scalar effective old Euler column is
the collapsed column on these equal actual histories.
Assume there is a genuine pure old correction among the
nominal-zero words of length at most five. It is zero
on all regular receivers and nonzero on the old Euler.
Neither old origin contributes to these nonconstant tests.
The actual tails \(k,1\) are never earlier donors to
regulars. The displayed order-11 tableau already has the
pure correction \(LT-T^2/2\), up to scaling.

Finally, assume the genuine nominal-zero through-five
inputs on the regular sites contain all \(p(T_i)/\gamma_i\)
for \(p\in P_4\), where
\(\gamma_i=g_i(T_i-a)\) up to one common normalization.
Correct any old Euler value using the true pure old
direction. This is an actual input-span assumption, not
a bound on the dimension of a formal polynomial model.

## From original trees to the actual highest weighted primitive

Let \(E_9\) be the monic nodal of the nine regular labels.
The actual scalar weights satisfy
\[
             \lambda_i K_\rho(1-T_i)
                  =-2g_i(T_i-a)/E_9'(T_i).
\tag{1}
\]
It follows by factoring the two omitted mesh labels out
of the true cardinal denominators. The causal reverse
defect of a genuine word \(W\) is its actual value minus
the corresponding continuous primitive/clock word value.
Assume ordinary order 12. For length \(2\le j\le5\)
its defect multiplied by \(\gamma_i\) is necessarily
the evaluation of a polynomial of degree at most \(j-1\).

To see this without an assumed higher scalar model, use
the one-large-child expansion on literal rooted trees.
A reverse word beginning with \(L\) is realized as a
linear combination of actual leaf-and-unary contexts
of grade at most \(j\), since \(T=1-X\); each block
\(L X^m\) attaches one actual root and \(m\) leaf
siblings. The word is applied to the actual constant
input. The order identity for that context and each
eligible bottom of size up to \(12-j\) pairs its source
against the word defect, modulo internal terms. All
internal coefficients are genuine
\(h_{\rm parent}-X^m I h_{\rm child}\), up to nonzero
sibling constants; division by \(K_\rho\) is exact
because their **actual** values vanish at all three
forward contacts. The quotient has degree at most
\(2+m\) because the leading nominal terms cancel, and
the decoder has degree four. By induction, an internal
length \(\ell<j\) has regular multiplied defect degree
at most \(\ell-1\) (constant and length-one defects
vanish); \(\ell+m\le j-1\) makes the product degree
at most \(j\le5\), less than leading degree 8 in
(1). It vanishes. The continuous terms cancel by
Fubini with each integrand of degree at most eleven.
The equal old signed pairs cancel on the actual words.
Terminal scalar \(k,1\) contribute no term in (1).

The true eligible bottom sources through size \(12-j\)
span \(K_\rho P_{8-j}\). The first two source degrees
are the true ranks in the assumptions; at each larger
bottom size \(n\ge8\) a pure bush has nonzero degree
\(n-1\), because the decoder has degree four. It vanishes
at the three actual contacts, and gives the one new
quotient degree \(n-4\). Orthogonality to \(P_{8-j}\)
in the leading pairing (1) gives exactly \(P_{j-1}\):
this space is in the annihilator by degree, and their
dimensions agree by distinct-label Vandermonde rank.
Words beginning with a clock prefix follow from the
previous bound by multiplication by \(T\). This
also covers the induction base, where \(L1=T\).

At length six, choose size-six genuine bottoms. The
internal budget is now \(\ell+m\le5\), so the same
induction makes each paired term have degree at most six.
The remaining necessary test, by linearity for any true
through-five input \(W\) (and its continuous nominal
polynomial \(W_{\rm nom}\)), is
\[
          \sum_i\lambda_i h(1-T_i)
                (LW-I_T W_{\rm nom})_i=0,\qquad h\in H_6.
\tag{2}
\]
Earlier lengths are included by the induction. This
derives (2) from original rooted orders, rather than
adding it as an optional numerical check.

## Exact polynomial and midpoint constraint

Write \(a_0(i)=\lambda_i K_\rho(1-T_i)\) on regulars.
For \(h\in H_6\) define the actual backward covector
\(\xi_h=(\lambda_i h(1-T_i))_i L\), reduced by the equal
old pairs. The pure old correction in (2) kills its
effective old Euler component. Applying (2) to the
corrected regular inputs \(p/\gamma\) for \(p\in P_4\)
therefore shows that
\(\xi_h(i)=a_0(i)Q_h(T_i)\) on regulars, where
\(Q_h\in P_3\). Indeed interpolate \(\xi_h/a_0\) on
nine regular labels and use (1): the annihilator of
\(P_4\) is \(P_3\) by the same degree and dimension
argument. Every \(a_0(i)\) is nonzero by the distinct,
off-mesh and cardinal guards.

By strict chronological causality, the last regular
\(v\) is unused by every earlier regular row. Both
later scalar rows \(k,1\) have zero source weight for
every \(h\in H_6\). Thus \(Q_h(v)=0\). Put
\[
   U_h(T)=K_\rho(1-T)Q_h(T),\qquad J_h(T)=I_{1-T}h.
\]
For \(W=T^j,\ 1\le j\le5\), the genuine pure terms
of (2) yield \(\int_0^1 T^j(U_h-J_h)=0\). Both sides
first reduce to true degree-eleven quadrature: on the
left \(3+3+j\le11\), on the right
\(\deg h+j+1\le11\). Fubini, or one integration by
parts, then gives the displayed integral. The actual
upper old Euler coefficient is already zero; the old
origin is killed by the positive power.

The polynomial \(U_h-J_h\) has degree at most six and
vanishes at 1. Divide by \(T-1\). Its remaining
orthogonality is to \(P_4\) with positive continuous
weight \(T(1-T)\). Thus
\[
       U_h(T)-J_h(T)=d_h (T-1) J_5(T),
\]
where \(J_5\) is the monic Jacobi orthogonal polynomial
for weight \(T(1-T)\). The uniqueness and dimension
statement uses the continuous positive Gram form,
**not** the signs of the scalar masses.

For \(h_0=K_\rho\) and \(h_1=K_\rho(2X/\rho-1)^2\),
direct exact integration gives, with \(w=X/\rho\),
\[
   I_X h_0=\rho^4 w^2(w-1)^2/2,\qquad
   I_X h_1=(I_X h_0)\{1+8w(w-1)/3\}.
\tag{3}
\]
At actual midpoint \(T=k\), \(U_h(k)=0\),
\(J_{h_0}(k)\ne0\), and \(J_{h_1}(k)=J_{h_0}(k)/3\).
The common Jacobi factor at \(k\) cannot vanish, and
\(d_{h_1}=d_{h_0}/3\). Consequently the linear
combination \(U_{h_1}-U_{h_0}/3\) equals
\(J_{h_1}-J_{h_0}/3\) identically.
At \(T=v\) both \(U\) values vanish by the original
causal column. But \(X=1-v\) is neither \(0,\rho/2,\rho\).
In (3) the residual equals
\((I_X h_0)(8/3)(w-1/2)^2\), which is nonzero.
This contradiction proves the full-rank veto.

In particular the elementary identity at the off-mesh
\(a\) would require \(J_5(a)=0\), but this is not
needed for the final contradiction. There is no
unexamined real branch at a Jacobi-root collision:
midpoint and last regular cannot coincide by the
literal mesh guard, and \(v=a\) is forbidden precisely
because the full forward horizon is off mesh.

## Actual rank-loss requirement for the one-cubic chart

In the nearby rank-three quartic model with genuine
polynomials \(F,G\) of degrees 2 and 3 and with quartic
span \(\langle F,TF,G\rangle\), true clock marking
guarantees \(FP_2+GP_1\) among actual through-five
regular profiles. If \(\gcd(F,G)=1\) this sum is
direct by polynomial divisibility and degree, and
hence contains all \(P_4\). Therefore the displayed
veto reaches the verified rational order-11 fixture
and every continuation with that **actual** rank and
coprimality. A rank-three chart that avoids this
argument must have a genuine common factor, or drop
one of the two leading degrees. Further genuine
length-five words may still raise the rank and must
be checked separately. The next lower-rank chart
is not declared feasible by this necessary condition.

## Replay

Only Python 3 standard-library rational arithmetic is
used. When running outside the repository, set
RK_RESEARCH_DIR to canonical ai-generated/research.
The replay checks the exact primitive formulas,
the actual scoped fixture's source/rank bridge,
and all literal relevant context budgets. No floating
root finding or Lean dependency is used.

    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log
