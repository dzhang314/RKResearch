# Actual first-two donor rank in the movable-old ERK12 splice

In the real distinct live \(F_8/R_6/S_8\) splice with
nonendpoint truthful old horizon \(r\), let \(\ell,t\) be
the actual first two nonendpoint reverse clocks.
Assume the true old fourth-word plane
\[
 V=\langle S_r(Y),[S_r(Y)(Y-\ell)]'\rangle,\qquad
 S_r(Y)=Y^2(Y-r)^2 .
\]
The six scalar nonendpoints, their masses and \(G_5\) values
are live, and \(\ell,t,r\) are distinct. Both physical
endpoint folds and the genuine forward excess \(H\) of
dimension at least three remain the
[movable-old geometry](../erk12-twenty-f8-movable-old-finite/README.md).
Signed masses and exterior clocks are included.

We prove that **ordinary order twelve in this chart requires
the two actual donor evaluations at \(\ell,t\) on \(V\) to have
rank two**. This closes only the rank-loss branch, for all
physical later positions of \(r\); it does not exclude the
regular scalar geometry or change a stage bound.

## Exact early reduction

In the displayed basis of \(V\) the evaluation determinant is
\[
  S_r(\ell)(t-\ell)S_r'(t)
  =2S_r(\ell)(t-\ell)t(t-r)(2t-r).
\]
The true nonendpoint, distinct-clock guards make every factor
except \(2t-r\) nonzero. Thus rank loss forces exactly \(t=r/2\).

In the original two
[entrance equations](../erk12-twenty-f8-movable-old-finite/README.md)
substitute this true \(t\), before extracting any generic
subresultant. Namely take the unused Jacobi quartic
\[
 M(\ell,r,t)=N_{\rm num}(t)/[(t-\ell)(t-r)]
\]
and the actual second-row primitive debt
\[
 F(\ell,r,t)=
 \{G(\ell)[I_tS_r-S_r(t)(t-\ell)]-G(t)I_\ell S_r\}/(t-\ell).
\]
The original denominators are guarded: nonendpoint distinct
\(\ell,r,t\), the true Jacobi \(d\ne0\), and all live \(G\) values.
After constant rational clearing the two polynomials at \(t=r/2\)
have bidegrees \((4,8),(5,6)\) in \((\ell,r)\).
Their exact \(r\)-resultant has degree 64 in \(\ell\).
The only eligible primitive irreducible label has degree 44;
the other factors divide \(G(\ell)^4\), forbidden by liveness.
The replay checks the full polynomial product and irreducibility
via residue degree profiles.

## An exact place for all 24 possible late orders

At the label's simple place \((29,\ell=27)\), a unit leading
coefficient in at least one actual \(r\)-equation makes \(r\)
integral at every extension of the place. The common residue
factor is \(r-22\), hence \(t=11\). The actual monic nodal
polynomial is
\[
 N(Y)=Y^6+6Y^5+6Y^4+8Y^3+2Y^2+18Y+8\pmod {29}.
\]
It has no endpoint roots or repeated roots, and the remaining
three nonendpoint clocks after \(\ell,r,t\) split over the
quadratic residue extension. All six \(G\) values and the
genuine nodal denominator are units.

The replay evaluates the actual eight-node quadrature
cardinals, then the true quantities
\[
 A=u_1I_\ell S_r,\qquad
 B=\lambda_r[G(r)I_\ell S_r-G(\ell)I_r S_r],\qquad
 \Delta=gA-B(1-r)G(r)
\]
are all nonzero at this place. These guard respectively the
original \(k=B/A\), \(k\ne0\), and the paired last-site
pivot if applicable. This verifies units at the actual
residue geometry without dismissing a collision or a
different old-site ordering.

With the actual \(\ell,t\) first, every possible order of the
four remaining physical labels is one of the 24 permutations
tested, six for each placement of \(r\). For each the replay
uses the original
[moving-spike masks](../erk12-twenty-f8-movable-old-all-positions/README.md)
with the spike **only** at the actual old site and the original
paired receiver correction when it is last. On
\(X(X-1)(X-p)(X-s)\langle1,X\rangle\) it computes the actual
two-row determinant. A rooted order-twelve tableau would force
it zero because \(H\) contains a nonzero polynomial vanishing
at the last two clocks \(p,s\). All 24 determinants are units.
This exact finite-place failure excludes the entire
characteristic-zero label, not a rational point sample.

## Replay

    SYMPY_GROUND_TYPES=flint python3 -B verify.py
    sha256sum -c MANIFEST.sha256

The standalone checker regenerates the polynomial
factorization, the simple place and all original late masks.
