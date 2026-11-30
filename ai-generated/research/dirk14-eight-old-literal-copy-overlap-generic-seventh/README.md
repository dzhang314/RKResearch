# Generic exact seventh, and three genuine controls for the joint scalar ninth

This upgrades the fixed-\(r,u\) moving-head slice to
a genuine open real family keeping the **actual** joint
nine-row 108 reads and exact signed scalar geometry.
It does not pay an actual tenth row, make a full tableau,
or improve an ordinary DIRK stage bound.

## Exact generic moving-head divisions

Let the third, fourth and sixth normalized physical
clocks be independently variable \(r,u,w\).
The actual no-self fifth from the
[moving fifth proof](../dirk14-eight-old-literal-copy-overlap-moving-fifth/README.md)
is \(z=-ru(r+u)/(r^2-4ru+u^2)\), with both actual
marked and scalar conditions enforced.

With the same actual sixth cardinal rows and \(a_1=6h\),
the remaining sixth condition \(A h=Qh\) is a genuine
quadratic in its physical diagonal \(d\). Work in
the quadratic quotient over \(\mathbb Q(r,u,w)\)
defined by that literal equation, not by a stationary
rational specialization. The executable verifies
all 54 original low scalar and marked reads through
the first six rows in this tower and interpolates
the true moving \(C,R\).

Choose a no-self seventh. On the first six real
labels let \(L_1\) be the shared site's cardinal,
\(p_0,p_1\) interpolate the actual \(h,Yh\) inputs,
and put
\[
 D(t)=6-\mathcal T_t(L_1),\qquad
 \mathcal T_t(f)=\lambda[f]_3+P(t)[f]_4+C(t)[f]_5 .
\]
The actual seventh row has six taps
\(JL_i(t)+h\,\mathcal T_t(L_i)\), where
\(h=JL_1(t)/D(t)\). Its two true remaining reads
have numerators
\[
 E_j=D Jp_j+JL_1(\mathcal T(p_j)-q_j),\qquad (q_0,q_1)=(Q,R).
\]
In the **generic** coefficient tower the executable
checks the full exact divisions of both original
numerators by \(t^2(t-r)(t-u)(t-z)(t-w)\).
The two quotients have degrees two and three.
Writing their coefficients as \(p_2,p_1,p_0\) and
\(q_3,q_2,q_1,q_0\), the checked coefficient identity is
\[
   p_2^2\,q(t)=p(t)\{q_3p_2\,t+q_2p_2-q_3p_1\}.
\]
Thus the true quadratic quotient of \(E_0\) also
pays the entire original \(E_1\), not just a projection.
At \((r,u,w,d)=(3/2,2,6/5,-9/50)\)
its nonzero leading coefficient and normalized
coefficients specialize to the established
\(315t^2-46762t+78708\) branch.

The arithmetic uses FLINT compiled multivariate
polynomials as exact rational numerators and
denominators, with every exact polynomial division
checked. Quadratic inversions only use a separately
nonzero base-field norm. The result is a characteristic
zero coefficient identity; no interpolated numerical
sample or modular test is used.

## Actual real specialization at the joint scalar ninth

At the
[certified joint ninth and scalar root](../dirk14-eight-old-literal-copy-overlap-nine-scalar/README.md)
the local \(w=w(\theta)\) derivative is strictly near
\(3.17669719\), the original sixth self derivative
\(200d-135w+84\) is strictly near \(-122.62895242\),
and the live seventh leading coefficient is bounded
away from zero. The fixed-\(r,u\) moving slice already
guards the smaller seventh root, all divisions, and
the actual marks at this point. These original real
formula guards are open, so the true sixth radical and
smaller seventh branch extend analytically in
\((r,u,w)\) near this fixture. The generic algebraic
identity of the two literal residuals then applies
there. This argument uses the continuous original
formulas, so no pole is introduced by a removable
rational-field representation of their coefficients.

The eighth's \(E_1-vE_0\) pivot and plus radical and
the ninth four-affine Cramer solve are the same guarded
original constructions, now with analytic inputs.
The joint-nine common root already gives an invertible
three-variable derivative in \((\theta,\xi,s)\)
by its strict contraction estimate.
The nonzero \(w'(\theta)\) transports this to an invertible
derivative in \((w,\xi,s)\).
The real implicit-function theorem therefore gives
an **open three-parameter family with independent
actual clocks \(r,u,v=v_8\)**, while solving \(w,\xi,s\)
so the true ninth and both scalar equations remain
paid. Its four simple filler roots and all strict
old/weight/restore guards persist locally. This
gives real degrees of freedom for the unpaid later
gates, not a claim that they have a joint zero.

## Replay

With python-flint and SymPy available:

    python3 -B replay.py | diff - replay.txt
    python3 -B real_check.py | diff - real_check.txt
    sha256sum -c SHA256SUMS

The algebraic replay uses only the small polynomial
library from the paid-high reverse predecessor.
The real replay additionally uses the exact jointly
certified ninth and its chronological predecessor chain.
