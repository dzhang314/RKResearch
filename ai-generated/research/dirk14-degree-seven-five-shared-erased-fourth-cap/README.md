# The fourth-proper erased helper cannot pay the original third marked read

This excludes ordinary order 14 in the literal
five-proper-shared two-print 12+8 fold of the
[usable-donor ledger](../dirk14-degree-seven-five-shared-usable-donor-lemma/README.md)
with the unique erased new weight at the **fourth proper
reverse row**. All three appended old labels are allowed
at the erased coordinate, with all actual old chronological
orders. The residual at the erased coordinate is live as
required by that ledger; hence the raw \(H=D_2\) is
diffuse. This does not address fifth-proper erasure or
the all-live diffuse case; it is not a stage-count bound
outside the stated fold.

## What the literal fourth helper adds

There are three earlier live proper shared coordinates
\(s,t,u\); the erased fourth proper is \(z\). The scalar
first-off donor lemma forces these early rows to be
shared, not off. Normalize the clock units by \(1/s\),
so the earlier scalar donor hull at the helper is
\(P=X(X-1)(X-\tau)(X-\upsilon)\), where
\(\tau=t/s,\ \upsilon=u/s\), and write \(\zeta=z/s\).

The true shared spaces \(W_{11-i}=H P_i\), \(0\le i\le3\),
follow from the full-support clock-pad flag even at zero
physical weight. Thus the actual cubic and quartic ratios
\(D_3/H,D_4/H\) are affine and quadratic, respectively.
Call them \(k_3,k_4\) in normalized clock units.
The first proper row is the trapezoid, with ratios
\(3/2,9/5\). Let \(I_t=s^3/h_r(t)\) and
\(I_u=s^3/h_r(u)\) be the two live reciprocal heights.
The true second-row scalar donor hull and its \(X\)
multiple give
\[
\begin{aligned}
 k_3(\tau)&=1+\tau-\tau^3(2-\tau)I_t/12,\\
 k_4(\tau)&=(1+\tau)k_3(\tau)-\tau
                   -\tau^4(5-3\tau)I_t/60.
\end{aligned}
\]
At the original third row the actual \(P\)-read gives
\[
 k_4(\upsilon)=(1+\tau+\upsilon)k_3(\upsilon)
               -(\tau+\upsilon+\tau\upsilon)-J_4 I_u,\qquad
 J_4=\upsilon^3[-\tau/6+(1+\tau)\upsilon/12-\upsilon^2/20].
\]
These calibrations determine the affine \(k_3\) and
quadratic \(k_4\).

The true erased row's *weighted scalar donors* are
only \(0,1,\tau,\upsilon\): its physical self can be
nonzero, but its physical input weight is zero. Its
raw \(D_0,D_1\) are zero and its raw \(H_z\) is live.
Applying the very same vanishing \(P\) therefore
requires
\[
      k_4(\zeta)=(1+\tau+\upsilon)k_3(\zeta)
                         -(\tau+\upsilon+\tau\upsilon).
\]
This is **affine in \(I_t,I_u\)**. It uses the true
raw fourth ratio and neither divides by the erased
weight nor prescribes any of its marked taps.

## The actual inverse-height controls

In the earlier cardinals put \(K(X)=X Q_{\rm off}(X)\)
and \(L_i=W_iQ'(X_i)F_i\) for the actual unscaled old
sixth print values. The two inherited \(L_i\) are zero;
the first two appended old \(L_i\) are known from the
actual first-nine inverse and the true earlier-clean
proportionality tap. They are live and distinct in all
assignments. Only the final appended old label \(f\)
has an unconstrained print amplitude so far.
The genuine cardinal identities give \(b=L_z\), and
at any live share \(x\),
\[
       I_x=\frac{6K(s)}{K(x)}\,\frac{b-L_x}{b-L_s}.
\]
If \(z=f\), write the last factor as
\(1+\alpha(L_s-L_x)\), with \(\alpha=1/(b-L_s)\):
the two live reciprocal heights are affine in this
one parameter. If \(z\ne f\), \(b\) is fixed by its
known old print. When \(f\) is later than the helper,
both heights here are known. When \(f=s\), the two
heights are proportional to the one inverse denominator
\((b-L_s)^{-1}\). Otherwise \(f=t\) or \(u\), and the
height on its own site is the single free reciprocal.
These alternatives include every assignment of the
actual first three live clocks; no guessed old amplitude
is used to reject a legal fourth row.

At completely split prime 3203 all the original
second-old pivots, old guards and relevant denominators
are live. For the 4320 fully prescribed heads, the
true fourth scalar equation is already nonzero. On the
remaining 21600 heads its coefficient of the one scalar
control is a unit. It determines the two reciprocals,
which are also units. Therefore the actual first three
literal shared rows are determined through their
causal scalar degrees.

## The independently required original read fails

Build the true second \(P_2\) row with its recovered
quadratic excess. The actual first and second
\(A_rh_r/h_r\) values calibrate its affine law.
Build the original third \(P_3\) cardinal row with
its recovered quadratic excess and \(k_3(\upsilon)\)
cubic ratio. Its **actual** \(A_rh_r\) must agree with
the calibrated affine law times its live height.
This is a separate original marked condition,
not part of the erased scalar calibration.
It fails in all 21600 cases at the same complete
split place. The finite free ordered-root transfer
used in the earlier timing proof therefore excludes
all 25920 real heads, not just heads rational modulo
3203. No division by an unguarded leading coefficient
or appeal to failed numerical root fitting is used.

## Exact replay

The executable uses the pinned original old source
and explicitly computes the old second adjustment,
retains the full scalar chronology count, and checks
both the fourth scalar and true third marked gates.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
