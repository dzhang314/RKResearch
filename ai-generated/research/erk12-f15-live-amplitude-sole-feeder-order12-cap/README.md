# A live lower amplitude forbids order twelve with the sole raw contact feed

Take the degree-eight, nine-literal-coordinate
F15+4 family of the
[original order-eleven reduction](../erk12-f15-two-rough-ordinary11-reduction),
with at least one truthful old contact,
and the literal raw order \((a,b_*,s,1)\).
Here the one raw contact \(s\ne1\) is a
truthful old primitive, with zero actuator
and sole live strict feed from the off-old
raw \(b_*\). Use the original offsite
degree-two cardinal actuators, the
ordinary degree-eleven scalar exactness,
and the first canonical adjoint and nonzero
second deviation supported only at \(s\).
Assume both independent true size-six
lower modes and at least one nonzero
reflected lower amplitude.
Then this family cannot have ordinary
order twelve. The exact
[three-rough 19/11 construction](../erk12-f15-three-rough-physical-eleven)
is a nonvacuity example of these
hypotheses, not a higher-order example.
No restriction outside the stated
literal sole-feed chart is proved.

Let \(f_t=\Phi_t^{\rm raw}-ED\Phi_t^{\rm old}\)
be the true raw discrepancy. The degree-eleven
scalar rule and genuine first pure moment
let one subtract the original
unary/leaf identities at order twelve.
Explicitly \(b^{\mathsf T}(1-C)A\Phi_t
 =b^{\mathsf T}(1-C)^2\Phi_t/2\)
for \(|t|\le10\). The degree-eight
old decoded polynomial contributes
scalar bracket degree at most ten,
so its continuous Fubini difference
vanishes. The first pure moment
cancels the six actual primitive
coefficients. Hence the actual
\(d_1=\lambda(1-C)B-\lambda(1-C)^2/2\)
kills all these \(f_t\).
Its sole nonzero component at \(s\)
makes \(f_t(s)=0\) through size ten.
For a genuine unary root, literal
truth on old arbitrary columns and
the sole live physical feed give
\[
               f_{[u]}(s)=B_{s,b_*}f_u(b_*).
\]
Thus the actual raw \(b_*\) is quiet
through size nine.

The true order-eleven implications
in the cited reduction already give
\(V_{\rm low}(b_*)=0\),
\(V_0^{\rm hi}(b_*)=V_1^{\rm hi}(b_*)=0\),
and \(\deg L_\alpha^{\rm lo}\le7\).
The physical size-eight unary feeder
equation for each lower direction is
\[
 V_2^{\rm hi}(b_*)[X^7]L_\alpha^{\rm lo}
       =B_{b_*,a}V_\alpha^{\rm lo}(a).
\]
For a live lower amplitude the right
side is nonzero: the reflected lower
image is the true singleton there,
the individual \(a\)-mass is live,
\(a\ne1\), and the earlier physical
\(B_{b_*,a}\ne0\). Therefore
\(V_2^{\rm hi}(b_*)\ne0\).
Only the actual order-eleven feeder
equation is used here, not an
unpaid formal higher moment.

Now take the literal size-eight bush
\(u\) (seven leaves). Its old and raw
safe profiles are nominal, so \(f_u=0\)
and \(D\Phi_u^{\rm old}=X^7\).
The discrepancy of the *degree-five*
old base decoder on this true input
is \(K_5\) times a monic quadratic:
the five initial physical evaluations
are literal, and its nominal
degree-seven leading coefficient
is one. Thus its actual final four
high contrasts are \({\bf r}_2\)
plus a linear combination of
\({\bf r}_0,{\bf r}_1\). The
unary primitive of \(X^7\)
has degree eight and there is no
\(K_9\) interpolation remainder.
At \(b_*\) the lower modes and
the two safe degree-seven higher
modes are already zero. The actual
size-nine input therefore gives
\[
                   f_{[u]}(b_*)=V_2^{\rm hi}(b_*),
\]
contrary to the size-nine quietness.
This is a literal rooted grade
obstruction, not a comparison of
model-only mode counts or of the
ordinary scalar twelfth moment.

The signed combination of two true
size-twelve residuals for
\(t=[[u]]\) is
\(-r([t,\bullet])-r(t\ \mathrm{with\
two\ added\ leaves})/2\).
It gives exactly \(d_1 f_t\) by the
true Fubini identity and smaller
order conditions. On the exact 19/11
fixture this combination is
\(1.5150821142101778591\cdot10^{-7}\),
confirmed from the two original
trees, not from a nominal fourth
adjoint. The fixture replay is
in its separate literal packet.

## Replay

The short exact script checks the original
grade-ten unary and leaf identity and the
unit coefficient of the safe-eight
\(K_5X^2\) source. For its physical 19/11
fixture binding, run the pinned literal
packet's adjoints.py replay.

    set -o pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log
