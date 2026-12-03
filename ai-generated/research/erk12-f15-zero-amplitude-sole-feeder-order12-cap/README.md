# Two literal root leaves rule out zero lower amplitude with a sole off-old feeder

Take the literal degree-eight F15+4 attachment
with nine actual old evaluations, a degree-eight
decoder true through size six, two independent
actual lower primitive polynomials, and the
original degree-eleven scalar rule and offsite
degree-two cardinal actuator construction.
The raw clocks are distinct \((a,b_*,s,1)\),
with \(a,b_*,1\) off the old evaluation set.
The raw \(s\) is an arbitrary-column true
old contact, its own actuator is zero, and
its **sole** live raw input is from the
strictly earlier \(b_*\). The first adjoint
is canonical and the nonzero second deviation
is supported only at this \(s\).
Assume both reflected lower amplitudes are
zero. Ordinary order twelve is impossible
in this precise chart. This separate
argument is not the
[live-amplitude safe-eight obstruction](../erk12-f15-live-amplitude-sole-feeder-order12-cap).

Indeed, as in the live case, true order
twelve makes the actual raw second deviation
\(\lambda T B-\lambda T^2/2\) kill
\(f_t=\Phi_t^{\rm raw}-ED\Phi_t^{\rm old}\)
through size ten. This uses the true
unary/leaf identity, old scalar bracket
degree at most ten, and the actual
first pure marks. Its support and
the nonzero literal sole feed at
\(s\) give \(f_t(b_*)=0\) through
size nine: for every original unary
root \(f_{[u]}(s)=B_{s,b_*}f_u(b_*)\).
The sole feed is important; no
conclusion about a single feeder
is obtained from an arbitrary sum
of two inputs.

Let \(K_9\) be the monic nodal
polynomial of the nine literal old
evaluation clocks. For a true
size-six original input, all small
subsidiary raw discrepancies vanish,
and the lower contrast values span
both actual lower directions. Its
unmarked parent at \(b_*\) therefore
forces \(V_\alpha^{\rm lo}(b_*)=0\)
componentwise. With one added root
leaf, the exact discrepancy at
\(b_*\) in the same direction is
\[
 b_* V_\alpha^{\rm lo}(b_*)-
                 K_9(b_*)[X^8]L_\alpha^{\rm lo}.
\]
This follows from the literal
degree-eight interpolation of
\(X L_\alpha^{\rm lo}\): the
nominal primitive part is already
within degree eight. Since \(b_*\)
is off the old evaluation mesh,
\(K_9(b_*)\ne0\), and this is a
genuine size-eight tree, both
lower degree-eight coefficients
are zero.

Now use **two** added root leaves
on the same parent. The tree is
of true size nine, and the exact
nominal primitive part still has
degree at most eight. Thus the
remaining physical discrepancy
at \(b_*\) is
\[
 b_*^2 V_\alpha^{\rm lo}(b_*)-
                 K_9(b_*)[X^7]L_\alpha^{\rm lo}.
\]
This is separately zero, so both
actual lower polynomials have
degree **at most six**. The
argument has not assumed an
order-eleven live amplitude or
a particular ratio of \(1-b_*\)
and \(1-a\).

The trusted old origin gives
\(L_\alpha^{\rm lo}(0)=0\).
At the actual true contact \(s\),
\(V_\alpha(s)=0\); at \(b_*\) it
is also zero, and the terminal
unit clock has zero factor \(1-X\).
The zero lower reflected amplitudes
therefore force all reflected raw
moments to be zero, since the only
possible contribution is the
single raw label \(a\). No division
by a pooled mass is used. The
original lower pure conditions
from a size-six child and its
parent plus up to five leaves
pay reflected marks \(j=0,\ldots,4\).
Their nominal polynomial degree
is at most \(6+1+4=11\) by the
two-leaf step, so **the continuous
integral is exact**, irrespective
of the combined degree-twelve
scalar moment. Writing \(L=XG\),
the two actual lower \(G\)'s,
of degree at most five, are
orthogonal to \(\mathcal P_4\)
under the positive real weight
\(X(1-X)\). That nullspace is
the single monic \(J_5\) line.
It cannot contain both independent
lower columns. This completes
the zero-amplitude obstruction.

In particular a degree-twelve
offset condition derived before
the genuine second-leaf test is
not a surviving escape. A literal
old contact at \(b_*\), where
\(K_9(b_*)=0\), or a second actual
raw feed to \(s\) changes the
proof premise and remains outside
this statement.

## Replay

The original degree-eight interpolation
remainders for one and two true leaves
and the exact positive-weight rank
are checked in rational arithmetic:

    set -o pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log
