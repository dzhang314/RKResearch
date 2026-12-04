# A collision with an adjoint invariant clock is necessary in the four/three chart

**Theorem.** In the real ordinary ERK12 width-nineteen aligned
late-surplus full-spread \((f_5,f_6)=(5,7)\) one-escape
\((r,q)=(4,3)\) chart, let \(u,v\) be the two proper fixed failures
in physical reflected coordinates, \(\alpha=1-c_{18}\) the
backward defect clock, and \(\xi=2t\) the doubled clock. Necessarily
\[
       \alpha=\xi\qquad\text{or}\qquad
       \{u,v\}\cap\{\alpha,\xi\}\ne\varnothing .                   \tag{1}
\]
There is **no** hypothesis on \(c_6,c_7\). In particular, at a
regular double with \(\alpha\ne\xi\), the backward defect clock
must be one of the two proper fixed failures. This does not raise
the unrestricted real lower bound.

The [exact primitive obstruction](../erk12-nineteen-late-surplus-four-three-rigid-tail-exclusion/README.md)
already proves (1) when \(c_6\ne c_7\). For equal abscissae there is
a shorter obstruction: the physical third adjoint simultaneously
needs at least twelve nonzero entries and at least eight zeros.

Indeed, suppose the two invariant clocks are distinct and neither is
a proper fixed failure. The
[rigid-fibre theorem, parts 1 and 2](../erk12-nineteen-late-surplus-four-three-rigid-two-failure-tail/README.md)
gives exactly ten distinct nonzero-read labels for \(\mathbf g\).
At the doubled label there are three nondirty physical peers:
two have amplitude \(T\), with opposite nonzero ordinary weights;
one is the exceptional scored model peer of amplitude \(\pi(\xi)\).
**All three have nonzero \(g_i\)** by \(Tg_i=B_iw_i\) and
\(B_i=b_i\) on this fibre: the two nonmodel amplitudes are \(T\ne0\)
and the model peer is scored. Thus ten labels require at least
twelve physical nonzero reads.

On the other hand the following six physical entries of \(\mathbf g\)
are zero and distinct:
1. Original 1 and 2, where the forward cubic head vanishes and
   \(B_iw_i=Tg_i\) globally when \(\alpha\ne\xi\). This identity
   is the off-double corrected square and the actual \(b_iw_i=Tg_i\)
   at the double (the backward defect is zero there).
2. The one ordinary-scored, zero-adjoint witness at each of \(u,v\),
   from the [live-square theorem](../erk12-nineteen-late-surplus-four-three-live-square/README.md).
   Both are pure-six-zero, hence occur no earlier than 9 by the
   [original two-tap path](../erk12-nineteen-nonneutral-four-three-pure-six-zero-path/README.md).
   Both precede the fifth reverse-scored receiver in physical order.
3. Original 18, the first backward quadratic-defect pivot, and
   original 19, the backwards terminal. The true third adjoint
   vanishes there. These are not the two fixed witnesses.

It remains to consider \(c_6=c_7\). The true
[first-six](../erk12-nineteen-nonneutral-four-three-first-six/README.md)
and [seventh-row](../erk12-nineteen-nonneutral-four-three-seventh-row/README.md)
identities give **two different physical pairs of nondirty rows**,
4,5 and 6,7. Each pair has equal abscissae and unequal cubic
amplitudes. Neither pair can lie on \(\xi\): the first doubled
measurement and its exceptional model repeat both occur physically
later than the fifth reverse score, hence later than 7. They already
occupy two of the only three nondirty doubled peers, leaving at
most one for the first seven stages. On every off-double
nonzero-\(g_i\) row the live square forces the same amplitude
\(\pi(1-c_i)\) at a given abscissa. Consequently at least one
member of **each** unequal-amplitude pair is another zero of
\(\mathbf g\). These two are distinct and none is among the six
already counted. Eight zero reads would leave at most eleven
nonzero entries, contradicting the required twelve.

The small replay enumerates the integer-position census; the
rooted-tree identities and the distinct-clock branch are pinned
separately. The argument asserts nothing about an invariant
collision left by (1).
