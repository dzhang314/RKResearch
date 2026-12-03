# F13 singleton offsite nonterminal with old unit: exact fixed-old-set exclusion

Use the original physical F11/F13 decoder hypotheses
of the
[fixed all-contact proof](../erk12-f13-lobatto-all-contact-singleton-fixed-veto).
The raw clocks are distinct and individually live,
with exactly one offsite nonterminal \(a\), and
the unit-clock terminal is an old contact.
The singular lower pair-zero constraints and
Lobatto support have been earned by the
[many-contact proof](../erk12-f13-real-many-contacts-lobatto-support).
The moving branch with terminal itself offsite
is not part of this fixed-old-set result.

Again \(h,e,u,v,a\) are all five distinct roots
of the same continuous-weight Jacobi polynomial,
with \(u\) earlier than \(v\) in the actual old
chronology. Now \(a\) is not an old evaluation;
the seven old sites are \(0,h,e,u,v,1,q\).
The strict actual primitive row at \(e\) gives
\[
 q=I_e(XK_*)/I_eK_*,\qquad
 K_*=X(X-h)(X-u)(X-v)(X-1).
\]
The two original earlier true primitives require
the division-free causal determinant with
\(K_4=X(X-u)(X-1)(X-q)\) to vanish:
its entries are \(I_tK_4,I_t(XK_4)\) for
\(t=u,v\). This is the same literal-column
argument as in the fixed all-contact proof,
not a formal quadrature assumption.

All 120 ordered Jacobi assignments are isolated
and tested independently, with every denominator
nonzero. The causal determinant is always nonzero,
with rigorously separated absolute value above
\(1.28\cdot 10^{-11}\). Thus these fixed old-site
sets fail independently of their later raw taps.
No unrestricted many-contact stage theorem is
claimed.

## Replay

    set -o pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log
