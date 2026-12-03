# Multiple actual F13 raw contacts with at least two preceding offsite clocks

Keep the physical old/source and six-row attachment
hypotheses of the
[paired-rank theorem](../erk12-f13-real-paired-rank-three-necessity).
The six raw clocks are distinct and their individual
output masses are nonzero. At least two raw clocks do
not match any of the seven old evaluation clocks,
and those two offsite rows precede the literal last
raw row. There may be several exact old contacts.
Under these conditions the attachment cannot reach
ordinary order twelve. In conjunction with the
[offsite](../erk12-f13-real-distinct-offsite-complete-veto)
and
[single-contact](../erk12-f13-real-single-old-contact-complete-veto)
closures, this covers up to three arbitrary raw/old
contacts, and also four contacts when the terminal
is one of them. The genuinely fewer-than-two
offsite-preterminal cases, repeated raws, and zero
raw weights remain outside this result.

Use the pure and marked-pair notation \(f_t,V_\alpha,K\)
from the single-contact proof. At any raw/old contact,
literal addition of \(j\) root leaves multiplies \(f_t\)
there by \(c^j\): evaluation of the decoder is exactly
the older physical coordinate, and the actual old and
raw clocks at this pair are the same. This identity
holds on arbitrary original trees. If a covector
supported on \(k\) nonzero contact entries kills
\(f_t\) through size \(G\), then the \(k\) distinct
clock tests \(0,\ldots,k-1\) prove that **each** such
contact has \(f_t=0\) through size \(G-k+1\).

## 1. A causal descent with audited grade budget

In the first-adjoint application let \(G=11\), and
use all six raw coordinates. In the second-adjoint
application let \(G=10\), and omit the strict physical
terminal of clock \(1\). In the latter all the pure
tests use the factor \(1-X\), so that omitted raw
coordinate contributes zero even if it is a contact;
the incoming rows of all other raw stages also have
zero coefficient on it by strictness.

Let \(n\ge2\) be the number of offsite coordinates
in the applicable set, \(m\) the number of contacts.
In both applications \(G=n+m+5\). Suppose a
nonzero actual defect covector is supported only on
contacts and kills the stated \(f_t\) space. Leaf
separation gives a set of \(k\ge1\) contacts with
\(f_t=0\) through \(q=G-k+1\). We maintain exactly
this invariant as the set grows. Since
\(q\ge G-m+1=n+6\ge8\), all four physical
response entries \(V_\alpha\) vanish on these
contacts, by the unary size-six and safe size-seven
test of the single-contact proof.

Take the earliest of the collected contacts,
with actual strictly causal incoming raw row \(B_*\).
The literal unary recurrence gives \(B_*f_t=0\)
through \(q-1=G-k\). If \(B_*=0\), its whole
incoming row is identical to the named older row:
all four \(V_\alpha(*)=0\) give the actual old part
\(I_{s_*}D-\sum_\alpha\mu_{s_*}^\alpha q_\alpha\).
As before this gives the exact all-grade strict
eighteen-stage fold and contradiction. Otherwise
only the \(n\) offsite nodes and **earlier,
not-yet-collected** contacts can occur in \(B_*\).

* If \(k\le m-2\), then \(G-k-8\ge n-1\).
  Safe tests \(E(K\mathcal P_{n-1})\) force
  all offsite entries of \(B_*\) zero by
  Vandermonde, because \(K\) is nonzero there.
  If its remaining earlier support has size
  \(l\ge1\) on contacts, apply literal leaf
  separation to \(B_*\): the newly collected
  contacts are zero through \(G-k-l+1\).
  This is exactly the invariant for \(k+l\),
  since the previously collected contacts
  have the stronger vanishing. The next
  earliest contact is strictly earlier.

* If \(k=m-1\), then \(G-k=n+6\).
  Safe through this size allows at most a
  constant barycentric cofactor on the \(n\)
  offsite entries of \(B_*\), and there is
  at most one earlier uncollected contact.
  In the nonzero offsite case, original lower
  marks \(0,\ldots,n-1\) on these \(n+1\)
  coordinates force one common lower response
  line, including a possible zero coefficient
  at the remaining contact. Delayed marks
  \(0,\ldots,n-2\) force a common two-space.
  Here the lower and delayed sizes are
  respectively \(7+j\) and \(8+j\); the
  safe terms of the marked responses are
  also covered by \(E(K\mathcal P_{n-2})\).
  In the first-adjoint application the full
  lower line contradicts \(I(XG_0^2)>0\) as
  before. In the second-adjoint application
  the pure tests with \(1-X\) make both
  \(h,e\) Jacobi zeros, and the two-space
  is spanned by a nonzero lower response
  and \(EK\): the latter vanishes on the
  contact, pairs to zero for the first
  \(n-1\) marks, but its mark \(n-1\) is
  the nonzero cofactor amplitude.
  This yields the same forbidden h-residue.
  Thus no nonzero offsite cofactor survives.
  If \(B_*\) is still nonzero it is a
  singleton on the earlier contact, and
  the previous separation increases \(k\)
  to \(m\).

* If \(k=m\), then \(G-k=n+5\).
  The earliest contact has only offsite
  predecessors. Safe tests \(E(K\mathcal P_{n-3})\)
  say its \(B_*\) is an affine cofactor on
  the \(n\) offsite nodes, with no safe test
  needed for \(n=2\). If it is nonzero the
  original lower marks \(0,\ldots,n-2\)
  force the product of its affine numerator
  with \(V_\alpha/K\) to be constant.
  Delayed marks \(0,\ldots,n-3\) force the
  corresponding product to be affine; this
  is automatic on two nodes when there
  are no displayed delayed marks. All
  collected contact responses are zero.
  In the first-adjoint application the
  lower line again contradicts continuous
  positivity. In the second, apply the
  nonconstant/constant cofactor argument
  of the offsite closure to these ratios
  and the pure tests with \(1-X\).
  A nonconstant numerator, including its
  possible single literal root, gives the
  span of the nonzero lower direction and
  the constant ratio. A constant numerator
  fixes the extra scalar moment from lower
  pure mark four and gives the forbidden
  h-residue using the affine delayed ratio.
  Thus \(B_*=0\) and the literal fold follows.

This proves that a nonzero such contact-supported
covector cannot occur. At each separation the
chronology and actual row are retained, and the
process uses only the real lower bound after
obtaining an exact literal fold.

## 2. Dispatch of the two actual adjoints

If there are at least two raw/old contacts,
there are at most four offsite raw nodes.
For the first deviation \(d_0\), safe
\(E(K\mathcal P_3)\) kills every offsite entry.
Its contact-supported nonzero alternative is
closed by the descent with \(G=11\). Thus the
first adjoint is canonical and the literal
terminal has clock \(1\). Its raw output mass
is live by hypothesis.

For the second actual deviation \(d\), the
literal terminal entry is zero and its
penultimate entry is nonzero. Omit the terminal
as above. If \(n\le3\) offsite nonterminal
labels remain, \(E(K\mathcal P_2)\) kills all
offsite entries of \(d\) so it is a nonzero
contact-supported covector. The descent with
\(G=10\) gives the contradiction. If \(n=4\)
there is one nonterminal contact. Offsite
entries multiplied by \(K\) form the constant
barycentric cofactor on those four nodes. The
two nonterminal branches of the single-contact
proof apply word for word: live cofactor makes
\(EK\) the independent delayed direction, and
pure-contact deviation forces the real
penultimate row and its affine incoming
cofactor. That proof uses only the four
offsite nonterminals and the one other
nonterminal; whether the omitted \(1\) row
is also a contact has no effect. If \(n=5\)
there are no nonterminal contacts and the
five-nonterminal argument in the offsite or
terminal-contact closure applies directly.

At most one total contact is already covered
by the previous two packets. This completes
the stated at-least-two-offsite-preterminal
dispatch, not the variants with fewer such
labels.

## Replay

The short checker independently audits the finite
chronology-grade counts and nonzero signed/exterior
leaf-separation matrices. The mathematical construction
of the descent and fold is above.

    set -o pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log
