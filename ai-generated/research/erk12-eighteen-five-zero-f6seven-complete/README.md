# Five zero weights force six grade-six pures at real ERK12 width eighteen

**Result.** A strict real width-eighteen ordinary order-twelve
ERK tableau with exactly five zero output weights must have
\(f_5=5,f_6=6\). Separately, when \(f_6=7\), the case
\(\dim(F_5\cap\ker B)=5\) is impossible for every actual
zero count at most eight. The unrestricted width is not
settled here.

By the
[quintic rank closure](../erk12-eighteen-six-pure-complete/README.md),
the only quintic pure rank is \(f_5=5\).
For \(f_6=7\), the
[two-raw-clock stability](../erk12-eighteen-f6seven-two-raw-clock-stability/README.md)
and the
[one-spill closure](../erk12-eighteen-five-zero-one-spill/README.md)
exclude every case at exactly five zeros with a nonzero
living grade-five pure read. It remains to exclude
\(F_5\subset G=\ker B\), so \(\dim(F_5\cap G)=5\).

At exactly five zeros, \(F_5=G\) is clock invariant.
Apply the actual
[invariant-intermediate forward lemma](../erk12-eighteen-two-ghost-f6seven-k2-complete/README.md#1-the-small-clock-spread-would-contain-an-invariant-forward-intermediate)
at \(n=6\) with \(V=F_5\).
Its proof permits equality at either endpoint:
the actual target is \(Z=F_6+AV=F_6\), contains all
scalar primitive defects through grade six, and its
ordinary outgoing rank gain from \(V\) is at least three.
This contradicts \(f_6-f_5=2\). No increase beyond
the genuine grade-six rank is assumed.

More generally let \(H_6=F_6\cap G\). The true
\(\operatorname{Ann}(E_6)=hP_3(C)\) at this larger
grade-six rank has at least five full active clocks.
Restricted to the raw rows, its rank is
\(\min(4,\ell)\), where \(\ell\) counts active raw
\(h\)-clocks. If the number \(z\) of zero weights is
at most eight and \(\dim H_6\ge5\), then \(\ell\ge4\)
would give \(\dim(E_6\cap G)\le z-4\le4\), impossible.
Thus \(\ell\le3\) in this range. The true \(H_6\) is
the actual raw subspace killed by \(hP_3(C)\) and
with literal origin read zero: the reverse inclusion
is the anchored real scalar-model separation. These
\(h\) conditions are exactly the separate clock-pool
conditions by Vandermonde; hence \(H_6\) is
\(C\)-invariant, also when original origin is raw.
As \(F_5\subset H_6\subset F_6\) in this entirely
raw quintic case, the same invariant-intermediate
lemma with \(V=H_6\) is a contradiction. In fact
this implication needs only invariance of \(H_6\),
which is automatic for \(\ell\le4\), irrespective
of the number of raw rows.

The companion Lean module checks the applicable rank
bounds. The actual invariant-room deduction is a
written proof using the already released genuinely
paid forward gain.
