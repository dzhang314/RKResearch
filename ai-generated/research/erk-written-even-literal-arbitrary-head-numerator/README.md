# No literal nonzero numerator at arbitrary genuine even head length

Over a characteristic-zero field and \(q=6,\ldots,10\), let the
original strict ERK tableau have ordinary order \(2q\). Let \(r\ge1\)
and suppose the genuine grade flags satisfy
\[
 F_{q-1}=U+wP_{r-1}(c),\qquad F_q=U+wP_r(c)
\]
with \(U\) clock invariant and \(w,Cw,\ldots,C^rw\) independent modulo
\(U\). Here \(P_j\) is degree at most \(j\); both displayed spaces
refer to true rooted grades, not a guessed scalar model. The
core \(U\) need not be physically raw for the nonzero-numerator
conclusion. At a literal living physical last stage \(t\) of
clock \(1\), assume \(e_t\in E_q\) and the actual marker
\[
 P(c)=e_t+u+Q(C)w,\quad
 P=XD,\quad D=L_q'/[q(q+1)],\quad u\in U,\quad \deg Q\le r.
\]
Then \(Q=0\). This extends the
[length-two fixed forward proof](../erk-written-even-literal-length-two-forward/README.md)
using exactly its fixed scalar guards, verified for these five
orders. Its zero-numerator two-mark conclusion is not asserted
for \(r\ne2\).

## 1. Original grades and the same two central dimensions

Every genuine \(F_{q-1}\) pure vector has zero read at \(t\),
by its product with \(e_t\) and the nonzero \(b_t\).
Thus the same holds for \(F_q\), since it is the true clock
extension of the displayed \(F_{q-1}\). The scalar separation
argument using \(L_q(1)=1\) gives \(\dim E_q=q+1+\dim U+(r+1)\).
The anchored physical nonterminal quotient by \(U+Ke_t\)
therefore has rank \(q+r\). It gives at least \(q+r\) genuine
reveals. Actual grade-\((q-1)\) inputs have anchored
\(\deg f\le q-1,\ \deg v\le r-1\); the true scalar
primitive and pure head cap of the output are \(Jf\) and \(r\).

For nonzero \(Q\), let \(T=\gcd(D,Q)\) when \(Q(0)\ne0\),
or \(T=\gcd(D,Q/X)\) when \(Q(0)=0\); put \(\tau=\deg T\).
The usual reduced numerator has degree at most
\(q+r-2-\tau\), one more for output.
Its kernel has dimension \(\tau\), with the identical
coprime factorization in the length-two proof:
\((f/X,v)=(D/T,-Q/T)p\) with \(\deg p\le\tau-1\) in the
first case, and \((f,v)=(D/T,-(Q/X)/T)p\) with
\(p\in XP_{\tau-1}\) in the second.
Thus virtual common-root scalar values are free at fixed
numerator until the particular actual fibre first opens.
The normal/foreign/zero read flags and the genuine first
nonzero tie of the earlier proof do not depend on \(r\);
the largest head factor of its localized grade-\((q-1)\)
input \(P/(X-\gamma)-wQ/(X-\gamma)\) still has
degree at most \(r-1\).
In fact **each common root must open somewhere** in the
full measured nonterminal prefix: otherwise precisely this
localized input could be cleared on the entire prefix by
\(U\), even if the numerical fibre were absent.
Only \(e_t\) could remain and \(Ae_t=0\), contradicting
its nonzero fixed scalar primitive read at \(1\).

At cut \(m\) with \(a\) free common nodes the model
room is \(zP_{q+r-2-m-a}\) plus their free axes.
Use cuts \(q+r-4,q+r-3\) and the next slot \(q+r-2\);
all exist by the measured rank. The exponents of the
two input spaces are \(2-a,1-a\), exactly the central
shape in the prior proof. If the second cut has at most
two free axes, all its cases are word for word the
degree-uniform rigidity, missing-support, switch,
two-opening, and two-free Cauchy tests.

If the second cut has at least three free axes, its
preceding input and its actual output allowance on
that step have negative polynomial exponents, since
their respective free counts are at least three.
They contain just free coordinate axes. An unchanged
proper free set cannot be preserved, since every entry
of the fixed integral matrix is nonzero. A decrease
in the number of free axes contradicts invertibility.
Only the full set of \(n\) axes could still be free
at that cut. There must be a later first common opening
as proved above. Before it the room is the full axis
space, and on that opening the output still has
negative polynomial exponent (at most \(2-n\)).
It would have to map \(n\) axes into \(n-1\), impossible.
This exhausts all \(r\ge1\) without presupposing that \(r\)
is smaller than the model node count.

## 2. An optional true last-living crop

Physical lastness can be replaced by **last living**
if the additional genuine raw-kernel condition
\(F_q\cap\ker\operatorname{diag}(b)\subseteq U\) holds.
Indeed restrict to the original prefix through \(t\), whose
omitted weights are all zero. Explicitness preserves every
retained rooted profile and ordinary order, so restriction maps
the true \(E_j,F_j\) onto the respective spaces of this prefix.
The surviving \(U'\) is clock invariant, and remains raw
whenever \(U\) was raw. If a polynomial head combination
\(p(C')w'\) of degree at most \(r\) belonged to \(U'\),
lift that core vector to \(u_*\in U\). The original
\(p(C)w-u_*\) would be a genuine \(F_q\) pure supported
only on omitted raw stages. By the stated raw-kernel guard
it lies in \(U\), violating the original head independence
unless \(p=0\). All needed cropped flags thus retain
independence. The genuine literal coordinate and marker
also restrict, so the proven last-stage theorem applies.

For a raw core in the length-two zero-numerator branch,
the two required marked head masks from the cropped
comparison remain outside **original** \(U\): membership
would restrict to membership in \(U'\). They remain
physically raw, including all omitted rows. The original
constant-one indicators off the literal unit still belong
to \(U\) by the actual zero-numerator marker. The original
paid reverse proof and width-cap census can therefore
use those same two clocks and the genuine model openings.
Neither the original numerical reverse rank nor original
width is replaced by a cropped value. This does not infer
last living without a separate measured bridge or other
honest premise; in particular it does not infer either
length two or stable raw rank under the general order
condition alone.
