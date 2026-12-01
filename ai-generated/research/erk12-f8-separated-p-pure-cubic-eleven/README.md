# A real separate p–s–p receiver produces a new exact width-20 order-eleven tableau

Keep the canonical guarded dense-five F8 at
\(\theta=3\), the three actual signed old pairs
at \(0,a,b\), and the exact ten-site positive
scalar rule used in the
[seven-old rank example](../erk12-f8-four-shared-dependent-eleven).
But place \(s=24/25\) **after the first rough
\(p\) row and before the second rough \(p\) row**
in actual reverse chronology:
\[
                     p_1,\ s,\ p_2,\ t,\ r,\ldots .
\]
Both the actual \(p_2\) and \(t\) rows have
genuine nonzero reads of \(s\). The \(p\)
aggregate is now an actual receiver of an
unshared innovation, unlike the \(p,p,t\)-first
layouts. This is not a permutation of a fixed
tableau. The first three signed old differences
and two physical forward endpoint rows still
have their five actual fusions. The count is
\(8+6+11-3-2=20\) strict distinct rows.

## A live pure-cubic primitive on the actual separated early rows

In local \(p=1\) units for the old solve,
use \(a=a_{\rm phys}/p_{\rm phys}\),
\(b=b_{\rm phys}/p_{\rm phys}\),
\(s=s_{\rm phys}/p_{\rm phys}\).
The raw old \(b\gets a\) coefficient is
\[
                        x=\frac{s b(a-b)}
                              {s(a^2-2a)+3a^2}
                          =117/179 .
\]
Here \(p_{\rm phys}=13/50,\ a_{\rm phys}=1/25,\
b_{\rm phys}=13/100\).
On the first four actual old predecessors,
the true \(\mathbf1,c,c^2,d\) frame is
full, with \(d=Lc-c^2/2\).
First solve the strict physical \(s\)
row on that frame with moments
\((s,s^2/2,s^3/3,0)\).
This makes \(s\) truly clean
through original cubic words.
Its higher primitive excess on \(Cd\)
is zero; the excess on \(c^3\)
is exactly \(-15482880/828269\)
in the normalized old units.

Use the unique covector \(E_s\) on the
same four predecessors with values
\((1,s,s^2,0)\) on the four low features.
The real \(p_2\) row adjustment is
\(2g(e_s-E_s)\) with
\[
                               g=-455/2304 .
\]
Its factor of two is from the actual
half-mass \(p\) pool.
The earlier row combination uses only
the four true old predecessors and the
actual available \(s\); it annihilates
all true length-at-most-two inputs and
preserves actual p–twin cubic values,
including the opposite nonzero \(d\).
The new pooled primitive excess kills
\(Cd\) and pays the genuinely nonzero
pure \(c^3\) amplitude \(-101605/19604\)
in these old normalized units.
Both these identities are checked on the
literal old values, not a nominal scalar read.

Then the \(t\) row uses the actual six
predecessors \(0,a,b,p_1,s,p_2\).
Their \(\mathbf1,c,c^2,d,c^3,Cd\)
moment matrix is exactly nonsingular.
Thus the two real most recent early
primitive covectors can be fitted to
the original barycentric cubic profile,
including the already fixed physical
\(s\) value. The true \(r\) row uses
six original old coordinates; it does
not need another free early receiver.
For the full seven-old decoder the
actual cubic rank is six and the
independent latent annihilator has
nonzero \(c^4\) value. On all sixteen
genuine fourth words the deficit rank is
two, and adjoining the true old latent
value increases it to three.

## Literal rooted validation

On the four remaining unshared rows
there are ten earlier scalar innovation
taps and four actual old latent amplitudes.
The genuine \(H\) payments (three
size-six forward sources on all sixteen
fourth original inputs) have rank and
augmented rank nine, and the exact
solution is replayed with independent
raw \(L,Y\) evaluation.
The three signed physical columns and
two silent scalar endpoint columns are
verified directly in the raw transpose.
All five resulting primal row fusions
are checked entrywise with exact
weight/column additions; the distinct
primal rows \(p_2,s,p_1\) are at
zero-based indices \(14,15,16\).

Both exact rooted recursions, one by
leaf graft and the other by child-ID
multisets, verify all **3,047** order
conditions through **size 11**.
The actual size-12 tree
~~~text
[[][][][][][[][][][][]]]
~~~
fails with exact nonzero normalized
defect about \(0.0001222264995423\).
This is a new genuine order-eleven
control and does not improve either
the real ERK11 or real ERK12 stage bound.

## Replay

Python 3/SymPy; set RK_RESEARCH_DIR
to the canonical research tree if in
scratch. The frozen dependent packet
should be adjacent or supplied via
RK_DEPENDENT_PACKET.

~~~sh
set -o pipefail
SYMPY_GROUND_TYPES=flint python3 -B split.py | cmp - physical.log
SYMPY_GROUND_TYPES=flint python3 -B partitions.py | cmp - partitions.log
sha256sum -c MANIFEST.sha256
~~~
