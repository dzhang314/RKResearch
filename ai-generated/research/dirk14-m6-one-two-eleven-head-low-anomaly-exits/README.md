# Original real DIRK14 M6 (1,2): low-head anomaly and two literal clean cardinals

**Exact scope.** Assume original real ordinary width 19, order 14,
full \(E_{11}\), actual double gain \(E_7\to E_8\), core ranks
\((k,z)=(1,2)\), nonzero numerical pools of both actual \(q,bw\),
and exactly eleven numerical head labels. With the notation below,
the following subcases are impossible.

1. Local actual \(d\) and a genuine grade-four head: if \(a=0\),
   at least one of the three proper \(J\)-labels is unheaded; if
   \(a\) is proper, both proper \(J\)-labels have coordinate-class
   local traces and the origin is unheaded or has such a trace.
   In particular, at \(f_5=4\) the latter trace assumptions are
   automatic.
2. Nonlocal actual \(d\), \(f_5=4\), and a genuine grade-four head,
   if at least two of the proper \(J\)-labels have coordinate-class
   local traces. In particular this always holds when \(a=0\);
   when \(a\) is proper it holds unless the only reverse-core
   clock is one of the two proper \(J\)-labels and has a genuinely
   nonalgebra trace.
3. Nonlocal actual \(d\), \(f_5=4\), and a genuine grade-five head:
   the same two proper class traces suffice if all but at most
   one \(J\)-label are unheaded or are a numeric origin with a
   class trace. This last lower-contact exclusion does not
   assume a genuine grade-four head.

Proper here means different from both 0 and 1. The proper \(J\)
and proper \(a\) values happen to be fixed Lobatto interior points.
Repeated numeric 0 or 1 is allowed. These are guarded branch
exclusions, not a complete eleven-head or width-19 exclusion.
No native theorem or new stage bound is claimed.

## 1. The original ordinary head and its three marked labels

Use [the eleven-head profile](../dirk14-m6-one-two-eleven-head-rational-pool-profile/README.md)
with \(a\) its unique headless \(q\)-live label, \(J\) the monic
hull of the three earned nonterminal grade-six clean labels,
\(F=G/J,\ S=\sigma J,\ \sigma\ne0\), and \(W=-F/\sigma\), a real
quartic. Thus \(a\notin J^{-1}(0)\), \(W(a)=0\), and \(W(t)\ne0\)
at every head label. Every clock \(t\) has its true raw pooled
identities
\[
 \mu_{qw}(t)=W(t)\mu_q(t),\qquad
 \mu_{bw}(t)=r(t-a)\mu_q(t),\qquad r\ne0 .
\]
Here the \(\mu\)'s are sums of actual raw entries. Let \(H\) be
a genuine low-grade vector \(H=w+u,\ u\in U_f\). In the
grade-four case it exists precisely when \(F_4\not\subset U_f\)
by the actual \(F_4\) cap; in the saturated grade-five case we
may take \(H=w\) since actual \(F_5=U_f+wP_1\).
Let \(B_i(t)=\sum_{c_j=t} b_j H_j^i\) and define
\[
             \Xi(t)=B_3(t)-W(t)^2 B_1(t).
\]
The local radical \(U_f\) from the
[original Gram proof](../dirk14-m6-one-two-live-q-gram-single-exception/README.md)
gives \(B_1=\mu_{bw}\) and \(B_2=\mu_{bw^2}=W B_1\), the
last step using \(bw=\ell+rq(C-a)\), \(\ell\in U_r\), locally
paired with \(w\in V=\operatorname{Ann}U_r\). In particular
\(B_1\ne0\) at every head, including a possible headed repeat
of an endpoint.

## 2. The support of the anomaly and its paid moments

At every clock \(t\notin J^{-1}(0)\) the original terminal
identity is the literal block relation
\[
 (H-W(t))|_t\ \in\
 U_f|_t+\frac{1}{\sigma J(t)}e_s|_t .
\]
This follows by dividing only the nonzero \(S(t)=\sigma J(t)\);
the only terminal term is at the literal last row with \(H_s=0\).
Suppose first \(d\in U_r\); it spans \(U_r\) at a single actual
clock \(\theta\). Ordinary multiplication of the localized
\(U_f\) part belongs to \(\mathbb R d\). The anomaly at \(t\)
is its pairing with the true \(H^2+W(t)H\), of grade at most
eight when \(H\) has grade four. The terminal term contributes
zero. If the supported part has nonzero \(d\) coefficient,
\(d\) is entirely on that block and kills this actual product
(\(d\in M_3=\operatorname{Ann}E_{10}\)). Thus \(\Xi(t)=0\)
off the three \(J\)-labels. If a \(J\)-label is unheaded,
\(H|_t=u|_t\) and the same paired argument with true \(H^2\)
shows \(\Xi(t)=0\) there. Order pays both
\[
     \sum_t t^j \Xi(t)=0\quad(j=0,1).
\]
Indeed \(H^3\) has grade twelve; the \(W^2 B_1\) term uses
the actual \(\mu_q\) moments through ten and a polynomial
of degree \(8+1+j\le10\). No unrestricted grade-fourteen
product test is assumed.

Now suppose \(d\) is nonlocal and \(f_5=4\). Normalize its
nonzero \(q\) coefficient to one, so \(d=q+\delta\ell_r\)
for some \(\ell_r\in U_r\); it is the actual reflected cubic
up to overall scale, not its projection. Then \(bU_f=0\)
pointwise since \(bU_f\subset M_5\cap U_r=0\).
For the grade-four head \(bH\in M_4=dP_1\); for the
grade-five head it belongs to \(M_5=dP_2\). Comparing the
polynomial to \(r(x-a)\) at all twelve nonzero pooled \(d\)
labels gives the literal identity
\[
                         bH=r(C-a)d .
\]
Therefore \(\Xi\) vanishes off \(J^{-1}(0)\) by the same block
identity, now with actual \(bU_f=0\), and at unheaded labels
it vanishes because \(H\) is locally a core vector. At \(a\)
the restriction of \(H\) is a true localized \(U_f\) member
of \(F_5\), so its square is in actual \(E_{10}\) and is
annihilated by \(d\). Also \(W(a)=0\). For \(H\) of true
grade \(g\in\{4,5\}\), the genuinely paid \(d(C^jH^2)=0\)
and the true scalar \(d\) moments give
\[
                    \sum_{J(t)=0}\frac{t^j\Xi(t)}{t-a}=0
                           \quad (0\le j\le 10-2g).
\]
At \(t\ne a\) this is obtained by pairing the literal identity
after multiplying by \(H^2\), and then subtracting the baseline
\(\mu_d W^2\), degree \(8+j\le10\); at \(a\) both contributions
are exactly zero as just shown. No division by \(t-a\) there
and no independent claim based on a dependent ordinary moment.
For \(g=4\) the three sites have an invertible Vandermonde,
so \(\Xi=0\) on all of them. For \(g=5\) this lone signed
moment is enough if all but at most one site have already
been proved zero.

## 3. From measured vanishing to actual chronological class selectors

At a clock \(t\), a coordinate-class trace means the full space
of functions constant on the classes of an actual partition
of its raw rows. It holds outside \(\theta\) because the local
\(V\) there is the full raw space. It also holds at \(\theta\)
if the single reverse axis has exactly two actual raw nonzero
entries, which must be opposite. In the local \(d,f_5=4\) case
it holds without an extra hypothesis: every restriction to
\(\theta\) of \(V\) is the restriction of an actual global
\(E_5\) vector, since \(1,U_f,w\) are all paid there. The
product of any two such vectors is killed by the literal
\(d\) on its only block at true grade at most ten. Thus this
local trace is a unital subalgebra of real coordinate space,
which is exactly a coordinate-class space: take equivalence
by all coordinate evaluations, choose a linear combination
separating the finitely many distinct classes, and interpolate
their indicators in that element of the subalgebra. No such
closure is inferred in the nonlocal case.

At a \(J\)-label with this class trace, the ordinary form on
local \(V\) is diagonal on the actual class indicators with
summed class masses. Its radical is exactly the local \(U_f\),
because this clock is not \(a\). Thus its one or two live
classes according as unheaded or headed carry all the
local nondegenerate form (net class mass may be signed).
On each live class \(U_f\) has value zero. At a headed such
label, the two live values \(u,v\) of \(H\) are distinct,
since \(1,H\) span the quotient by that radical. If their
nonzero masses are \(p,q\), the literal two-class computation
gives
\[
             B_1 \Xi=B_1 B_3-B_2^2=p q\,u v\,(u-v)^2 .
\]
Consequently \(\Xi=0\) implies the two amplitudes are precisely
\(0,W(t)\), using \(B_2=W(t)B_1\ne0\). Also if a \(J\)-label
is the numeric origin, the actual first raw row is in a
net-live zero-amplitude class whenever the local trace is a
class trace: its \(F_7\) entries vanish, including \(H,U_f\);
its class indicator cannot be in \(U_f\) since it takes value
one at that actual first row. If headed, the same identity
gives \(\Xi(0)=0\) immediately from this zero amplitude.
If unheaded, its \(\Xi=0\) held independently in §2.

Now at a proper \(J\)-label with a class trace and \(\Xi=0\),
the true lifted \(Z_t\) is \(1-H/W(t)\) on the block modulo
\(U_f\) when headed (the lift uses \(B_1/B_2=1/W(t)\));
if unheaded it is the unit of the block modulo \(U_f\).
In both cases it agrees on all net-live classes with the
indicator of the unique clean live class. Subtract the
difference on the zero-mass classes by a true local member
of \(U_f\subset F_6\). The resulting indicator is thus the
genuine same grade-six cardinal lift, with the same scalar
\(P_t=G/[(x-t)G'(t)]\) and literal terminal correction.
Every one of its raw rows is actually \(F_7\)-clean by
\(U_f+wP_3\), since \(H=w\) on each live class. Raw copies
within that class and raw signs are not discarded.

If two distinct proper labels possess these representatives,
take the earliest physical member of either chosen class.
The other cardinal input, including its terminal correction,
vanishes throughout the prefix up to this row. Its actual
\(A\)-advance vanishes there by lower triangularity. The
advance's true grade-seven scalar model is the primitive
of the other \(P_t\), and its pure \(F_7\) error vanishes
at the chosen clean row. This would make the corresponding
fixed cross-cardinal primitive zero. The
[fixed proper-pair gate](../dirk14-m6-two-two-live-bw-gram-formal-clean-profile/README.md)
§5 rules out all 30 ordered pairs; only its fixed polynomial
arithmetic is used, not its \((2,2)\) Gram or stage assumptions.
No assumption of disjoint whole support intervals is needed.

For local \(d\) with proper \(a\), the origin is the third
\(J\)-label and its zero reduces the anomaly to two sites,
killed by the two moments. For local \(d\) and \(a=0\), all
three \(J\)-labels are proper, and an unheaded one gives the
same reduction; at least two proper labels are off the
single reverse-core clock. For nonlocal \(d\) the degree-four
and degree-five budgets of §2 yield the claimed scopes.
In particular local \(d,a=0\) with all three \(J\)-labels
headed is not ruled out, nor nonlocal \(d\) with an unpaid
low head or a genuinely necessary shared nonalgebra proper
trace. No other head count is decided by this packet.

## Replay

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~

Both modes pin the original profile and independently replay
the fixed proper ordered primitive guards at two complete
split primes. The rational signed two-class identity and the
two/three-site Vandermonde ledger are checked in two ways.
The characteristic-zero fixed primitive guard follows because
all six roots of \(D\) are simple and integral at these
places, the leading coefficient, primitive denominators and
each cardinal denominator are units, and every fixed ordered
assignment is tested. No unknown stage parameter or raw
amplitude is reduced. The physical assertions in §§1–3 are
mathematical and do not depend on the convenience sign census.
