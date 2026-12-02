# A rational strict 20-stage order-ten tableau with three old pairs and no scalar twin

This is an exact rational real tableau of ordinary order
**ten, not eleven**. It has three true signed old pairs
and eleven **distinct** physical scalar labels, not
eleven slots on ten labels. Its scalar histories are
genuinely honest through reverse word length three, and
have two independent actual scalar quartic directions.
The two actual old responses \(d,\mathcal Ld\) remain
independent on the complete readable history. No ERK11
or ERK12 stage bound is improved.

## True local histories and exact scalar mesh

Set physical reverse scale \(a=1/3\) and local old
nonorigin clocks \(u=2/3\) and \(1\). The earlier old
\(u\) is Euler from origin, and the genuine old \(1\)
row takes tap \(1/(2u)=3/4\) from old \(u\), with the
rest from origin. Its quadratic word is honest.
The six raw old rows are the positive origin, \(u\),
\(1\), then their negatives with identical actual
receiving rows and signed masses \(+1,+1,+1,-1,-1,-1\).
The actual negative columns are silent.

The first physical nonendpoint scalar clock is
\(s=1/2\) (local \(Y=3/2\)); then take the physical
clocks
\[
  81/125,\ 783/1000,\ 33/1000,\ 27/250,\ 223/250,\ z,\
                         2/9,\ 1/3 .
\]
The last two are the actual old-clock scalar matches,
not substitutes for the earlier old history.
The ninth scalar site \(z\) is the exact quotient
\[
     z=\frac{\int_0^1 T\,K(T) E_8(T)\,dT}
             {\int_0^1 K(T)E_8(T)\,dT}
       =7888097317448/8446250829067,
\]
where \(K(T)=T(T-1)\) and \(E_8\) multiplies the eight
other nonendpoint factors. Its denominator is live.
All eleven scalar clock labels, including zero and
one, are distinct, their cardinal masses nonzero,
and their exact monic nodal integral is zero:
\(\int_0^1 K(T) E_8(T)(T-z)\,dT=0\).
Thus the eleven-node cardinal rule is exact through
degree eleven; the replay checks all twelve moments
over the rationals.

At the first scalar the only nonorigin tap is
\(s_{\rm local}^2/2\) into raw old \(1\).
At the second solve the two actual equations
\(\mathcal LY=Y^2/2,\mathcal LY^2=Y^3/3\) on
its two real nonorigin donors, old \(1\) and
the first scalar. At the third use one free
old-\(1\) tap \(1/7\), solving the same two original
equations on its earlier actual first two scalar
donors. All scalar taps into raw old \(u\) are
zero. Hence \(d=\mathcal LY-Y^2/2\) and
\(\mathcal Ld\) are actual pure old responses on
all readable histories, with their respective
values \(-u^2/2\) at older \(u\) and \(-u/4\) at
old \(1\). A silent endpoint's receiving value is
not assumed to vanish. All true scalar words
through three are honest. The exact first/second
calculations are also in the
[separate local gate](../erk12-f8-three-old-distinct-first-two).

Let \(Z\) be the genuine old-\(1\) indicator
\(\mathcal Ld/(-u/4)\) on readable histories.
The two scalar quartic cofactor polynomials of
\(\mathcal LZ\) and \(\mathcal LY^3-Y^4/4\) have
degree at most two: interpolate their exact values
times the actual bare ratio \(\gamma_i\) on the first
three scalar receivers. The four actual input features
\(Y,Y^2,Y^3,Z\) are independent on raw old \(1\)
and those first three nonzero distinct scalar clocks.
Thus every later actual scalar uses this true four-donor
frame for its two cubic-honest values and two specified
quartic values. The origin completes the row sum.
The raw word replay verifies all 31 words through
four, including exact old mirror equality, the two
independent old directions and genuine scalar quartic
rank two. No later original equation is inferred.

## Five literal physical fusions and rooted checks

Attach the exact rational canonical F8 decoder at
\(\theta=8/3\) by the actual signed transpose and
\((I-TE)D_F\). The earlier actual scalar mates and
both endpoints are silent as reverse columns.
There is therefore no physical suffix contribution
in the forward rows of the matching negative old
columns and their scalar mates. At each matching
clock those full physical rows both equal the
literal \(I_XD_F\) attachment. The scalar forward
endpoint rows equal the first and last forward
rows by the literal decoder identities. This
gives five actual full-row merges, with every
outgoing coefficient and the full output mass
combined at each merge, and
\[
                          8+6+11-3-2=20
\]
distinct strictly lower chronological rows.
The first eight actual retained rows are
unchanged by the fusions. On those post-fold
literal rows the replay verifies all 17 low
decoder profiles, all 20 size-six sources of
rank three and their union with 28 eligible
size-seven sources of rank five.

Two independent full rational rooted checks,
by graft/vector recursion and by child partitions/
stage-scalar recursion, each verify all 1,205
ordinary conditions through order ten. They both
find the same nonzero rational size-eleven failure
at \([[][][][][[][][][][]]]\), strictly between
\(8\cdot10^{-6}\) and \(9\cdot10^{-6}\).
Its exact reduced rational value appears in the
transcript. This is an equality check over the
rationals, not a numerical order inference.

~~~sh
set -o pipefail
python3 -B verify.py | cmp - verify.log
sha256sum -c MANIFEST.sha256
~~~
Python 3 and python-flint. Set RK_RESEARCH_DIR
to the canonical research directory when copying
the packet, for the pinned F8 data and small
arithmetic kernel.
