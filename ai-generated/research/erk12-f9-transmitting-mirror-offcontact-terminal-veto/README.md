# A transmitting old mirror cannot use a live final off-contact clean clock in this F9 family

This is a scoped order-twelve obstruction for one interleaved
rough old mirror placed before the last clean receiver. All nine
clean clocks are distinct and off the three literal old contacts;
the final clean stage is live. The induced tap into any later
clean row may be arbitrary. This is not a veto for final clean
clock \(1\), other retained contacts, or arbitrary 19-stage
methods. An [exact transmitting order-nine control](../erk12-f9-transmitting-rough-mirror-nine)
shows that the geometry itself is nonvacuous.

## Physical setup and the forced first defect

Use the literal nine-row F9 head, degree-four dense-five decoder
\(D_9\), and contacts \(0,1,\sigma\) as in the
[original rough mirror construction](../erk12-f9-paid-rough-mirror-nine).
Write \(K_3=X(X-1)(X-\sigma)\). There are nine clean raw
coordinates with strict block \(B\), clocks \(X_i\), and base old
attachment \((I_X-BE)D_9\). One mirror at an original rough
clock \(r\) uses that row's actual old incoming vector plus its
earlier clean taps \(R\) and compensator \(-RED_9\).
It has the opposite ordinary weight to the corresponding old
row. Other old ordinary weights are at the three contacts.
Write \(\nu\) for mirror weight times \(R\). A later clean
row may use any actual compensated tap on the mirror, i.e.,
apply it to the physical difference between mirror and old
row; let \(s\) be their column (zero before the mirror).

For an original tree \(t\), let \(d_t\) be its actual mirror
minus old coordinate, \(h_t=g_t-D_9\Phi_{t,F}\), and \(z_t\)
the original clean source \(Eh_t+e_t\). The mirror primitive
difference on \(t\) is \(Rz_t\). Clean primitives are as in
the nontransmitting model, plus the actual \(s d_t\).
All clean stages stay nominal through size six, and
\(d_t=0\) for \(|t|\le6\): this follows by strict recursion
from dense-five and the unchanged row sums.

Put \(T=1-X\) and
\(W=\lambda^{\mathsf T}B+\nu\). On any old original source
with all children of size at most four, the clean source is
\(Eh_t\) and \(d_t=0\). The actual ordinary unary output
therefore pays \(W Eh_t=\int J h_t\). The exact sources
of this type through size eleven span \(K_3\mathcal P_7\).
As the actual scalar rule is exact through degree eleven,
\(\lambda^{\mathsf T}T\) has the same reads.
Let \(N_9=\prod_i(X-X_i)\) and
\(L_i=1/(K_3(X_i)N_9'(X_i))\). Then
\[
                     W=\lambda^{\mathsf T}T+\alpha L .
\]
The mirror cannot read the final physical clean stage, and
neither can a clean raw row. Hence \(W\) is zero in that
last coordinate. Its mass is live, its clock is not 1,
and \(L_i\ne0\), so \(\alpha\ne0\).
If the final clean mass is zero, that physical final stage
can instead be deleted, already impossible by the known
real 19-stage floor.

## Original rough comparison and marked parents

Each of the five literal rough old stages has some nonzero
cubic incoming discrepancy: for a size-three child, relative
to the three-leaf scalar primitive. The exact replay checks
this on actual profiles. Take an original size-six input
\(t\), so its clean source is \(E h_t\) and \(d_t=0\).
Compare the genuine roots with child \(t\) and either this
one size-three sibling or three leaves. Both have size ten.
The clean transfer of \(d_t\) is zero, and all other
clean and old contact small primitives are truthful.
The scalar-normalized difference of the original output
conditions therefore gives \(\nu E h_t=0\).
Consequently \(\nu Eh=0\) on all actual \(H_6\). If the
mirror weight is zero this equality supplies no condition
on its \(R\); in this theorem require its mirror weight
nonzero as for a paid mirror. Then \(R E h=0\) as well.

Now take \(h=h_t\) from an original size-six \(t\).
A parent \(v\) with child \(t\) and sibling mark \(T^k\)
means the literal combination of rooted parents with at
most \(k\) leaves. For \(0\le k\le4\), \(d_v=0\)
because \(R E h=0\), and its clean recursion has
no transfer because \(d_t=0\). It gives
\[
               z_v=E(h_v-T^kJ h)+T^k B E h .
\]
The first bracket is contact-zero and has degree at most
\(6+k\le10\); the genuine \(W\) pays it, since it lies
in \(K_3\mathcal P_7\). The actual unary output on \(v\)
has no transfer \(d_v\), and yields
\(W T^k B E h=\int J(T^kJh)=\int T^{k+1}Jh\).
The actual direct root on \(t\) with \(T^{k+1}\)
siblings also has no transfer and its mirror term is
zero by \(\nu E h=0\). Hence its same target is
\(\lambda^{\mathsf T}T^{k+1} B E h\).
Both root orders are at most twelve.
Their difference forces
\[
                         L T^k B E h=0,\qquad k=0,\dots,4.
\]
This step is unchanged for any number or size of outgoing
compensated taps on the one interleaved mirror.

## Strict positive contradiction

Leading interpolation on the nine clean clocks now gives
\((BEh)_i=K_3(X_i)f(X_i)\) with \(\deg f\le3\).
The actual direct root on \(h\) and \(j\) marked leaves
gives for \(j=0,\dots,5\)
\(\int T^j(K_3 f-Jh)=0\), by scalar degree eleven.
The difference is degree at most six and zero at zero.
Test with \((K_3 f-Jh)/X\); the positive integral of \(X\)
times its square on \([0,1]\) gives \(K_3 f=Jh\).
For any nonzero actual \(h\in H_6\), \(Jh\) then has the
three old contacts as double roots, so is a nonzero
multiple of \(K_3^2\). It cannot vanish at the first
off-contact clean clock, but the first strict row of \(B\)
makes \((BEh)_1=0\). This is the contradiction.

With Python 3 and python-flint:

    sha256sum -c MANIFEST.sha256
    python3 -B replay.py | cmp - replay.log

Use RK_RESEARCH_DIR for the canonical research directory
when needed. No Lean verification is claimed.
