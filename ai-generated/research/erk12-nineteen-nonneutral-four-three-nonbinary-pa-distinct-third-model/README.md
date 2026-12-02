# The earliest distinct chart cannot have just one unmatched harmonic sixth or seventh

**Result.** Retain the protected real width-nineteen nonbinary \(p=a\)
\(c_6\ne c_7,\ i_a=11\) chart of the
[paired grade-seven rigidity](../erk12-nineteen-nonneutral-four-three-nonbinary-pa-distinct-grade-seven/README.md).
If physical 3 has its model amplitude, then the whole guarded chart
is impossible. The all-model subcase was already excluded by the
[three comparison heads](../erk12-nineteen-nonneutral-four-three-nonbinary-pa-distinct-all-model/README.md);
the new part removes exactly one unmatched at physical 6 or 7.

Use \(x=c/t,\ t=a/2,\ E=e/t,\ Z=x_8,\ Y=x_9\), the latter two fixed
by the paired test. Both harmonic 6/7 amplitudes are nonzero.
Since \(V_3=1\) is model, the actual model polynomial is
\(P_n(X)=P(tX)/P(t)\). At most one of distinct 6/7 can be unmatched:
the unique spare nondirty \(U\)-direction off \(a\) must be at its
clock by the terminal marker if it is not \(e\); if it is \(e\),
the nonzero harmonic unmatched value makes the true local square
nonzero, forcing the same spare there. With two unmatched distinct
clocks this would already require two spare directions.

Let physical \(j\in\{6,7\}\) be unmatched and \(b_*=x_j\).
Both stages 8 and 9 are actual models with zero nondirty \(U\)-read,
including if their clock equals \(b_*\). Indeed both are nondirty
since their genuine \(g\)-reads are nonzero, and neither is at
\(0,2,E\) by the preceding theorem. Away from \(b_*\) the actual
marker forces model equality. If \(b_*=E\) both are away already.
If \(b_*\ne E\), the marker difference \(P_n(b_*)-V\) spans its
one accessory line on the nonterminal part, because its old \(j\)
read is nonzero. The true square \(V(V-P_n(b_*))\) in the same
line shows that every unmatched member at this clock has the
same amplitude, the actual \(V_j=H(b_*)\). Any later such member
would have \(g=0\), impossible at 8 or 9. A model peer has zero
\(U\)-read here by the same marker description. This is a
local original comparison, not a merger or deletion.

Let \(S_*\) denote the modeled one of \(x_6,x_7\). It is different
from \(1,2,0\) and a root of the whole quadratic
\[
                         Q_H=(P_n-H)/(X-1).
\]
It is different from \(Z\): the original \(V_8=P_n(Z)\) and
\(g_8\ne0\) exclude a repeated harmonic model. The actual quadratic
\(L\) from \(W-VL(x)\in U\) is prescribed by
\[
 L(1)=0,\quad L(S_*)=\frac{W_h(S_*)}{H(S_*)},\quad
 L(Z)=W_1(Z)+\frac{W_0(Z)}{P_n(Z)}.
\]
The first two model fibres have no spare there, with true
\(W=W_h\), using \(H=X^2(2-X)\) and
\(W_h=X^2(X-1)(3X-7)/3\). The third equality uses the actual
\(\mathfrak D_8=0\) and the model/zero-\(U\) value just proved.
The replay checks the \(P_n(Z)\) divisor independently. This
determines \(L\) by scalar interpolation at three distinct
physical model reads.

As in the previous model exclusion, put
\(\mathcal F=W_0+(W_1-L)P_n\). The physical 9 model and its zero
\(U\)-read give \(\mathfrak D_9=-\mathcal F(Y)\) and
\(g_9=(Y-2)(P_n(Y)-H(Y))\). The two actual e10 moments
\[
 \lambda_9\mathfrak D_9=\tfrac54 M_2,\qquad
 \lambda_9(Y-Z)g_9=M_1-ZM_0
\]
hold for the same physical tap \(\lambda_9=(A_0)_{10,9}\).
Their exact determinant requires
\[
 (M_1-ZM_0)\mathcal F(Y)
             +\tfrac54 M_2(Y-Z)(Y-2)(P_n(Y)-H(Y))=0.             \tag{1}
\]
Its nonvanishing below rules out either harmonic mismatch when
literal 3 is model.

## Exact check

Run `node replay.js` in this directory. It independently recomputes the
fixed \(Z,Y\) and their original denominators, then makes \(Q_H\)
monic using its nonzero original leading coefficient. In its
**whole rank-two algebra** it computes the multiplication
determinants of \(H(S_*),P_n(Z),S_*-1,S_*-Z\) and (1).
These are all nonzero, with products of the final determinants
209 mod 491 and 1325 mod 1373 across all 20 orientations.
As in the paired ingress, all five fixed roots lift at both
primes; every original oriented pair reduces to one checked
pair. Because the harmonic polynomial is kept monic degree two,
every root image is covered, including roots outside the
prime field. No free coefficient or old tap is reduced modulo
a prime, and no numerical root selection is required.

Combined with the all-model result this theorem leaves only
a genuinely unmatched physical 3, with modeled 6 and 7, in
the guarded earliest distinct branch. Repeated or later branches
are outside the claim. No native Lean proof or unrestricted
width-nineteen bound is claimed.
