# Three zero weights and quartic rank four: the balanced leading row is impossible

**Scope.** A strict fourteen-stage rooted order-ten tableau over a
characteristic-zero field, with exactly three zero weights and physical
\(f_4=4\), cannot have vanishing clock pools of its true leading row
\(h=2bYA-bY^2\). No support restriction on the quadratic error is
needed. This does not treat the nonzero-pool branch. Throughout, clock
pools include the actual unweighted/zero-output physical sites of
\(h\); a zero weight is not presumed to be a zero \(h\) read.

## Actual ranks on ghosts and live rows

Use the [order-ten equality ledger](../ERK10-FOURTEEN-STAGE-EQUALITY.md),
the [three-ghost quartic kernel](../erk10-three-zero-quartic-kernel/README.md),
and the [full-row cuts](../erk10-invariant-confluent-linear-cap/README.md#unconditional-rank-cuts-for-two-or-more-zero-weights).
Write \(B=\operatorname{diag}(b)\), \(C=\operatorname{diag}(c)\), and
let \(G\) be the entire three-dimensional physical ghost-coordinate space.
The cuts give \(\dim BF_4=2\).
The grade-four space is not clock-invariant by its genuinely paid outgoing
Hermite gain, so \(F_5=F_4+CF_4\). All vectors in \(F_5\) are terminal
zero because this is true in \(F_4\). Applying this to the actual
model of the terminal indicator gives \(b_{14}=1/30\) and
\(e_{14}-H(c)\in F_5\), with
\[
 H=X L_4,qquad L_4=42X^4-84X^3+56X^2-14X+1.
\]
The [singleton-adjoint exclusion at quartic rank four](../erk10-quartic-rank-forces-multiclock-head/README.md)
gives multiclock \(h\). Hence \(V_3=\operatorname{Ann}(E_5)=h\mathcal P_2(c)\)
has no clock eigenline, by [full-row rigidity](../erk10-full-row-clock-rigidity/README.md).
The entire \(V_3\) cannot be live by the [fully-live three-ghost cut](../erk10-invariant-confluent-linear-cap/README.md#further-spectral-restriction-in-the-fully-live-dual-case):
that would give \(\dim BF_4\le1\). The wholly-live two-plane
\(BF_4\subset V_3\) therefore equals the kernel of restriction to
the ghost coordinates. Since restricting \(h P_2(c)\) to those
coordinates then has rank just one, there is exactly one numerical
label \(\lambda\) with any individually nonzero ghost \(h_i\).
Consequently
\[
 BF_4=(C-\lambda)h\mathcal P_1(c).
\]
In this equation the row and column coordinate identifications are
entrywise; physical zeros of \(B\) remain genuine zeros on its left.

Let \(v\in F_4\) have \(Bv=(C-\lambda)h\). The two-plane \(BF_4\)
cannot be clock-invariant by full-row rigidity, so \(BF_5=BF_4+CBF_4\)
has dimension at least three and at most three. In particular
\(K=F_4\cap G=F_5\cap G\) is the same plane. It is clock-invariant
and equals the common kernel of the single nonzero ghost row
\(h|_G\) on \(G\). Choose a genuine lift of \(C Bv\) in \(F_4\);
its difference from \(Cv\) is in \(F_5\cap G=K\), so \(Cv\) itself
belongs to \(F_4\). Thus
\[
 F_4=K+\langle v,Cv\rangle,qquad F_5=K+v\mathcal P_2(c),
 \qquad H(c_i)=T(c_i)v_i\quad(i\ne14\text{ truly live}), \deg T\le2 .
\]
The scalar trace uses the actual terminal indicator and is not a
claim about individual ghost readings.

## Five balanced pairs would have to include the live origin

Let \(k\) be the number of distinct labels outside \(\lambda\)
with nonzero live \(v\). The projection of \(F_5\) has rank three,
so \(k\ge3\). At such a label the active \(h\) reads are exactly
the live nonzero \(v\) reads, and balance needs at least two of
them. As the terminal is live and \(v_{14}=0\), there are just ten
nonterminal live slots and \(k\le5\).

Suppose \(k\le4\). The four exact tests \(b C^j v^2=0\),
\(0\le j\le3\), hold since \(v,Cv\in F_4\) and one extra clock
costs one, so the total cost is at most nine. Vandermonde makes
each \(v^2\) pool zero. For a label whose active sites consist of
two opposing \(h\) entries \(h_i,-h_i\), this pool is
\[
 (c_i-\lambda)^2 h_i^2(1/b_i+1/b_j),
\]
so their ordinary weights sum to zero. After assigning two slots to
each active label, any effective ordinary label outside the terminal
needs at least one of the \(10-2k\) unassigned slots: either it is not
an active label, it has a third active member, or it has an extra
dormant member. Thus there are at most \(1+10-2k\le5\)
effective ordinary labels, counting 1 as a possible label. This is
impossible even over an unordered characteristic-zero field: choose
the product \(D\) of the at most four distinct effective labels other
than 1, and test the exact moments \((1-X)D X^j\) up to \(j=\deg D\).
They vanish numerically but contradict the nonsingular rational
\((1-X)\)-weighted moment Gram.

The remaining case is \(k=5\), with five active distinct pairs and
no other nonterminal live slots. Each pair must have nonzero ordinary
pool by the same anchored six-site bound, and its two \(v\) reads
are different (they would agree only if \(b_i+b_j=0\)). The
terminal trace at both reads therefore forces \(T\) and \(H\) to
vanish at that label. In particular the pair labels are exactly the
five distinct roots of \(H\), including zero. All these labels are
different from \(\lambda\).
If the physical origin were live it would be one of the active
slots, contradicting its zero read on every old pure, including \(v\).
If the physical origin is a ghost with \(h_1=0\), its literal
indicator lies in \(E_5=\operatorname{Ann}(h\mathcal P_2)\). Its
[origin Legendre alias](../ERK10-ZERO-WEIGHT-INJECTIVE-F4.md#2-exactly-one-zero-weight-the-terminal-marker-argument)
then yields a true member of \(F_5\) with nonzero terminal
read: its degree-five model is the shifted degree-five Legendre
polynomial normalized to equal 1 at zero because its first five
quadrature moments are all zero. This contradicts the established
terminal-zero property of \(F_5\). Hence the origin is an active
ghost, giving \(\lambda=c_1=0\), contrary to the required live
pair at zero outside \(\lambda\).

Only the rational anchored Grams and characteristic-zero field
algebra are used, together with the stated ingress lemmas. This is a
tableau deduction, not a new native Lean proof.
