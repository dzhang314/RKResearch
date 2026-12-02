# A pure earlier failure needs a literal unmatched donor before it

**Result.** Retain the original protected real strict nineteen-stage
ordinary rooted ERK12 [escaping nonneutral four/three flags](../erk12-nineteen-nonneutral-four-three-escaping-square/README.md).
Let \(e,a\) be the earlier and later positive fixed failure clocks.
If the earlier failure is pure-six zero (all actual \(F_6\)-reads zero),
its strict predecessor prefix contains a nondirty row with an
unmatched amplitude at a numerical clock distinct from \(0,a\),
and there is a nonzero original weighted tap to such rows.
In the first-five repeat case \(p=c_4=c_5=a\) this rules out
the whole support class where the spare accessory is only dirty,
or has its nondirty support only at numerical zero.
It does not exclude a prior nonzero spare clock or a nonpure earlier failure.

## 1. The actual paid input and its nonzero primitive

Use true grade (rooted size minus one) and the original
\(d=Ac-c^2/2,\ w=Ad,\ C=\operatorname{diag}(c)\).
Write \(P_{\rm act}=\rho P\), \(P\) the monic complementary
cubic, and \(\widetilde w=w/\rho\).
Let \(\theta=c_2\ne0,\ d_2=-\theta^2/2\ne0\).
The actual \(d\)-support is at its one clock \(\theta\) and
has constant amplitude \(d_2\); the genuine \(w\) vanishes
there by the [first-six theorem](../erk12-nineteen-nonneutral-four-three-first-six/README.md).
No assertion that every other pure input vanishes there is used.

Set the actual stage vector
\[
 g=C(C-aI)(P(c)-\widetilde w)
                      -\frac{\theta(\theta-a)P(\theta)}{d_2}\,d .
                                                                    \tag{1}
\]
It has true grade five and scalar model \(f(X)=X(X-a)P(X)\):
\(w\) is genuine pure grade three and has just two actual
clock marks; the \(d\)-term is pure grade two.
Thus \(Ag-I f(c)\) is a genuine \(F_6\)-column,
where \(I\) is integration from zero.
At a pure-six-zero earlier failure it follows that
\[
                         (Ag)_{i_e}= I f(e)\ne0 .                \tag{2}
\]
The nonzero fixed primitive is checked in §3; there is
no appeal to a higher-grade \(F_7\) alias.

The actual \(g\)-read is zero at **every** dirty coordinate:
its clock, \(d\) and \(\widetilde w\) readings there are
exactly \(\theta,d_2,0\). It is also zero at every nondirty
row with numerical clock \(0\) or \(a\),
and at every other nondirty row with its genuine model
\(\widetilde w=P(c_i)\).
Hence (2) and strict original causality give the required
matched-support restriction and a nonzero actual weighted sum.
No row is deleted and no ordinary weights enter this calculation.

## 2. Application to the spare accessory when the early repeat is a

Suppose now \(p=c_4=c_5=a\).
The rank-three invariant \(U\) has the actual dirty \(d\)-line
and the nonzero nondirty \(a\)-line of earlier nonmatch.
A spare direction either lies inside the dirty comparison block
or supplies at most one other distinct nondirty accessory clock \(b\).
Indeed \(U\) is clock-invariant, and the
[actual \(du_*\) projection](../erk12-nineteen-nonneutral-four-three-four-peer-escape/README.md#1-the-actual-supported-d-block-separates)
splits the dirty block from its nondirty complement.
Distinct nondirty clock directions contribute separately;
none of this promotes an isolated line to genuine grade five.

If there is no additional nonzero nondirty accessory clock
other than \(a\), then at \(e\) the only possible nondirty
amplitudes are \(0,P(e)\) for \(\widetilde w\), by the true square,
with zero local \(U\)-read there.
The first failure at \(e\) is exactly a first nondirty
zero-amplitude read and therefore is pure-six zero
(\(F_6=U+w P_3(C)\)).
Earlier nondirty \(e\)-peers are nonzero models.
At any other predecessor outside \(0,a,e\) the original
terminal marker \(Q(c)(P_{\rm act}(c)-w)=e_{19}+U_0\)
gives the model, since there is no nondirty \(U\)-read on that
clock and the literal 19 is not a predecessor.
This includes any nonterminal numerical unit.
The rows at 0 or \(a\) are killed by (1), and all dirty rows
are killed separately. Thus no surviving precursor can pay
(2), a contradiction. This excludes both a wholly dirty
spare allowance and a nondirty extra clock at 0.
It does not matter whether individual earlier \(b_i\) vanish.

More precisely, suppose the extra nondirty clock is
\(b\notin\{0,a,e\}\).
The earlier \(e\)-failure is still pure-six zero for the same reason.
Every predecessor contribution in (2) must be at actual nondirty \(b\).
On this nonterminal part of the \(b\)-fibre the true marker
identifies the unique nondirty accessory line with
\(P(b)-\widetilde w\) (if it is zero there, (2) is impossible).
The actual square \(\widetilde w(\widetilde w-P(b))\in U^b\)
then forces the same unmatched amplitude \(v_b\ne P(b)\)
at every nonmodel nondirty predecessor at that clock,
by cancellation only on those unmatched rows.
Consequently the true pooled tap satisfies
\[
 b(b-a)(P(b)-v_b)
  \sum_{\substack{j<i_e,\ d_j=0,\ c_j=b\\ \widetilde w_j=v_b}}
                  A_{i_e j}=I f(e)\ne0 .
\]
This requires a literal earlier nonmodel \(b\)-peer, with
a nonzero total incoming tap even if the responses are signed.
If the extra nondirty clock is \(b=e\) and its first failure
is nevertheless pure-six zero, the same general equation (2)
requires an actual earlier unmatched nondirty \(e\)-peer
with nonzero compensated tap sum; no uniqueness of its amplitude
is asserted in that case.
In particular a pure-six-zero earlier failure cannot be
the first nondirty \(e\)-appearance in this case.

## 3. Exact split-root receipt

Run `node replay.js`. At primes 653 and 787,
the five distinct split roots of
\(D_5/132=(132X^5-330X^4+300X^3-120X^2+20X-1)/132\)
give all 20 ordered pairs \((a,e)\).
The products of the true \(I[X(X-a)P](e)\) reads are 344
and 341 respectively, with each factor separately nonzero.
The original fixed roots are integral at these primes,
with all their reductions distinct. The degree-five
polynomial primitive requires only the unit denominators
1 through 6, so any vanishing characteristic-zero primitive
would reduce to a checked zero.
This is a written exact support exclusion with standalone
arithmetic, not native Lean or an unrestricted bound.
