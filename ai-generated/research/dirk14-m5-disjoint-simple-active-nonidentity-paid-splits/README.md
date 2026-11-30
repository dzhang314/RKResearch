# Real DIRK14 disjoint simple active nonidentity: clean-shadow and first-pole splits

**Scope.** Real width-19 order-14 ordinary DIRK, \(C(2)\),
literal-terminal-one full-\(E_{11}\) \(M_5\) chart, dim
\(U_r=2,\ U_f=1\), \(f_5=3\), nonzero numerical \(q\)-pools,
true local cubic \(h=\mu H\ne0\), \(Hw=0\), and affine
fourth factor \(L=x-\theta\), \(v=wL(c)\).
Take an actual simple active pole \(\theta\ne0\), so \(P=LQ_0\)
and \(Q_0(\theta)\ne0\), and a nonzero terminal remainder
\(\Delta=L^2G+SP=T K\).
The exclusions below are for specified **physical splits**.
A genuinely off-grid ordinary copy correction and a variable
proper-pole entrance not meeting the stated chronology remain
outside the packet.

## 1. One nonzero amplitude at the pole gives a true grade-six clean shadow

Suppose all head entries at the active pole have the same
nonzero amplitude \(w_*\). There may also be zero-amplitude
clean rows, a separate local mask, or physical repeats.
This amplitude premise is automatic if \(G(\theta)\ne0\),
because \(S(\theta)\ne0\) at an actual active head and its
literal terminal fixes \(w_*=-G(\theta)/S(\theta)\).
Let \(K=L K_0\), with seven off-pole head clocks.
The polynomial \(\Delta=T K\) gives
\(LG+S Q_0=T K_0\), \(\deg T\le1\).
Off the pole \(w=Q_0/L\) exactly.

Choose an affine polynomial \(R\) by two actual scalar conditions:
\[
 R(\theta)=K_0(\theta)/Q_0(\theta),\qquad
 Q_0(\theta)R'(\theta)
       =K'_0(\theta)-Q'_0(\theta)R(\theta)+w_* R(\theta).
\]
With \(U=(K_0-Q_0 R)/L\), polynomial division is exact,
\(\deg U=6\) and \(U(\theta)=-w_*R(\theta)\).
Thus the true grade-six stage vector
\[
                    Z=U(c)+wR(c)-U(\tau)H
\]
is clean-only, including at every raw pole head by the exact
second condition. The scalar model is \(U\), no matter when the
pole first appears. The other genuine clean vector is
\(\Theta=P(c)-L(c)v-P(\tau)H\) of grade five.
We obtain the actual polynomial factorization \(K=L^2 U+P R\).

Substitute the factorization into the terminal equation:
\(L(G-TU)=Q_0(TR-S)\). Since \(Q_0(\theta)\ne0\),
\(G-TU=Q_0 V_3\). Moreover \(G(\theta)-T(\theta)U(\theta)=0\).
If \(G(\theta)=0\), the literal terminal forces \(S(\theta)=0\),
and the equation \(LG+S Q_0=T K_0\) forces \(T(\theta)=0\).
If \(G(\theta)\ne0\), then \(S(\theta)\ne0\),
\(T(\theta)R(\theta)=S(\theta)\), and
\(U(\theta)=G(\theta)R(\theta)/S(\theta)\) gives the same conclusion.
Therefore \(V_3=L V_2\) after a paid root and
\[
                   G=T U+P V_2,\quad S=T R-L^2 V_2,\quad
                                     \deg V_2\le2.
\]
The cap follows from \(\deg(TR)\le2,\deg S\le4\).
This holds for \(\deg P\le5\), not just quintics.

The ordinary \(bw\in U_r\) is already paid for the affine
factor, and the positive ordinary Lobatto pool at a fixed
pole requires an actual clean class there if it is a fixed
knot: the single nonzero head class has ordinary sum zero,
and the mask is ordinary silent. All other fixed knots also
have actual clean classes. Thus here the full numerical
\(B_\infty\) is exactly the ordinary 17-class space; \(\pi,E\)
are actual class sums and reverse-last insertion.
Any shared numerical clock still has its distinct literal
clean/head/mask classes.

## 2. Signed clean ratios including the actual shared head at the pole

The same clean-shadow construction as for the constant factor
now applies with the **true** \(Z,\Theta\). At a first proper
clean \(a\), if \(P(0)\ne0,\ P(a)\ne0\), choose
\(\Phi=Z-(\alpha+\zeta C)\Theta\) of grade six with model
\(F=x(x-a)Q_*\) and true zeros at \(0,a\).
This model is nonzero: if \(\deg P<5\) then \(U\) has larger
degree than the subtracted polynomial, and if \(\deg P=5\)
an identically zero \(F\) implies \(P\mid K\), impossible
since \(P\) has no zeros off pole on heads and the remaining
factor \(Q_0(\theta)\ne0\). More explicitly in the latter
case \(P\mid K\) would mean the degree-four \(Q_0\) divides
\(K_0\), though no off-pole head can be a zero of \(Q_0\)
and \(Q_0(\theta)\ne0\).
We obtain
\[
  G=T F+\gamma x(x-a)P,\qquad
  S=T\big(R+L^2(\alpha+\zeta x)\big)-\gamma L^2x(x-a).
                                                                    \tag{1}
\]
The \(\gamma=0\) case is the forbidden genuine unequal-center
primal \(J[xD/(x-u)](a)\) of the constant-factor
[clean reduction](../dirk14-m5-disjoint-invariant-quintic-clean-reduction/README.md):
\(F=G/T\) is then supported only at one other proper fixed clean
and the terminal and is zero throughout the actual prefix through
\(a\), contrary to its true nonzero primitive there.

For proper \(r\ne a,\theta\), \(\gamma\ne0\) gives
\(W_{\rm clean}(r)=\eta\gamma/[Q_*(r)G'(r)]\) exactly as
in the inactive proof: separate the physical head residue
from \(\eta L^2/(P K)-\eta T/(P G)\) when \(T(r)\ne0\);
at a shared zero \(T=P=G=0\) use
\(F(r)=K(r)/L(r)^2\) and
\(S(r)=-\gamma L(r)^2r(r-a)\), with the guarded \(L(r)\ne0\).

If \(\theta\) is itself a proper fixed knot different from
\(a\), its literal head must be subtracted separately from the
numerical pool. In this case \(T=tL\), \(t\ne0\), and
\({\cal C}_q=\eta/(Q_0K_0)-\eta t/(Q_0G)\).
At \(\theta\) the first fraction is regular, so the whole
numerical pool is \(-\eta t/[Q_0(\theta)G'(\theta)]\).
The actual head has signed class mass \(\eta/[w_*K_0(\theta)]\)
by the \(qw\)-pool. The clean value is therefore their difference.
From (1) and the actual shadow fit,
\[
 F(\theta)=-w_*K_0(\theta)/Q_0(\theta),\qquad
 G'(\theta)=t F(\theta)+\gamma\theta(\theta-a)Q_0(\theta).
\]
Hence that **clean class difference** is exactly
\(\eta\gamma/[Q_*(\theta)G'(\theta)]\), the same formula.
Here \(F(\theta)\ne0,\ \theta\ne0,a\), so all denominators
used are guarded. This step is not a division by \(T\) or \(P\)
at their common physical pole.

If \(P(a)=0\), use the actual \(\Phi=C\Theta\),
\(F=x(x-a)Q_*\), \(Q_*=P/(x-a)\). There are two ways this
can occur: if \(a\ne\theta\) then \(K(a)\ne0\) because no
off-pole head can have \(P=0\), and \(G=P=0\) forces
\(T=t(x-a)\); if \(a=\theta\) then \(\theta\) is fixed proper
and \(T=tL=t(x-a)\) by the actual terminal and simple
\(K=L K_0\). At proper \(r\ne a,\theta\) the signed clean
residue is \(-\eta t/[Q_*(r)G'(r)]\).
If \(a\ne\theta\) then \(\theta\) cannot be another fixed
proper knot: that would force \(T\) to have two roots.
Thus all four relevant proper clean ratios are paid.

If \(P(0)=0\), there is no head at 0 (\(\theta\ne0\))
and hence \(T=t x\). In this case \(\theta\) cannot be
a fixed proper node, by its other forced root of \(T\).
The actual grade-five clean \(\Theta\) clears all origin
rows and its model \(P=xQ_*\) yields the shifted
[anchored quartic grammar](../dirk14-m5-disjoint-invariant-quintic-anchored/README.md).
Its proper signed clean ratios are again
\(-\eta t/[Q_*(r)G'(r)]\) (no common root off the origin).
No actual vector \(w/c\) is used.

## 3. Which true insertion corrections are allowed here

In matched \(M_4=U_r\), all insertions advance in
\(W\mathcal P_1\) and the grade-nine pure two-line
refund applies. Therefore the preceding proof excludes
every one-amplitude simple active pole under that flag.

In unmatched \(M_4\), \(bv,bH\in\mathbb R d\) implies that
all off-pole raw nonclean ordinary weights are in
\(\mathbb R d\): off the pole the one nonzero \(v=Q_0\)
value on any head permits this conclusion, and a nonzero
\(bv\) is confined to the single clock of \(d\).
The actual \(b-E\beta=\nu d+\varepsilon e\) has only
one other local correction. If \(\theta\) is any fixed
Lobatto knot (proper or \(1\)), that correction necessarily
sits at a fixed label. If \(\theta\) is off grid, this
is also true **provided the entire raw ordinary row on
the unmasked pole belongs to \(\mathbb R d\)**.
A genuine second off-grid pole correction is not assumed away.

When the correction clock \(\sigma\) is fixed, it is
the sole possible deviation in the grade-nine signed pure
moments. A nonrefunded third requires
\(\sigma\in\{0,a,b,c_3\}\); a refunded third may also use
\(\sigma=1\) if there is ordinary raw pole weight at a
terminal-clock head. The homogeneous four/five forward
contacts and the four actual proper reverse ratios from §2
are therefore exactly the constant-remainder
[guarded arithmetic grammar](../dirk14-m5-disjoint-invariant-quintic-constant-remainder/README.md).
The reverse nodal erasure uses \(u=1-\sigma\),
including the repeated-origin factor \(u=0\) only in
the refunded case. The extra 720 \(u=0\) determinants
are independently replayed here; the other fixed
and binary contacts are byte-pinned. In the anchored
\(P(0)=0\) case the refunded third is already itself
excluded by the fixed sixth forward contact, and
the nonrefunded clocks are only the earlier advertised
set, so it requires no additional endpoint test.
This completes the one-amplitude subcharts just stated.

## 4. A varying proper pole also exits when its actual clean is the first proper

This is independent of the one-amplitude premise. Suppose
\(\theta\) is a proper fixed root of \(D\), and an actual
literal clean at \(a=\theta\) is first among the proper
clean rows. The actual \(\Phi=C\Theta\in E_6\) is already
clean-only with zeros \(0,a\) and model
\(F=x(x-a)Q_0\), since \(P=LQ_0\). Its actual contact
grammar is the same: \(K_A\Phi\in F_8\) zero through \(a\)
refunds \(b\); the actual \((C-b)\Phi\) pivot is in \(E_7\)
and gives the true grade-nine pure refund or correction.
Since \(T=tL\), all other proper signed clean ratios
are \(-\eta t/[Q_0(r)G'(r)]\) with no division on the pole.

At the actual pole choose the first two physically distinct
amplitudes as trace pivots on \(1,w\), ignoring any separate
mask. This is the causal two-pivot quotient of the
[active identity proof](../dirk14-m5-disjoint-simple-active-identity/README.md),
without its zero pooled \(q\) premise. The actual clean
first row \(i_a\) has \(w=0\). If a nonzero pole amplitude
occurs before \(i_a\), then both selected pivots occur
no later than \(i_a\): either two amplitudes had already
appeared, or the zero value at \(i_a\) is exactly the second.
Both ordinary pole coordinates, possibly signed, are
then **after all five other proper clean classes in reverse
retained chronology**. If none occurs before \(i_a\),
the first pivot is the actual clean \(w=0\), and the
ordinary beta row is entirely on that pivot by the \(bw\)
pool; its second retained head channel is zero ordinary
and nonzero signed by the \(qw\)-pool. In either case
the first four proper reverse ordinary contacts are
literally the other clean coordinates, with no hidden
weighted pole row interrupting them. If the pole's clean
coordinate is not retained, use \(y_6=1-\theta\) **only as
the sixth label of the fixed scalar enumeration**, never
as an alleged triangular actual receiver.

The pure grade-nine clean samples are evaluated at first
physical cleans, including the actual \(a=\theta\).
The ordinary insertion at those samples agrees with \(b\)
on the local trace \(1,w\), since the unit read is positive
and the \(w\)-read zero. Its difference from the causal
insertion \(E\beta\) is in \(U_r\), supported at \(\theta\)
only; away from \(\theta\) they agree. A nonrefunded third
therefore still has an effective reflected correction clock
in \(\{1,y_4,y_5,y_6\}\): if the changed insertion is at a
different clock from the effective non-\(d\) axis, the local
difference is in the \(d\) direction, and otherwise it is at
that axis's same clock \(a=\theta\). In the refunded branch
all possible correction labels are fixed. Hence the same exact
fixed/binary certificate applied to \(\Phi\) excludes this
varying-pole split. No assumption that varying raw amplitudes
are assigned identical signed mass is used.

## Replay

~~~sh
bash replay.sh
lean -j1 ActivePaidSplits.lean
sha256sum -c SHA256SUMS
~~~

The new fixed pass checks the **additional refunded \(u=0\)**
case with independent exact determinants at the two split places:
products (177615,189581,141435) mod 202751 and
(45736,53206,202909) mod 202987 in cofactor/nodal/mixed order;
the shell byte-pins and replays the previous nonidentity arithmetic
and unequal-center guards. The portable scalar module checks the
cleared proper-pole subtraction and the actual jet read. The
physical grades and chronology proofs are mathematical.

The remaining simple active nonidentity cases include:
off-grid \(\theta\) with unmatched \(M_4\) and a genuine additional
raw ordinary correction on that pole, and a variable proper pole
whose actual clean, if any, is not first proper. No wider
stage claim is made here.
