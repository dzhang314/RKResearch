# The aligned full-backward rank-three ERK12 exit

**Theorem.** A strict real eighteen-stage ordinary order-twelve
tableau with exactly two zero output weights, noninvariant \(F_6\)
of rank six, one-escape \(r=3\), \(bA=b(I-C)\), and full true
backward rank \(\dim L_5=5\) does not exist. The genuinely new
case here is \(k=q_G=1\), where
\(k=\dim(F_5\cap\ker B)\) and \(q_G=\dim(E_6\cap\ker B)\).
The origin-marker case \(k=1,q_G=2\) is already ruled out
[at aligned full rank](../erk12-eighteen-two-ghost-f6six-q2-origin/README.md).
For \(k=2\) the [visible cubic](../erk12-eighteen-two-ghost-f6six-full-backward/README.md#4-a-true-terminal-factor-from-a-cubic-head-independent-of-tightness)
and [hidden cubic](../erk12-eighteen-two-ghost-f6six-feature-exit/README.md)
exits already cover all cases. This is not a minimum-backward
rank or unrestricted stage lower bound.

Use grade equal to rooted size minus one and the
[full-backward ingress](../erk12-eighteen-two-ghost-f6six-full-backward/README.md#1-when-the-true-tight-comparison-is-earned).
The true \(E_6\) has rank thirteen, the literal terminal
\(e_{18}\in E_6\) at clock one has model \(F_T=XD\),
\[
 D=132X^5-330X^4+300X^3-120X^2+20X-1,\qquad
 F_T(c)=e_{18}+u_0+wQ(c),\quad \deg Q\le3 .
\]
Here \(U\) is the two-dimensional invariant core,
\(F_5=U+wP_2(c), F_6=U+wP_3(c)\), and \(P_j\) denotes
scalar polynomials through degree \(j\). The actual
\(F_6\) reads are zero at literal terminal. Write \(\mathcal J\)
for the established fixed integral operator: on the five
roots \(Z(D)\subset(0,1)\), choose the unique anchored
degree-five interpolant and integrate from zero. All its
entries are nonzero by the [published fixed tests](../erk12-eighteen-common-root-causal-exit/README.md#3-three-fixed-model-tests).
No reverse tableau is assumed.

## 1. Actual prefix detectors and the grade shift

Apply the [literal terminal local quotient](../erk12-eighteen-two-ghost-f6six-aligned-r2-forward-quotient/README.md#1-actual-local-quotient-and-physical-reveals)
with the following exact head degree changes:
a true grade-five input is \(f(c)+wv(c)+u\),
\(f(0)=0,\deg f\le5,\deg v\le2,\ u\in U\),
and its true grade-six primitive has nominal \(Jf\)
with a new \(v_+\in P_3\).
Independently on each physical clock fibre, choose a genuine
local \(U\)-correction to clear any allowed prefix. Appending
a row adds at most one condition on the two coefficients of
\(f(x)1+v(x)w\) (restriction of \(U_x\) onto the previous
prefix is onto). Whenever input is cleared up to a reveal,
the actual strict advance has zero outputs through that reveal.
Thus every booked condition on the output is paid, also when
its detector uses several raw or living rows. The origin
is anchored and literal terminal is always intentionally
later. Neither any raw axis nor any uniform living mask is
assumed individually clearable in this step.
There are at least nine effective nonorigin/nonterminal
reveals, since the actual anchored \(E_6\) quotient by
\(U+\mathbb R e_{18}\) has rank \(12-2-1=9\).

For \(Q\ne0\) the gauge, foreign-pole and shared-zero
rules from the same [forward quotient proof](../erk12-eighteen-two-ghost-f6six-aligned-r2-forward-quotient/README.md#2-nonzero-q-the-fixed-central-rule-with-an-arbitrary-core)
are unchanged: remove the \(u_0\) component on \(Q\ne0\)
by gauging \(w\); at a pole with \(F_T\ne0\), constants
are themselves genuine \(U\) reads and the only effective
head condition is ordinary numerator zero. At an interior
common root \(\gamma\) use the same actual localized
grade-five test \(F_T/(X-\gamma)-wQ/(X-\gamma)\), correcting
\(U\) away from that fibre. The head degree is now at most
two, still paid. Its first local detector reads both \(w\)
and the localized test nonzero, by the nonzero primitive
at \(\gamma\) or at the literal terminal with \(Ae_{18}=0\).
Thus a first common reveal ties \(f(\gamma)\) to a
finite nonzero multiple of the numerator read, second
kills both, and an unbegun common node supplies a free
model coordinate. The same argument retains absent
or single-reveal common nodes.

If \(Q(0)\ne0\), let \(T=\gcd(D,Q)\), \(t=\deg T\le3\),
\(D_0=D/T,\ q_0=Q/T\).
The numerator is
\(\Pi=q_0(f/X)+D_0v\in P_{7-t}\). Its kernel consists
of \((f/X,v)=(D_0p,-q_0p)\), \(p\in P_{t-1}\).
If \(Q(0)=0\), use \(Q=Xq\), \(T=\gcd(D,q)\), \(t\le2\),
and instead \(\Pi=q_0f+D_0v\) with \(q_0=q/T\).
The kernel is \((f,v)=(D_0p,-q_0p),\ p\in XP_{t-1}\).
Both numerator maps are onto by the eight-dimensional
domain and kernel dimension \(t\), and their free
common-node scalar reads at fixed numerator are exactly
as in the cited proof. The anchored numeric-zero head
constraint in the second case is the normal \(\Pi(0)=0\).
The true degree-six output numerator is through
\(8-t\) in both cases. Thus the proof is a forward
grade-five-to-six test only.

## 2. The fixed central proof also works for three common roots

For a prefix of \(m\) effective reveals write \(u\) for the
number of unbegun common roots and \(z\) for the model
multiplier given by the ordinary hull and nonzero first
common ties, zero at completed nodes. The model input
room is exactly
\[
               W_m=zP_{7-m-u}+
                \operatorname{span}\{e_\gamma:
                            \gamma\text{ unbegun}\}.
\]
The output allowance has one extra numerator degree.
Here \(P_j=0\) for \(j<0\); a normal or completion
step at \(a\) advances to \((C-a)W_m\), while an
opening removes its free coordinate and increases the
head polynomial exponent. All these are numerical model
spaces, not collapsed physical stages.

A free common axis cannot coexist with **any missing
model node**: its actual representative with \(\Pi=0\)
is zero on the measured physical prefix; its strict output
at an already completed node or an ordinary model
dormant has scalar value zero there by the true local
detectors, contrary to the nonzero integral entry.
Likewise that free axis prohibits a new missing node in
the next physical reveal. An ordinary fixed normal is
necessarily dormant modulo \(U\) because \(w=F_T/Q=0\);
the missing-node argument therefore works even on
unequal core or raw amplitudes as in the cited proof.

Use cuts \(m=5,6\); slot 7 exists by the reveal count.

* If \(u=0\) at cut 6 and support is missing, the room
  is \(zP_1\). With at least three nonzero nodes use
  the [missing-support rigidity](../erk12-eighteen-common-root-causal-exit/README.md#3-three-fixed-model-tests)
  on its normal/completion step; multiplication by
  \(C-a\) remains injective. With one or two remaining
  nodes the room is their coordinate support and its
  integral cannot stay there. If there are none,
  consider the step up to cut 6 that first removed
  the last model node. Before it there was one model
  axis, with no free node by the prior missing-support
  guard, and nonnegative allowed numerator degree.
  A nonzero axis cannot advance into zero.
* If \(u=0\) and support is full at cut 6, a normal fixed
  dormant or completion at slot 7 is excluded by the
  published model-node \(P_1\) rigidity. If slot 6 was
  ordinary as well, the two consecutive \(P_2,P_1\)
  full-support rooms give the [coprime two-cut contradiction](../erk12-eighteen-rank-two-coprime-exit/README.md#3-contradiction-at-the-two-successive-physical-reveal-clocks).
  If slot 6 was the final opening, the earlier
  \(zP_1+\mathbb R e_\gamma\) goes to \(zP_2\); the
  subsequent full-support \(P_1\) rigidity and the
  published [fixed switch test](../erk12-eighteen-common-root-causal-exit/README.md#3-three-fixed-model-tests)
  exclude this.
* If \(u=1\) at cut 6, a normal slot 7 is excluded by
  [one-free \(P_0\) rigidity](../erk12-eighteen-two-ghost-f6six-feature-exit/README.md#3-new-forward-rigidity-with-one-free-model-node).
  Completion would leave a free axis and a missing node.
  Thus slot 7 is the last opening. A normal slot 6 would
  be the same one-free obstruction with \(P_1\).
  So slot 6 is also an opening; the exact flags are
  the [forbidden consecutive openings](../erk12-eighteen-two-ghost-f6six-feature-exit/README.md#4-exhausting-central-reveal-chronologies).
* If \(u=2\) at cut 6 and slot 6 is normal, the previous
  room is \(zP_0+\mathbb R e_\beta+\mathbb R e_\gamma\).
  Applying \(H=\mathcal J^{-1}\) to the normal step
  would make the two columns \(He_\beta,He_\gamma\)
  proportional on the other three nodes; the published
  scaled Cauchy off-diagonals forbid this.
  Otherwise slot 6 is a first opening out of **three**
  free nodes. Before it \(W_5\) is their three-dimensional
  coordinate space; afterward \(W_6^+=zP_0+\mathbb R
  e_\beta+\mathbb R e_\gamma\), where \(\beta,\gamma\)
  are the two still-free nodes. The integral columns of
  each of these two axes would then be proportional
  on the other three model nodes. This is impossible:
  their primitive difference is anchored doubly at zero,
  has those three roots, and has degree at most six.
  Thus it is \(X^2 D/((X-\beta)(X-\gamma))\) times an
  affine polynomial. Its derivative at those three
  nodes vanishes, since both underlying cardinal
  inputs vanish there. Simplicity of the three roots
  makes the affine factor zero; invertibility of
  \(\mathcal J\) rules out a globally dependent pair.
* If \(u=3\) at cut 6, nothing has yet opened. Slot 6
  is normal and \(W_5\) and its target are both the
  same three free axes, which the nonzero integral
  entries cannot preserve.

This exhausts \(t\le3\), including a true cubic common-root
denominator and poles in the physical core. Thus \(Q\ne0\)
is impossible independently of actual \(E_7,E_8\) ranks.

## 3. The actual zero-denominator census

For \(Q=0\) keep \(k=q_G=1\).
The exact [living annihilator](../erk12-eighteen-two-ghost-f6six-minimum-backward/README.md#1-minimum-rank-fixes-the-backward-orbit)
is \(V=BF_5=BU+(Bw)P_2(c)\); its only localized rows
are in \(BU\). Choose \(w\) in the clock complement of the
living core. This is a genuine \(U\)-gauge on the original
rows. Let \(N\) count its effective living head labels.
There are at least five by noninvariance of the living
\(F_6\), since otherwise the four head powers would give
an invariant head or no later effective clock.
In fact \(N\ge7\): if \(N\le6\), the actual first and
square moments \(bwP_8=0,\ bw^2P_5=0\) force every
first and square pool zero. They are paid by the genuine
\(w,Cw,C^2w\in F_5\) and marks distributed across the
two factors for the square. Then each nonzero localized
\(Bw\) kills \(E_6\) (the core test is the paid \(buw=0\)
with the local \(u\)). It lies in the exact living
annihilator \(V\), hence in \(BU\), incompatible with
the effective complement. There is no \(b^{-1}\)
taken on a raw ghost.

The terminal relation confines living heads to the
six roots of \(F_T\) and the sole living core clock
\(\eta\). Thus \(N=7,\ \eta\notin \{0,Z(D)\}\);
\(\eta=1\) is allowed and literal terminal is distinct
from the mask. The first pools all vanish, so
each of seven labels needs at least two living heads.
At \(\eta\) the actual \(u_0\) supplies the uniform
nonterminal indicator on all living peers there, since
\(F_T(\eta)\ne0\). If two living rows exhaust this
mask, they have opposite weights and equal \(w\) by
the first pool; their head is removable, a contradiction.
A living origin would leave exactly those fourteen
head rows plus the two literal endpoints, impossible.

Origin is therefore a ghost, and the other actual
ghost is a literal pure axis (the pure line vanishes
at origin). Clear its read in \(w\) and in the live
core generator by this true axis, even if it shares
\(\eta\). Now there are exactly two living head peers
at each of \(0,Z(D)\), exactly three nonterminal
living rows at \(\eta\), and literal terminal.
Indeed the sixteen live slots allow precisely one
spare beyond fourteen heads and the terminal, and
the uniform \(\eta\)-mask cannot be just a pair.
The three amplitudes there must be distinct: the
zero ordinary and first head pools would force
zero weight in a singleton amplitude group, and
one common amplitude is removable. At each fixed
root there are exactly two distinct head amplitudes:
ordinary quadrature is exactly on the fixed seven
Lobatto labels (the foreign \(\eta\) pool is zero),
so their ordinary pool is positive and their first
head pool is zero.

Thus the actual reveal list has five model openings,
five corresponding completions, and exactly two
head-only marks, at \(0,\eta\). The raw origin is
anchored and the other raw axis clears separately.
At \(\eta\) the first amplitude can always be
cleared by its indicator, the second imposes
\(v(\eta)=0\), and the third imposes nothing new
for these actual grade-five and grade-six reads.
At a model node the first tie is \(f=z_\gamma v\)
with \(z_\gamma\ne0\), and completion requires
both zero. Every opening precedes every completion,
by testing the free integral axis of an unopened
different node. The forward operator on these
rooms uses actual input \(v\in P_2\) and its output
\(v_+\in P_3\).

## 4. Closing the two head-only marks

If exactly one head-only mark \(a\) is before the
fifth opening, at that final opening the input is
\(ZP_1+\mathbb R e_\gamma\), the output \(ZP_2\),
where \(Z=(X-a)z\) is the ultimately full-support
multiplier and \(\gamma\) is last to open. The
next effective event after all opens has full
input \(ZP_1\) and output its clock factor times
it. The published \(P_1\) rigidity makes \(Z\)
one of the permitted full-support profiles, so
the fixed switch test forbids the preceding opening.
This argument does not require one-free \(P_2\)
rigidity.

If both head-only marks occur early, a second mark
after the fourth opening acts on a one-free \(P_1\)
room (the first mark has already paid one head
root), impossible. If both were before the fourth,
two paid head roots leave the grade-five head only
one remaining coefficient. The final two opens
give the published forbidden consecutive-opening
flags with full multiplier
\((X-a)(X-b)z\).
Thus neither mark can occur early.

After all five opens the first event has full
input \(zP_2\). The full-support \(P_2\) rigidity
also applies when its new clock is a model node:
the proof only used invertibility of \(H(C-a)\)
to infer that its read \(H((C-a)z)\) on the
initial multiplier is nonzero; this follows from
full support and invertibility of \(H\).
The remaining four nodes still separate \(P_2\).
Thus the first event has clock 0 or 1, not a
completion. After that head mark the next
event has full input \((X-a)zP_1\), which similarly
forces 0 or 1. The two marks are distinct, so
they would be precisely 0 and 1 in some order.
At a zero-clock step its multiplier is an anchored
monomial by the fixed rigidity lemma; at a clock-one
step it is proportional to \(X^2D'/(X-1)^d\).
The consecutive multipliers differ by the first
clock factor. On the five nodes of \(D\) all
monomials have common sign, whereas \(D'\) has
alternating signs and multiplication by \(X\)
or \(X-1\) cannot change that pattern. Therefore
the two physical steps cannot both hold.

This closes \(Q=0\) and completes the full-backward
rank-three exit. The portable module and direct
finite replay independently check the off-two-node
integral column condition and grade/count arithmetic;
the actual rooted and model-space reductions are
written proofs.
