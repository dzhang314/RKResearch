# The saturated invariant feature chart at physical ghosts 2 and 3 cannot occur

**Result.** There is no strict real eighteen-stage ordinary order-twelve ERK
tableau with exactly two zero output weights, noninvariant \(F_6\) of rank six,
one-escape parameter \(r=3\), aligned full backward rank
\(bA=b(I-C),\ \dim L_5=5\), and \(F_3=G=\ker B\).
In this entrance the two ghosts are physical 2 and 3. The
[square-pole reduction](../erk12-eighteen-two-ghost-f6six-square-pole/README.md)
leaves just one saturated invariant numerical \(E_8\) chart. This packet
excludes it using only the original forward primitive, without invoking any
ordinary order or reverse-stage flags for a singular weighted adjoint.
Physical repeated clocks and repeated features are kept distinct where
necessary. Other two-zero topologies and the unrestricted stage gap are outside
this result.

Use grade equal to rooted size minus one and the notation of the
square-pole reduction. Put \(D=132X^5-330X^4+300X^3-120X^2+20X-1\),
with its five distinct simple real roots in \((0,1)\);
\(D=-1\) at zero and \(D=1\) at one. Write \(J\) for the scalar primitive
from zero. The actual facts from the reduction are
\[
\begin{split}
 F_4&=G+wP_1,\quad F_5=G+wP_2,\quad F_6=G+wP_3,\quad
 G=\langle e_2,e_3\rangle,\\
 E_6&=P_6(c)\oplus F_6,\quad
 \operatorname{Ann}(E_6)=K_2\oplus (Bw)P_2,\\
 E_8&=\mathcal E_9 \text{ is clock-invariant of rank sixteen},
 \qquad K_2=\operatorname{Ann}(E_8).
\end{split}
\]
Here \(P_j\) denotes scalar polynomials through degree \(j\).
The actual living coordinates have precisely fourteen distinct
\((c_i,w_i)\) features and at most two head amplitudes (counting zero)
at each clock. \(K_2\) is exactly their within-feature contrast space,
zero on both ghosts. The raw ghost reads of \(w\) are zero.
The literal terminal \(e_{18}\in E_6\) has model \(XD\) at clock 1 and
\[
                     XD(c)=e_{18}+g+wQ(c),\qquad g\in G,\quad\deg Q\le3 .
\]
The notation \(XD(c)\) means evaluation of \(XD\) at \(c\).
The rank-fourteen clock comparison \(E_6+CE_6\) has
exactly one formal relation, with scalar part proportional to
\(H_*=X(X-1)D\). The remaining saturated case has \(Q(0)=0\),
\(s=\deg\gcd(XD,Q)\in\{1,2,3\}\), and \(N=13-s\) head labels.
Each nonzero common root has an actual nonfitting head, plus exactly
one second distinct feature at that clock. All living dormant
features other than the two endpoint features lie at such common
roots. Two further physical slots are duplicate copies of already
counted features; they are not asserted to have zero output weight.

## 1. The actual pooled origin marker

At any living dormant feature \((x,0)\), let \(\chi_x\) be the
column indicator of **all** its physical peers. It kills every row
in \(K_2\) and is paired to zero by \((Bw)P_2\); hence it genuinely
belongs to \(E_6\). Write its scalar model \(f_x\) as
\(f_x(c)=\chi_x+g_x+wQ_x(c)\).
The true \(C-x\) mark kills \(\chi_x\), leaving a formal first
comparison relation with scalar part \((X-x)f_x\).
The model is nonzero (its value at its dormant feature is 1),
so this scalar polynomial is a nonzero multiple of \(H_*\).
Thus \(f_x\) is the fixed seven-node Lobatto cardinal
\(H_*/((X-x)H_*'(x))\), and the total ordinary weight of the
dormant feature is its positive Lobatto weight. This uses the
actual repeated cohort, not a literal indicator for an arbitrarily
selected peer.

In particular \(\chi_0\) includes the living physical origin, and
\(f_0=(X-1)D\). Comparing the \(C\) mark of this model with the
\(C-I\) mark of the actual terminal model, and using at least ten
head labels, gives the polynomial identity
\(XQ_0=(X-1)Q\). Put \(q=Q/X\), a nonzero polynomial of degree at
most two. Subtract the two actual models:
\[
                       D(c)=e_{18}-\chi_0+g_*+wq(c),\qquad g_*\in G .
\]
In particular the origin clock itself, if it also has a nonzero
head amplitude, obeys \(D(0)=wq(0)\). There is no nonfitting
origin head. At \(1\) the only dormant feature is the literal
terminal, by the original terminal identity.

Let \(T=\gcd(D,q)\) be monic and \(t=\deg T=s-1\).
Exclude the endpoint features \(\chi_0,e_{18}\) from the reveal list.
There are then exactly twelve living features:
\(12-2t\) normal labels, each with one feature and
\(D=wq\ne0\), and exactly two distinct features at each of the
\(t\) common roots, where \(t=0,1,2\).
Normal labels avoid the five fixed model roots but may be
0 or 1 if they carry a nonzero head amplitude. The normal
labels are distinct from one another. Count their **first
physical appearances**, and at a common root count the
first physical appearance of each distinct amplitude.
Later copies of that same feature are not new reveals.
The origin feature, including its copies, will have zero
input by the exact scalar anchor; the literal terminal
is later than every reveal. The two raw ghosts will always
be individually cleared using their genuine grade-three axes.

## 2. The first paid common-root primitive and the actual reveal flags

For a common root \(\gamma\), use the genuine grade-five input
\[
 C\bigl[(D/(X-\gamma))(c)-w(q/(X-\gamma))(c)-g_\gamma\bigr],
 \qquad g_\gamma\in G
\]
with its two ghost reads cleared. The unmarked scalar degree
is four and the head coefficient after the mark has degree
at most two. The numerical input is zero on all living
features other than the two at \(\gamma\) and the literal
terminal; the origin feature was killed by the mark.
The actual primitive model at \(\gamma\) is
\(J[XD/(X-\gamma)](\gamma)\ne0\) by the
[fixed omitted-root check](../erk12-eighteen-two-pair-middle-geometry/README.md#1-ingress-and-the-true-grade-four-localized-test).
At the first reveal of \(\gamma\) strictness forces the output
zero. Thus its head amplitude is nonzero (otherwise the true
\(F_6\) correction there would be zero). If this first
feature's input were zero, its every physical duplicate input
would also be zero. All strict predecessors of the second
reveal would then be zero. The two zero outputs at that same
clock and two different amplitudes would force the scalar
model zero there, a contradiction. Both nonvanishing guards
are thereby paid on actual primal rows, even if one feature
is dormant or repeated.

Put \(D_0=D/T,\ q_0=q/T\). The genuine grade-five input, with
both ghost reads cleared, is
\(f(c)+wv(c)+g\) with \(f(0)=0,\deg f\le5,\deg v\le2,\ g\in G\).
Every polynomial numerator
\[
                           \Pi=q_0f+D_0v\in P_{7-t}
\]
occurs, and before imposing any causal constraints the \(t\)
values \(f(\gamma)\) at the common roots are free for fixed
\(\Pi\). Indeed the kernel is precisely
\(f=D_0 p,\ v=-q_0 p\), \(p\in XP_{t-1}\), by coprimeness and
the actual origin anchor. Its dimension is \(t\), evaluation
at the \(t\) common roots is bijective, and the domain has
dimension eight. For \(t=0\) this kernel is zero.

At a normal reveal at \(x\), zero input is exactly \(\Pi(x)=0\).
At a common root begun but not complete, the first amplitude
forces exactly \(f(\gamma)=\tau_\gamma\Pi(\gamma)\), with
\[
          \tau_\gamma=-\frac{w_\gamma}{D_0(\gamma)-q_0(\gamma)w_\gamma}\ne0
\]
by the two preceding guards. If both features have revealed,
then \(f(\gamma)=\Pi(\gamma)=0\). If neither has revealed,
\(f(\gamma)\) remains free.

For a prefix of \(m\) reveals let \(p_m\) be the monic hull
of normal revealed labels and completed common labels.
Let \(u\) be the number of unbegun common roots.
We use five-dimensional virtual evaluation space at the
fixed roots of \(D\), not physical stage coordinates.
The space \(W_m\) of allowable input models on these
nodes is exactly
\[
  W_m=zP_{7-m-u}+\operatorname{span}\{e_\gamma:
                              \gamma\text{ unbegun}\}.
\]
Here \(P_j=0\) for negative \(j\), \(e_\gamma\) is the
virtual unit vector at its model node, and the multiplier
\(z\) equals \(p_m/q_0\) on the noncommon model nodes,
\(\tau_\gamma p_m(\gamma)\) at open common nodes, and zero
at completed nodes. Its values at the free nodes are irrelevant.
Indeed \(\deg p_m=m-t+u\), and the polynomial quotient
\(\Pi/p_m\) ranges precisely over the displayed degree room.
Every listed nonzero multiplier is nonzero because the roots
of \(p_m\) are the distinct revealed normal and completed labels.

Every input pair in this space is represented with both actual
ghost reads zero. It is then zero before the next physical reveal:
the origin feature is zero by anchor, the terminal is later,
and each predecessor feature is either previously revealed
or a duplicate of one already revealed. Strictness gives
zero output at every physical row through that next reveal.
The grade-six primitive has scalar model \(J f\) and head
coefficient in \(P_3\), so its numerator is through degree
\(8-t\). Its zero reads imply the corresponding next-prefix
conditions. Let \(\mathcal J\) denote integration of the uniquely
anchored degree-five interpolant from the five fixed model nodes.
Thus \(\mathcal J W_m\subset W_{m+1}^+\), where the output
space is computed with numerator bound \(8-t\) in place of
\(7-t\).

Two rules used below follow immediately. For a normal step or
completion at \(a\), the number of free nodes is unchanged and
the hull gains \(X-a\), so
\[
                         W_{m+1}^+=(C-a)W_m.
\]
Here \(C\) on the virtual space denotes multiplication by its
five model-node values. The clock \(a\) is not a free model
node. For a first reveal of a common root, the hull is unchanged,
that coordinate is no longer free, and the degree exponent
increases by one. The previously defined multipliers on the
other constrained nodes are unchanged. In all equality uses
below the two spaces have equal dimensions, from their ranks
on at least three fixed nodes and the displayed independent
free axes. The operator \(\mathcal J\) is invertible: its
primitive has a double origin zero, and five further roots
would exceed degree six. Thus a normal or completion step
gives the necessary inclusion \(H(C-a)W_m\subset W_m\)
whenever \(C-a\) is injective on that room, where
\(H=\mathcal J^{-1}\). For the steps below this injectivity
follows from the nonremoved model nodes separating the room's
degree-zero, -one or -two polynomials; free axes are not removed.

## 3. New forward rigidity with one free model node

We use the established
[five-node commutator and full-support rigidity](../erk12-eighteen-rank-two-coprime-exit/README.md#2-a-five-node-invariant-subspace-rigidity-lemma)
and the
[missing-node and fixed switch tests](../erk12-eighteen-common-root-causal-exit/README.md#3-three-fixed-model-tests).
In particular, for \(U_*=X^2D'\) at the model nodes,
\[
 [H,C]=I-U_*\ell,\qquad
 (H e_\gamma)(x)=\frac{U_*(x)}{U_*(\gamma)(x-\gamma)}
           \quad(x\ne\gamma).
\]
Here \(\ell(v)\) is the coefficient of \(X^4\) in
the interpolant of \(v/X^2\), divided by 132.
The fixed integral operator has all its entries nonzero.

**One-free lemma.** Suppose \(k=0\) or 1 and \(z\) is nonzero
on the four nodes other than a free node \(\gamma\).
Then \(W=zP_k+\mathbb R e_\gamma\) cannot be invariant under
\(H(C-a)\) for any \(a\ne\gamma\).
Indeed invariance applied to \(e_\gamma\) shows that
\(H e_\gamma\) belongs to \(W\). On the other four nodes the
off-diagonal formula therefore gives
\[
                  R=U_*/z=(X-\gamma)L,\qquad \deg L\le k
\]
as node values, with \(R\) nonzero there.
Set \(z(\gamma)=0\) using the free axis. Write
\(\widehat D=D/(X-\gamma)\), \(\nu=X^2(X-\gamma)\).
For \(f\in P_k\) the unique polynomial with values \(zf\)
and a double zero at 0 has the form \(\nu\widehat U_f\),
\(\deg\widehat U_f\le3\). In fact it also vanishes at \(\gamma\).
At the remaining four roots, \(U_*=\nu\widehat D'\), whence
\[
                   R\widehat U_f=f\widehat D'+\widehat D S_f,
                     \qquad \deg S_f\le k .
\]
This is polynomial division at four distinct nodes.
To apply \(H\) to \((C-a)zf\), first subtract
\(t_f\nu\widehat D\) from \((X-a)\nu\widehat U_f\)
to keep the interpolant degree at most six; here
\(t_f=[X^3]\widehat U_f/132\).
Differentiate and divide by \(z\) at the four nodes.
With the fixed Jacobi logarithmic derivative
\(D''/D'=-2/X+2/(1-X)\) there, the result is
\[
 \frac{H(C-a)(zf)}z
  =(X-a)f'+f+(X-a)
     \left(\frac{2}{1-X}-\frac{1}{X-\gamma}-\frac{R'}R\right)f
     +(X-a)S_f-t_fR .
\]
The last two terms together are of degree at most \(k\):
their possible leading term cancels by the top coefficient
of the exact division identity.
Thus the diagonal multiplier
\[
             (X-a)\left(\frac2{1-X}-\frac2{X-\gamma}-\frac{L'}L\right)
\]
must preserve \(P_k\) on four distinct nodes. It is a constant:
test 1, and for \(k=1\) also \(X\), using degree-two
separation on these nodes. Clearing \((1-X)(X-\gamma)L\)
gives a polynomial of degree at most \(k+2\le3\),
so the equality is a polynomial identity. Writing
\(F=(1-X)^2(X-\gamma)^2L\), it says
\(-(X-a)F'=\text{constant}\cdot F\).
Its two distinct roots \(1,\gamma\) each have positive
multiplicity and would both have to equal \(a\), impossible.
This proof permits \(a\) to be another model node, as it
can be at a completion step.

## 4. Exhausting central reveal chronologies

Use input cuts \(m=5,6\) out of twelve reveals.

* **No common roots.** The two consecutive normal rooms are
  \(zP_2,(X-a)zP_1\) with full model support. The established
  [two-flag rigidity contradiction](../erk12-eighteen-rank-two-coprime-exit/README.md#3-contradiction-at-the-two-successive-physical-reveal-clocks)
  applies without any reverse argument. The two distinct
  physical normal clocks would have to be 0 and 1 in either
  order; the two profiles cannot match.
* **All roots begun at cut 6, at least one complete.**
  The room is \(zP_1\) with a missing model node and at least
  three nonzero ones. The next normal step or completion gives
  its forbidden invariant \(H(C-a)\) room by the
  established missing-node test.
* **All roots open at cut 6.** The room is full-support \(zP_1\).
  A completion in slot 7 is impossible by full-support rigidity,
  since \(a=\gamma\in(0,1)\). Thus slot 7 is normal.
  If slot 6 was normal too, use the consecutive full-support
  \(P_2,P_1\) contradiction. Otherwise slot 6 was the first
  reveal at some \(\gamma\); the preceding input room is
  \(zP_1+\mathbb R e_\gamma\), and the grade-six output is
  \(zP_2\). Hence \(H(zP_2)=zP_1+\mathbb R e_\gamma\).
  The normal step at slot 7 makes \(z\) one of the seven
  full-support \(P_1\) rigidity profiles; the fixed switch test
  excludes \(Hz\in zP_1\) off \(\gamma\).
* **Exactly one common root and it is unbegun at cut 6.**
  Slot 6 was normal and at cut 5 the room is
  \(zP_1+\mathbb R e_\gamma\) with support on all four
  other nodes. The new one-free lemma rules out that step.
* **Two common roots, one complete and one unbegun at cut 6.**
  Call them \(\alpha,\gamma\) respectively.
  The room is \(zP_0+\mathbb R e_\gamma\), zero at \(\alpha\)
  and nonzero on the three other model nodes.
  A normal step would put \(H e_\gamma\) in that room, although
  its \(\alpha\) entry is nonzero. An opening at \(\gamma\)
  gives output \(z'P_1\) with \(z'(\alpha)=0\) and
  \(z'=z\) on those three nodes. Inverting places
  \(Hz',H(Cz')\) in the old room. At \(\alpha\) the commutator
  forces \(\ell(z')=0\); on the three nodes their proportional
  reads and the commutator then force \(Hz'=0\) there as well.
  Thus \(Hz'\) is supported exactly at \(\gamma\), so \(z'\)
  is a multiple of \(\mathcal J e_\gamma\), contradicting its
  zero \(\alpha\) read.
* **Two common roots, both unbegun at cut 6.** Slot 6 was normal.
  At cut 5 the room is \(zP_0+\mathbb R e_\alpha+\mathbb R e_\gamma\).
  Invariance for that step would make the two columns
  \(H e_\alpha,H e_\gamma\) proportional on the three
  other fixed nodes. The scaled Cauchy formula shows that
  their ratio is a nonzero multiple of
  \((X-\gamma)/(X-\alpha)\), which is not constant at two
  distinct such nodes.
* **Two common roots, one open and one unbegun at cut 6.**
  Call them \(\alpha,\gamma\) respectively. If \(\alpha\)
  opened before slot 6, that normal step has input
  \(zP_1+\mathbb R e_\gamma\) and is forbidden by the one-free
  lemma. Thus \(\alpha\) opens at slot 6. The room at cut 6
  is \(zP_0+\mathbb R e_\gamma\), full on the other four nodes.
  A normal step or completion in slot 7 is again forbidden
  by the one-free lemma (now \(k=0\)).
  Therefore \(\gamma\) opens at slot 7.

Only the last two consecutive openings remain. Let \(z\) be the
full-support profile created by opening both roots; the hull
was unchanged across those two steps. The exact two primitive
flags and their dimensions give
\[
 \begin{split}
 H(zP_1+\mathbb R e_\gamma)&=zP_0+\mathbb R e_\alpha+\mathbb R e_\gamma,\\
 H(zP_1)&=zP_0+\mathbb R e_\gamma.
 \end{split}
\]
On the three fixed nodes except \(\alpha,\gamma\), the first
identity makes \(H e_\gamma\) proportional to \(z\).
On all four nodes except \(\gamma\), the second identity gives
\(Hz=A z,\ H(Cz)=B z\) for constants \(A,B\) there.
The commutator gives \(B-AX=1-U_*\ell(z)/z\).
Here \(\ell(z)\ne0\): otherwise \(A=0\), and thus \(z\)
would be a nonzero multiple of \(\mathcal J e_\gamma\); its
interpolated primitive has degree six with nonzero leading
coefficient, since its input is
\(XD/((X-\gamma)\gamma D'(\gamma))\).
Consequently \(U_*/z\) is affine on all four nodes except
\(\gamma\). It is proportional to \(X-\gamma\) on three
of them by the first identity, and hence on all four.
It follows that \(z=\mu H e_\gamma+\eta e_\gamma\), \(\mu\ne0\),
and the second identity would make
\(H^2e_\gamma/H e_\gamma\) constant off \(\gamma\).

For completeness its exact value at those four nodes is
\[
          \frac{(H^2e_\gamma)(X)}{(H e_\gamma)(X)}
              =\frac2{1-X}-\frac2{X-\gamma}+\frac2\gamma .
\]
To see this, let \(p\) be the derivative of
\(X^2D/((X-\gamma)\gamma^2D'(\gamma))\).
It interpolates \(H e_\gamma\).
Its double-origin-anchored primitive interpolant is
\(p+2XD/(\gamma^3D'(\gamma))\), of degree at most six:
it keeps the node values and kills the first derivative at zero.
Differentiate at the other four nodes and divide by \(p\);
the displayed identity follows from
\(D''/D'=-2/X+2/(1-X)\) there.
If this ratio were constant, clearing the two linear denominators
would give a polynomial of degree at most two vanishing at four
points. That polynomial cannot vanish identically by its read at
1, which is \(2(1-\gamma)\ne0\).
The last opening chronology is therefore impossible.

The preceding cases exhaust \(t=0,1,2\). Both original ghost
corrections and every repeated-clock feature were retained in the
proof of the actual primitive flags. The exact split replay and
portable Lean module below check the new double-pole derivative
ratio independently on all fixed-root choices; the full
rooted-order and virtual-space implication is mathematical.
