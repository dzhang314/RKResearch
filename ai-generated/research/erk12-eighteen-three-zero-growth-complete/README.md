# The last growing-ghost chart at exactly three ERK12 zero weights

**Result.** A strict real width-eighteen ordinary order-twelve
ERK tableau cannot have exactly three zero output weights,
\(f_5=5,\ f_6=6\), and
\[
          \dim(F_5\cap\ker B)=1,\qquad\dim(F_6\cap\ker B)=2 .
\]
Together with the other exact-three packets this rules out
**all real width-eighteen candidates with exactly three zero
weights**. The earlier all-live, sole-zero and two-zero exits
therefore force at least four zero weights at width eighteen.
The unrestricted real stage range remains \(18\)–\(21\);
four or more zero weights are not excluded here.

Use grade equal to rooted size minus one, the actual numerical
and pure banks \(E_j,F_j\), the actual adjoint spaces \(L_j\),
\(C=\operatorname{diag}(c)\), \(B=\operatorname{diag}(b)\),
\(G=\ker B\), and \(P_j\) for scalar polynomials of degree at
most \(j\), with \(P_j=0\) for \(j<0\). The
[one-pure growth ingress](../erk12-eighteen-three-zero-k1-stability/README.md)
gives all three ghosts internal, \(bA=b(I-C)\), \(L_5=\operatorname{Ann}(E_6)\)
of rank five, actual \(E_7,F_7\) of ranks \(15,9\), and
the rank-four invariant living projection \(\pi F_5=\pi F_6\).
Here \(\pi\) restricts to the fifteen actual rows of nonzero
ordinary weight in original physical order. The literal terminal
\(e_{18}\) is in \(E_6\), \(c_{18}=1\), \(Ae_{18}=0\), and
\(F_5,F_6\) are terminal-zero. Its true anchored model is \(XD\),
where
\[
                  D=132X^5-330X^4+300X^3-120X^2+20X-1.
\]
The five distinct roots of \(D\) are inside \((0,1)\).
Throughout, \(J\) is scalar primitive from zero, and
\(\mathcal J\) is the fixed invertible operator on the five
root values: interpolate the unique anchored polynomial
through degree five and apply \(J\).

## 1. Exact head-label count, including raw-only marks

The actual one-escape decomposition is
\[
 F_5=U+wP_{r-1},\qquad F_6=U+wP_r,\qquad
             \dim U=5-r,\quad 2\le r\le5 .
\]
Here \(U\) is the maximal \(C\)-invariant pure core. The lower
bound on \(r\) is the paid outgoing Hermite gain, and the
upper bound permits \(U=0\). No stability of \(F_5\cap G\)
is assumed. Set \(u=\dim(U\cap G)\), so \(u=0\) or \(1\).

A numerical label is an **effective actual head mark** if
the corresponding restriction of \(w\) is not in the local
\(U\) on that whole physical fibre. Let \(N\) count these,
and let \(m\) count the marks still effective after restriction
to living coordinates (modulo \(\pi U\)). Because \(\pi U\)
is invariant, its head powers on the \(m\) labels have ranks
\(\min(r,m)\) and \(\min(r+1,m)\) at grades five and six
in that quotient. Both ranks agree since \(\pi F_5=\pi F_6\).
Therefore \(m\le r\), and
\[
                 m=4-\dim(\pi U)=r-1+u .
\]
At an actual effective mark which is not effective living,
subtract one localized \(U\) vector matching its living read.
The remainder gives a nonzero element in the local raw
quotient \(G/(U\cap G)\). Distinct such labels use different
clock eigenspaces, so their count is at most \(3-u\).
Thus \(N\le (r-1+u)+(3-u)=r+2\). Noninvariance of the
true \(F_6\) requires \(N\ge r+2\) (otherwise its powers
already separate all its own head fibres). In particular
\[
                                  N=r+2 .
\]
This count includes the effective pure head at a zero-weight
physical row. It does not count a repeated numerical clock
twice or assume all three raw coordinates are independently
clearable in grade five.

Write the actual model relation
\[
                       XD(c)=e_{18}+u_0+wQ(c),
                                    \qquad u_0\in U,\quad\deg Q\le r .
\]
The local detector at each clock measures the restriction of
\(f(x)1+v(x)w\) modulo the genuine local \(U_x\).
Appending one physical row can impose at most one independent
local condition. Different clock fibres correct independently
since the **actual** \(U\) is invariant; thus every allowed
strict predecessor read can be cleared by one actual \(U\)
correction through grade five. The anchored numerical \(E_6\)
has rank 12, and its restriction off literal terminal has
kernel exactly the terminal axis; quotienting by \(U\)
therefore gives rank \(12-1-(5-r)=6+r\).
Consequently there are at least \(6+r\) effective physical
nonorigin/nonterminal reveals. At each one, the true advancing
input has \(f(0)=0,\deg f\le5,\ v\in P_{r-1}\); its true
grade-six primitive has scalar model \(Jf\) and new head
coefficient in \(P_r\). All the observed physical output
zeros up to the new reveal are paid by strictness.

## 2. Nonzero numerator: the same central cuts at larger length

For \(r=2,3\) the
[fixed nonzero-\(Q\) rules at length two](../erk12-eighteen-two-ghost-f6six-aligned-r2-forward-quotient/README.md#2-nonzero-q-the-fixed-central-rule-with-an-arbitrary-core)
and
[length three](../erk12-eighteen-two-ghost-f6six-aligned-r3-full-complete/README.md#2-the-fixed-central-proof-also-works-for-three-common-roots)
apply at exactly the measured ranks. Here are the additional
details for \(r=4,5\), using only those same genuine grades.

Gauge \(w\) by the local \(u_0/Q\) where \(Q\ne0\). Use \(T=\gcd(D,Q)\),
\(t=\deg T\), \(D_0=D/T\), \(q_0=Q/T\) and numerator
\(\Pi=q_0(f/X)+D_0v\) when \(Q(0)\ne0\).
When \(Q(0)=0\), replace \(Q\) by \(q=Q/X\) for the gcd and
put \(\Pi=q_0 f+D_0v\).
The target numerator degree is \(r+4-t\) in either case.
Their kernels are respectively \((f/X,v)=(D_0p,-q_0p)\),
\(p\in P_{t-1}\), or \((f,v)=(D_0p,-q_0p)\), \(p\in XP_{t-1}\).
Coprimeness, degrees and dimensions give onto maps and exactly
one free model value at each unbegun common root. The output
degree is \(r+5-t\). The model at any ordinary model node is
recovered by the same fixed numerator division as in the cited
proofs. A raw pole or zero-clock peer imposes precisely its
usual numerator zero, not a collapsed physical row.

The localized common-root input \(XD/(X-\gamma)-wQ/(X-\gamma)\)
is still through grade five: its two degrees are \(5\) and
at most \(r-1\). Its first detector reads the head nonzero,
else its fixed nonzero integral at \(\gamma\) could not be
canceled. It reads this zero-numerator input nonzero, too:
if the second detector exists the two zero output reads
would otherwise kill the same nonzero integral. If there is
no second detector, the input would clear on the entire
nonterminal tableau and \(Ae_{18}=0\) would force its
nonzero fixed primitive at 1 to vanish. Thus the first
common opening gives a finite nonzero tie, and the second
is genuine completion. All these checks use the first
actual detector after clearing any predecessor raw reads.

After \(m\) effective reveals, let \(u_*\) denote the number of
unbegun common roots. The exact model-value room is
\[
       W_m=zP_{r+4-m-u_*}+
              \operatorname{span}\{e_\gamma:\gamma\text{ unbegun}\}.
\]
The output has its polynomial bound one higher. Here \(z\)
contains the ordinary hull and the nonzero ties wherever a
model node remains. A free axis cannot coexist with a completed
or ordinary missing model node: its \(\Pi=0\) input would
have a nonzero fixed integral at that earlier missing node.
An ordinary step or completion introduces the next factor
\((C-a)\) on the allowed model room; an opening removes its
free axis and raises the polynomial exponent.
The two central cuts are \(j=r+2\) and \(j+1=r+3\);
the following physical slot \(j+2\) exists. Their polynomial
exponents are exactly \(2-u_*\), \(1-u_*\), as in the
length-three central proof. For clarity, its short cases
are as follows:
* At the second cut \(u_*=0\), a missing-support \(P_1\)
  normal/completion step is impossible by the fixed
  missing-support rigidity (with at most two remaining
  nodes it is their coordinate space, which the nonzero
  \(\mathcal J\) entries cannot preserve). If all model
  support had already disappeared, the first step that
  removed the very last coordinate would instead have
  sent its nonzero model axis to zero. With full support,
  a model-node step is forbidden by \(P_1\) rigidity.
  A preceding normal step is then the fixed two-cut
  \(P_2,P_1\) contradiction; a preceding final opening is
  the fixed switch contradiction for \(zP_1+\mathbb R e_\gamma\)
  advancing to \(zP_2\).
* If \(u_*=1\) at the second cut, a normal following step
  is the one-free \(P_0\) obstruction; a completion would
  leave that free axis beside a missing node. The preceding
  step cannot have been normal by one-free \(P_1\).
  Thus both are openings, the forbidden consecutive
  opening flags of the same fixed five-node rule.
* If \(u_*=2\) at the second cut, a preceding normal step
  makes the two \(H=\mathcal J^{-1}\) coordinate columns
  proportional off their two labels, contrary to the fixed
  Cauchy off-diagonals. If it was an opening, its input
  is the three free axes and its target \(zP_0\) plus two
  free axes. The two integral columns of those retained
  axes would be proportional at the other three nodes.
  The difference of their primitives, doubly anchored
  at zero and of degree at most six, is then an affine
  multiple of \(X^2D/((X-\beta)(X-\gamma))\).
  Both derivatives at those three nodes are zero (the
  original cardinals vanish there), so the affine factor
  is zero, contradicting invertibility of \(\mathcal J\).
  A completion with free axes is already forbidden.

If \(u_*=3\) or \(4\) at the second cut, both its actual
input (from the first cut) and its allowed output have
negative polynomial exponent, leaving only free coordinate
axes. With the same free set the nonzero entries of
\(\mathcal J\) preclude preservation of this proper coordinate
subspace. An opening would strictly decrease the dimension
of the free coordinate space and is likewise impossible.
If \(u_*=5\) still at the second cut, then \(r=5,\ U=0\) and
\(Q\) is a nonzero constant multiple of \(D\).
Before the first common opening an ordinary effective
reveal requires a nonmodel nonzero clock at which \(w\ne0\)
(by \(XD=wQ\) off terminal); the numerical origin is
anchored and cannot supply a reveal. There is only one
normal reveal per such label. But the second cut would
already have eight such distinct marks, while \(N=7\).
Thus \(u_*=5\) is impossible as well. This exhausts the
nonzero-\(Q\) case without requiring more than the fixed
length-three scalar checks.

## 3. Zero numerator: two forbidden successive completions

If \(Q=0\), all nonterminal clocks outside \(0,Z(D)\) have
their actual constant reads in the invariant \(U\) by the
model relation. Their ordinary pools vanish (isolate
literal terminal at clock 1). The genuine scalar rule
therefore has all seven fixed Lobatto scores: at most six
including 1 would contradict the positive integral of
\((1-X)\) times the squared hull on the other scores.
In particular every interior model constant has nonzero
ordinary pool. As in the
[true zero-numerator opening rule](../erk12-eighteen-two-ghost-f6six-aligned-r2-forward-quotient/README.md#3-zero-q-five-actual-openings-and-head-only-marks),
its first local detector must read both constant and head
nonzero. If it killed the head, the scalar cardinal at its
node would have a nonzero fixed primitive at a pure-silent
zero output. If the detector read only the head, the
cardinal clears through it; the later independent constant
detector (which must exist at a scored node) would then
force the same impossible scalar zero. Thus all five
model nodes genuinely open with nonzero ties
\(f(\xi)=z_\xi v(\xi)\), and a second reveal at one model
node completes that node and kills both reads. Any completion
before all five openings is impossible: the free anchored
cardinal at an unbegun different model node, with zero head
and all earlier actual masks cleared, has a nonzero primitive
at the completed model node.

Since the five roots themselves consume five of the \(N=r+2\)
head labels, \(r=2\) is already impossible. For \(r\ge3\) there
are at most \(r-3\) distinct foreign marks (including a possible
numeric zero), each imposing \(v(a)=0\). At least \(6+r\)
effective reveals and only five openings therefore guarantee
at least four completions. In particular the first two genuine
completion events exist.

Before first completion, with \(k\) already paid foreign marks,
their product can be absorbed into the still nonzero multiplier
\(z\) on the model grid. The input is \(zP_s\), \(s=r-1-k\);
\(2\le s\le4\). Completing a model node \(\gamma\) requires
\[
                   \mathcal J(zP_s)\subset(C-\gamma)zP_s .
\]
For \(s=2\) this is the fixed full-support \(P_2\) rigidity at
a model node, already checked in the
[length-three exit](../erk12-eighteen-two-ghost-f6six-aligned-r3-full-complete/README.md#4-closing-the-two-head-only-marks).
For \(s=4\) the input is all five coordinates but the target
vanishes at \(\gamma\), contradicting invertibility.
So \(s=3\). The row of \(\mathcal J\) at \(\gamma\) kills
\(zP_3\), hence the four Vandermonde tests on five distinct
nodes give
\[
               z_\xi=\frac{\kappa}{D'(\xi)\mathcal J_{\gamma,\xi}},
                                   \qquad \kappa\ne0 .
\]
Here the inverse integral entries are not being confused with
the entries of \(\mathcal J\); all entries of the latter
are nonzero.

At most one more foreign mark can occur before the second
completion, since \(k=r-4\) and the budget is \(r-3\).
Let \(\delta\ne\gamma\) be that second completion. Define
\[
         S_j=\sum_{\xi\in Z(D)}
           \frac{\mathcal J_{\delta,\xi}}{D'(\xi)\mathcal J_{\gamma,\xi}}
                        (\xi-\gamma)\xi^j,\qquad j=0,1,2 .
\]
Without another foreign mark the input is \(z(X-\gamma)P_2\),
and zero scalar output at \(\delta\) requires \(S_0=S_1=S_2=0\).
With another foreign mark at \(a\) it is
\(z(X-\gamma)(X-a)P_1\), requiring
\(S_1-aS_0=S_2-aS_1=0\).
Either case requires \(S_0S_2-S_1^2=0\).
The companion finite computation disproves this at **all
twenty ordered distinct pairs** of \(D\)-roots:
\[
 \begin{gathered}
 181\text{ prime},\quad D\text{ splits at }52,81,91,101,130,\qquad
 \prod_{\delta,\xi}\mathcal J_{\delta,\xi}=149\bmod181,\\
             \prod_{\gamma\ne\delta}(S_0 S_2-S_1^2)
                                            =8\bmod181 .
 \end{gathered}
\]
The five roots are distinct, nonzero and not 1; the leading
coefficient 132, the simple derivatives, the anchor and
all primitive denominators through six are units. The displayed
nonzero product of integral entries makes their reciprocals
admissible also. The product across all ordered pairs is
symmetric in the roots; in the finite free ordered-root
splitting algebra over \(\mathbb Z_{(181)}\), every denominator
and determinant is a unit because it is so at each split
residue ordering. Thus none vanishes in characteristic zero
on any choice of the real roots. This is not a numerical
root or near-zero test. It excludes the second completion
and finishes the last exactly-three-zero chart.

Run the exact receipt with `python3 replay.py` (stdlib only).
`TwoCompletion.lean` independently checks its modular
definition and the protected label/cut budgets with stock Lean.
The tableau argument is written; no native global ERK12
nonexistence theorem is claimed.
