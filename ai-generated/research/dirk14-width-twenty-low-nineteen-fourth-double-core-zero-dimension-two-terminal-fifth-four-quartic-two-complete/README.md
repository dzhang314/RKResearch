# A genuine two-pair terminal zero core cannot have quartic pure rank two

**Scoped theorem.** No real ordinary lower triangular twenty-stage
Runge–Kutta method of order fourteen has
\[
 (e_6,\ldots,e_{12})=(12,14,15,16,18,19,20),\qquad
 \dim U=3,\qquad \dim U_0\ge2,\qquad f_4=2,\quad f_5=4 .
\]
Grade is rooted size minus one, \(M_j=\operatorname{Ann}E_{13-j}\),
\(K=M_3\), \(U\) is the maximal clock-invariant part of \(M_4\),
and \(U_0\) is its part at reflected clock zero. This leaves
quartic rank three at fifth rank four, and fifth rank three,
outside the conclusion.

## 1. Actual mark and paired weights of any remaining candidate

Use the
[two-class trims](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-dimension-two-terminal-fifth-four-class-trim/README.md).
They already exclude nonterminal, dimension three, and every
dimension-two fifth-four layout except two true physical pairs:
\(B=\{o,p\}\), \(T=\{r,s\}\) with \(o<p<r<s\) in forward
order, all clock one. No separate clock-one row is before \(p\).
Both pairs agree through \(E_9\). The normalized actual tableau
with the causal pure update already made has \(D_1=D_2=0\),
\(A e_s=0\), and \(A m=0\) for the **physical** \(m=e_o+e_p\in E_7\).
We denote this updated matrix by \(A\) throughout. It has
exact order fourteen and precisely the original ranks, clocks,
weights, and grade-three profile
\(g=Ac^{\odot2}-c^{\odot3}/3\). The two ordinary pools satisfy
\(b_o+b_p\ne0\), \(b_r+b_s=0\); the common cubic is \(g_B=0\)
and \(g_T\ne0\); \(b_s\ne0\). Write
\(U=U_0\oplus U_\sigma\), where \(Y=I-C\) has one proper
line \(U_\sigma\), of label \(\sigma\ne0\).
The true line \(K\cap U_0=\mathbb Rq\) has nonzero
components on both physical pairs.

The actual \(b\odot g\in K\) by the grade-\((3+10)\)
pairing, and its terminal entry \(b_s g_T\) is nonzero.
It vanishes on \(B\). Since a nonzero multiple of \(q\)
cannot vanish on \(B\), this vector has nonzero proper
\(U_\sigma\) component. In particular \(g\) is nonzero
at both forward clocks \(1\) and \(1-\sigma\). We will
show these exhaust the actual cubic support.

## 2. The logical sink yields the actual local cubic profiles in \(F_6\)

Use the [logical-sink cubic proof, §§1–3](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-pair-logical-sink-cubic-locality/README.md)
only through its localization statement, not its fifth-three
rank conclusion or tilted-line chronology. We spell out the
dimension-two interface. Reverse indices, with \(N\) the reversed
transpose of \(A\), \(v\) the reversed \(b\), and \(Y\) the
reflected clock. The same \(m\) has \(Ym=0\), \(m^{\mathsf T}N=0\),
and \(v^{\mathsf T}m\ne0\). Thus it is a logical sink mark,
not a terminal axis. It is not in \(E_6\): a putative scalar
model \(P\) there would have \(P(0)=0\) at the true first
forward row. Pair against the six vectors
\(b\odot(1-c)\odot c^j\), \(0\le j\le5\).
The pure contributions vanish by grades and the actual \(m\)
contributes zero. The positive \(x(1-x)\) Gram applied to
\(P(x)/x\) gives \(P=0\), contradicting \(b^{\mathsf T}m\ne0\).

Consequently \(W=M_7\cap m^\perp\) has dimension seven.
The original bands \(M_{4+j}=U+\xi\mathcal P_j(Y)\),
\(0\le j\le2\), have at least four effective head labels
and all of \(M_6+YM_6\) kills \(m\). Thus
\[
                         W=U+\xi\mathcal P_3(Y).
\]
Also \(NM_6\subset W\) by the literal \(m^{\mathsf T}N=0\).
The genuine primitive residuals through input degree six
and commutator residuals through input degree five
lie in \(W\), not just \(M_7\): the mark kills the
advance by \(m^{\mathsf T}N=0\), its diagonal moments by
\(Ym=0,\,JP(0)=0\), and the commutator
\(YN-NY-N^2\) by the two sink identities.
If \(W\) were clock invariant, quotient by its earliest
local pivots and use the anchored three-proper-witness test
\(x(x-a)(x-b)(x-t)\mathcal P_2\) through degree six.
The single linear cut that its omitted input belongs
to \(M_6\subset W\) pays the omitted advance in \(W\).
All three primitive readings would then be zero;
the primitive has four distinct double roots in degree
at most seven. This is the same signed scalar contradiction
as in the logical-sink proof. Therefore \(W\) is
noninvariant and the effective head has at least five
distinct labels.

The true product \(g\odot M_4\) belongs to \(W\):
pairing with \(E_6\) costs grade nine, and \(g\) vanishes
on both physical members of \(B\). Hence \(g\) preserves
\(U\) by multiplication: a product with a clock-local
\(U\) direction is still local, so its degree-three
head coefficient must vanish on at least four other
effective head labels. Choose \(\xi\) orthogonal to
\(U\) node by node. Symmetry then gives
\(\xi\odot g=\xi H(Y)\), \(\deg H\le3\).
Project causally on joint clock/cubic blocks of \(U\).
For the retained contrast
\(\theta'=\pi[v\odot(H(Y)-g)]\), its support is at
head-zero rows, its true moments give
\(\int_0^1 H P\) through degree ten, and its primitive
discrepancies through input multiplier degree three
and commutators through degree two lie in the
projected cubic head band. These are exactly the
identities of the logical-sink proof, §2: \(vH\) uses
degrees six and five, respectively; \(v\odot g\in M_3\)
uses the same final \(W\), and omitted \(U\)-advances
stay within the paid \(M_5,M_6\). No dimension-one
assumption on the zero block enters any of these
operations. The signed two-departure \(3+2\) primitive
test there now gives \(H=0\). In particular
\(\xi\odot g=0\); this does not assert \(g=0\).

For each actual forward clock \(\lambda\), the
physical localization \(g_\lambda\) of \(g\) belongs
to \(E_7\): it kills each \(U\) component by true
clock locality and \(g\in E_9\), and kills the
\(\xi\mathcal P_2\) band by \(\xi\odot g=0\).
All its ordinary scalar moments vanish since
\(b\odot g\in U\) and each localized \(U\) component
kills the unit. At the first literal forward zero
row it has value zero, since \(g\) does there.
The anchored grade-seven scalar Gram makes it pure
\(F_7\): its scalar model is \(xR\), and the degree-six
moment for \(R\) gives \(\int_0^1 xR^2=0\).
Being supported at one clock, it belongs to the
true clock-exit kernel \(F_6\) in \(F_7\).
Thus each \(g_\lambda\) is in the actual maximal
forward invariant \(Z\subset F_6\).

## 3. The actual first two forward clock debuts contradict

At \(f_4=2,f_5=4\), the
[forward core cap](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-line-fifth-four-complete/README.md#1-the-true-fifth-trace-and-its-maximal-forward-core)
gives \(\dim Z\le2\), using forward grades and the
outgoing primitive test of the pinned forward result.
It does not require terminal \(F_6\) to vanish at the
original \(s\) or require a line \(U_0\). Since the
nonzero local \(g_\lambda\) at distinct numerical
clocks are independent, the cubic is supported at
exactly \(1\) and \(1-\sigma\). In particular \(g,Cg\)
are independent in \(F_4\). The true \(f_4=2\) gives
\(Ag\in F_4=\operatorname{span}(g,Cg)\), so \(Ag\)
vanishes at each stage where \(g\) vanishes.

Let \(\lambda\) be the first actual nonzero *forward*
clock, with no weight requirement. Its earlier raw
input clocks are all zero. The original \(C(2)\)
identity \(Ac=c^{\odot2}/2\) gives diagonal
\(\lambda/2\), hence \(g=\lambda^3/6\ne0\) there.
It is not clock one, whose first physical row is
\(o\) and \(g_o=0\). Thus \(\lambda=1-\sigma\ne0\).

Let \(\mu\) be the next **distinct** nonzero forward
clock, which exists since clock one is present.
Every strictly earlier raw clock is either \(0\) or
\(\lambda\). At any of those earlier \(\lambda\) rows,
\(c_j^2=\lambda c_j\) for every accessible input,
including its own diagonal and every interposed
zero, so \(C(2)\) gives \(g=\lambda^3/6\) at each.
At every earlier clock-zero row the same identity
on its entire input prefix gives \(A c^{\odot2}=
\lambda A c=0\), so \(g=0\) there even if that row
has nonzero taps or weight. At the \(\mu\) witness,
\(g=0\): if \(\mu=1\) it is the actual row \(o\);
otherwise \(\mu\) is not a supported cubic clock.
The true \(Ag=0\) there therefore forces the sum
of all its earlier \(\lambda\)-taps to be zero,
since they carry the same nonzero cubic and all
zero-clock taps carry zero cubic. The own \(C(2)\)
read now gives diagonal \(\mu/2\); its \(Ac^2\)
read then yields \(g=\mu^3/6\ne0\), a contradiction.
This uses physical rows, not their projected
weight chronology, and no interval or sign premise
on nonzero numerical clocks.

Source-only proof. There is no unrestricted width-twenty
conclusion or new numerical run.
