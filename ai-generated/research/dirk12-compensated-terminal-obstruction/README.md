# The compensated-terminal obstruction on the internal-13 seed

This excludes specified continuations of a fixed weighted, two-copy
order-twelve splice. It does not prove an unrestricted DIRK12 lower
bound or rule out a different seed with unit terminal weight. Let
\(S=\mathbb Z[1/12!]\) and fix the seven proper remainder sites
\[
 C'=\{1/9,1/6,1/4,1/2,2/3,5/6,3/2\}.
\]
There are twelve scalar nodes: the anchored base
\(Z=\{0,1\}\cup C'\) and the three early physical reverse heads
\(a,b,c\) in that order. The score at the actual terminal \(1\) is
\(\theta\); 0 is unscored in the suffix. All scalar degree-eleven
moments are exact. The pointwise low reverse assumptions are
\(K\mathbf W_0=\mathbf W_1\) and
\(K\mathbf W_1=\mathbf W_2/2\), where \(\mathit K\) is literally
lower triangular in the reverse order,
\(y=1-x\), and \(\mathbf W_j=\mathbf w\odot\mathbf y^j\).

## Paid first row and whole ideals

For \(P=\prod_{z\in Z}(X-z)\) the three exact integrals are
\[
 \int P(X)X^j\,dX=\frac{132,133,134}{10264320}
 \quad(0\le j\le2),
\]
where every integral below is on \([0,1]\). Their Hankel
determinant \(m_1^2-m_0m_2=1/10264320^2\) is a unit of \(S\).
Therefore over **every unpaid prime**, after aggregating any
colliding scalar labels, at least two distinct nonzero
contributing labels must lie outside \(Z\bmod p\).
One such weighted label would make all three \(m_j\) a single
geometric progression, while the base vanishes under \(P\).
This deduction is independent of signs and of which pair of
physical heads collides.

The exact first causal tap is \(K_{a,1}=w_a(1-a)/(2\theta)\).
If \(p\mid\theta\) in \(S\) and that tap is paid, head \(a\)
contributes no nonzero label outside the base. Both \(b,c\)
must consequently have nonzero scores at distinct residues outside
the base. At the actual row \(b\), the two low equations would
force its diagonal to be both \(y_b\) and \(y_b/2\) if
\(w_a=0\bmod p\), since the earlier \(\theta\) score is zero
there. Thus \(w_a\) is a \(p\)-unit, \(a\equiv1\bmod p\),
and the first paid tap implies \(v_p(1-a)\ge v_p(\theta)\).
The second row also has the forced nonzero read
\(K_{b,a}w_a=w_b y_b/2\bmod p\).
In particular every nonunit terminal prime must actually be
compensated by the first physical reflected gap:
\(\theta\mid(1-a)\) in \(S\). Two literal trapezoids are
impossible at a nonunit terminal.

For fixed later heads \(b,c\), put
\(F=\prod_{z\in Z\setminus\{1\}}(X-z)(X-b)(X-c)\),
where the last two factors occur once, and define \(U=\int XF\),
\(V=\int F\), \(E=U-V\), \(D=F(1)\). The terminal pencil and
first scalar score are exactly
\[
 \theta=\frac{U-aV}{D(1-a)},\quad
 L=V-D\theta,\quad a=1+\frac E L,\quad
 w_a=\frac{L}{F(a)}.
\]
Consequently \(F(a)\mid L\mid E\) and
\(\theta F(a)\mid E\) for a paid scalar and first tap, without
any assumption on the unused gap primes. Here
\(E=[134-133(b+c)+132bc]/10264320\).
In reflected reciprocals \(A=1/(1-a),B=1/(1-b),C=1/(1-c)\),
the fixed rational identity is
\[
 554400\,\theta=28831-7(AB+AC+BC+132(A+B+C)).
\]
For unit \(B,C\), the unpaid budget for the first weight
comes from \(B+C+132\). These sharpen the directed terminal
construction before any nonlinear fitting.

## Nonunit terminal is impossible in the tied grade-four family

Keep the tied low actions
\[
 K\mathbf W_2=\mathbf W_3/3+\mathbf G,\qquad
 K\mathbf W_3=\mathbf W_4/4+(3/2)\mathbf y\odot\mathbf G,\qquad
 K\boldsymbol\Delta=\mathbf y\odot\boldsymbol\Delta/4,\qquad
 \boldsymbol\Delta=\mathbf G-\mathbf W_3/6 .
\]
First \(\Delta_a=0\) by the actual first row. If
\(\Delta_b=0\), the two next power reads force \(K_{b,a}=0\)
over \(\mathbb Q\), so that row is itself a literal trapezoid.
Otherwise \(K_{b,b}=y_b/4\) and
\(K_{b,a}w_a y_a=w_b y_b^2/4\). Substituting into the cubic
and quartic reads gives \((y_b-y_a)(y_b-2y_a)=0\). The heads
are distinct, so \(y_b=2y_a\), which is impossible at a
compensated prime since \(y_a=0\bmod p\) and \(y_b\ne0\bmod p\).
Thus \(\theta\) must be a unit throughout the tied family,
even when the second row is not initially assumed to be a
trapezoid.

## A larger low-profile obstruction for the compensated branch

Release the tied equations. Require only that the actual
\(\mathbf G=K\mathbf W_2-\mathbf W_3/3\) annihilates
\(x^1,\ldots,x^8\), and each of
\(\mathbf J=K\mathbf W_3-\mathbf W_4/4\) and
\(\mathbf H=K\mathbf G\) annihilates
\(x^1,\ldots,x^7\). In particular no prescribed multiple of
\(\mathbf y\odot\mathbf G\), sixth-order top flag, or old
forward bank is used.

At a compensated prime \(p\), the terminal has zero score and
the first physical head has \(a=1\) on reduction, with nonzero
score. Both rows have \(G,J,H=0\) by triangularity. Drop the
dead terminal input in these reads. If the nine following
proper labels are distinct nonzero residues, their cubic is
the constant cofactor profile, while both actual quartic
profiles are affine multiples of it. This follows directly
from the power-annihilation Vandermonde: on nine proper labels,
\(1/[x\prod_{t\ne x}(x-t)]\) times degree-zero or degree-one
numerators accounts for the full respective nullities.
At \(b\) the first two causal power equations fix the row and
its nonzero cubic scale. At \(c\) the next three moments fix
the row, hence the two affine profiles. For the first
following remainder row \(d\), the four powers and cubic
require an actual \(5\times4\) coefficient system on inputs
\(1,b,c,d\). Its \(5\times5\) augmented determinant gives
the exact chronology debit, including when \(w_d=0\).

Over \(\mathbb F_{17}\), the base alone plus any one other
label cannot pay the scalar degree. Its only possible unordered
pairs of outside labels are \(\{4,6\}\) and \(\{8,16\}\), from
the eleven-site nodal moment. The replay constructs the unique
actual aggregate weights for these supports and computes all
28 augmented determinants (two orders, two pairs, seven
possible \(d\)). All are nonzero, including both zero-weight
remainder slots of the second pair. Hence no compensation at
17 admits even these released paid low flags, regardless of
the rational locations yielding the residues.

For the five literal unordered later-head pairs
\[
 \{-1/3,-1/2\},\quad\{-1/3,1/3\},\quad\{7/18,-1/2\},\quad
 \{7/18,1/3\},\quad\{-1/2,1/3\},
\]
the unpaid parts of their respective \(E\)'s are the single
primes \(1601,179,277,991,23\). Thus each has only its listed
possible nonunit terminal prime. The same exact replay rules
out both orders and all seven following rows for every listed
pair (70 further nonzero determinants). This is an infinite
terminal-parameter exclusion for those five fixed pairs in
the released family, not a census of all rational later-head
pairs.

The debit has a prime-power form as well. For each \(p^e\)
dividing \(\theta\), all equations can be reduced modulo
\(p^e\), with \(a\equiv1\bmod p^e\). If the nine proper
labels are distinct modulo \(p\), the same Vandermonde and
causality elimination uses only \(p\)-units, so the corresponding
augmented determinant numerator must vanish modulo \(p^e\).
This pays the entire local ideal rather than treating a simple
residue hit as enough.

## Exact finite height check, including unit terminal

Separate from the preceding unbounded compensated results,
the directed arithmetic sieve exhausts all reduced head
numerators and denominators bounded by 100,000, with no
cutoff on the real interval. Characteristic 13 first fixes
the three head labels to \(\{4,6,9\}\). Every individual
product of unpaid gaps to \(Z\), and the incident unpaid
head-to-head gaps, must divide the corresponding \(E\).
The six gap budgets (three to \(Z\), three among heads)
are pairwise coprime: any two distinct collision events at an
unpaid prime would leave fewer than two distinct outside
labels. At 13 the three heads do not collide with the base
or with each other. The integral formula for \(E\) bounds its
entire unpaid numerator by \(532H^2\) at height \(H\), then
the three complete coupled divisibility tests determine the
finite candidate list before exact quadrature reconstruction.

There are exactly three paid scalar triples in that height
range: the two earlier lifts, and \((-1/2,1/3,3/4)\), whose
terminal score is \(17299/415800\). The last pays an additional
simple collision \(3/4-1/9=23/36\) in its scalar weights.
Every one of the three possible first taps is unpaid in
each triple. This finite statement does **not** settle higher
unit-terminal heights.

The standalone scripts replay the exact arithmetic. Core Lean
checks the characteristic-17 support possibilities and all 28
determinants on the four listed compilers. The analytic transfer,
other primes, and bounded height calculation are separate
mathematical and exact-arithmetic proofs.
