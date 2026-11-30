# A real width-nineteen ERK12 six-pure chart cannot have an invariant nonaligned second adjoint room

**Result.** No ordinary rooted order-twelve strict real nineteen-stage
tableau with \(f_5=6,f_6=7\), nonzero first adjoint discrepancy
\(\ell=bA-b(I-C)\), and clock-invariant \(L_2\) exists. The proof
allows arbitrary repeated numerical clock peers and arbitrary raw
placement; local physical rows need not duplicate literal
Butcher profiles. Combined with the [unit](../erk12-nineteen-six-pure-unit-marker/README.md),
[cyclic](../erk12-nineteen-six-pure-cyclic-tail/README.md), and
[eigenline](../erk12-nineteen-six-pure-eigen-tail/README.md)
packets this excludes **all nonaligned** \((f_5,f_6)=(6,7)\)
tableaux. The only remaining \((6,7)\) case is aligned
minimum backward rank with the one localized living unit
core from the [aligned raw-core proof](../erk12-nineteen-six-pure-aligned-raw/README.md).
No change to the unrestricted real **19–21** interval is claimed.

Use actual rooted grades, spaces \(F_j,E_j,L_j\),
\(Y=I-C\), and \(P_j\) for polynomials through degree \(j\).
Put \(W=\operatorname{Ann}(E_6)\). The full nonaligned
backward ranks \(1,\ldots,5\) and actual \(E_6\) rank fourteen
give \(L_5=W\). As in the
[preceding nonaligned ingress](../erk12-nineteen-six-pure-eigen-tail/README.md#1-the-first-eigenline-is-a-literal-duplicate-contrast),
\(L_3,L_4,L_5\) are noninvariant by actual Hermite gains.
Consequently \(E_7,E_8,E_9\) are the successive true
clock-generated spaces of ranks \(15,16,17\). The genuine
one-escape flag is
\[
 F_5=U+wP_{r-1},\quad F_6=U+wP_r,\quad
 2\le r\le6,\quad \dim U=6-r ,
\]
and the local \(E_6,E_9\) read is identical at each clock:
\(\operatorname{span}(1,w)+U_x\). The actual \(F_6\) is
noninvariant by the
[invariant-intermediate debit](../erk12-nineteen-six-pure-aligned-raw/README.md),
so every single-clock grade-six pure is already in \(U\).
No claim that the local read is a coordinate subalgebra
or that the individual axes within a fibre are available
is used here.

## 1. Earliest physical representatives of an arbitrary local subspace

Let \(K=L_2=\operatorname{Ann}(E_9)\), assumed invariant.
Thus \(E_9\) is the direct sum of its actual single-clock
read spaces. Choose real \(\rho\in L_3\setminus K\).
Invariance of \(K\), noninvariance of \(L_3,L_4\), and their
exact dimensions give
\[
                     W=K+\rho P_2(Y).
\]
On each clock choose the earliest independent physical
row functionals of the local \(E_9\) space in physical
order: retain a coordinate if and only if its row
functional is independent of previous retained reads at
that clock. Each discarded row is a linear combination
of earlier retained same-clock reads. Let \(\pi\) keep
the seventeen retained coordinates, and \(S\) be the
exact local reconstruction. Then \(\pi S=I\),
\(S\pi=I\) on \(E_9\), and \(S\) maps the reduced
coordinate space onto the original actual \(E_9\).
In particular it commutes with the numerical clocks
and copies the constant correctly. The matrix
\(A_*=\pi A S\) is strict: each inserted read at a
physical predecessor uses only retained representatives
no later than itself. This is not a claim of full
ordinary or weighted reverse order.

Write \(N_*\) for the transpose of \(A_*\) in reversed
representative order, and \(v=bS,\ z=\rho S\) as its
coefficient columns. The transported exact scalar
moments are unchanged. For \(j=0,1,2\), inserting the
aggregate of the genuine input \(bY^j\) at the retained
representatives changes that original row by an
element of \(K\), since it annihilates the entire
original \(E_9\). The change in its actual \(A\)-advance
is therefore an element of \(L_3\); here \(KA\subset L_3\)
uses the true grade. The original scalar primitive
residual is also in \(L_{j+1}\subset L_3\). Aggregating
kills \(K\), so the exact reduced equations are
\[
              N_*(v y^j)=v\,y^{j+1}/(j+1)+a_j z,
                           \qquad 0\le j\le2.                 \tag{1}
\]
They hold even at sites with \(v_i=0\).
The exact compressed grade-six annihilator is \(zP_2\):
a column lifts by \(S\) into \(E_9\), kills \(K\), and
is in \(E_6\) precisely when it kills \(\rho P_2\).
Thus every use of \(E_6\) below is a statement about a
genuine original vector after reconstruction, not a
model assertion for a shortened ordinary tableau.

## 2. A unit marker with a paid late pure rank reimbursement

Let \(t\) be the reflected clock at the first
nonzero \(v\) in reverse chronology. A second
distinct scored clock exists by the true moments
of \(1,y,y^2\) (one label would force \(t=1/2\)
and \(t^2=1/3\)). Consider first \(t=0\).
If this first scored row had \(z\ne0\), strictness
in (1) would give all \(a_j=0\); the first scored
nonzero \(y\) would then fail the \(j=1\) equation,
whose input \(vy\) is zero on all strict predecessors.
Thus it is a unit marker with \(v\ne0,z=0\).
Since the \(a_j\) cannot all be zero, every earlier
reverse raw row is \(z\)-silent by (1).

If \(t\ne0\), the first reverse scored row has
nonzero ratio \(D_*=z_i/v_i\); otherwise its \(j=0\)
equation fails. Strictness calibrates
\[
                 a_j=-t^{j+1}/((j+1)D_*).
\]
At any later scored receiver up to and including the
first different scored clock \(x\), only the clock
\(t\) contributes in the inputs \(v y^j\).
Writing \(q=(N_*v)_i/v_i\) and \(D_i=z_i/v_i\),
the three equations read
\[
                t^j q=x^{j+1}/(j+1)+a_j D_i .
\]
The first two give \(D_i/D_* = x(2t-x)/t^2\); the
third reduces after clearing to \(x(x-t)^2=0\).
Repetition \(x=t\) is allowed, with \(D_i=D_*\);
the first different clock is necessarily \(x=0\)
and has \(z_i=0\). This is the sought unit marker.
At every earlier reverse raw row, both adjacent
weighted inputs on predecessors still obey
\(vy=t v\). Thus \((a_1-t a_0)z_i=0\) by (1),
and \(a_1-t a_0=t^2/(2D_*)\ne0\). Every earlier
reverse raw row is \(z\)-silent. This includes
raw rows before the first score.

Let \(m\) be the number of representatives strictly
before this marker in **reverse**, i.e. later than
it in original primal chronology. On those \(m\)
coordinates there is an actual subspace of \(U\)
of dimension at least \(m-1\):
* Each raw silent axis lifts to a single-clock
  \(E_6\) vector, with zero ordinary moments and
  origin read. Its original scalar model is zero,
  so that lift belongs to \(F_6\) and hence to \(U\).
* If the \(t\ne0\) block has \(k\) nonzero scored
  representatives, they all have the same reflected
  clock \(t\) and same \(z/v=D_*\). Their entire
  \(k-1\) dimensional \(v\)-balanced column kernel
  is therefore also \(z\)-balanced, and lifts to
  genuine single-clock \(E_6\). Its ordinary read
  and all its moments vanish at that clock by the
  balance. It is anchored and thus genuine \(F_6\),
  hence belongs to \(U\). In the \(t=0\) branch
  there are no scored rows before the marker.

These are independent directions since \(S\) is
injective and their representative supports are
disjoint. The marker's physical clock is one,
so the marker is not the physical origin.
The reconstruction never places the basis read of a
representative into a physically earlier coordinate.
Thus the displayed late pure directions are all
zero on the actual original prefix strictly before
the marker, and are indeed anchored when tested
for grade-six separation. The marker lift
\(T=S e_i\) itself is supported solely at unit,
lies in original \(E_6\) because \(z_i=0\), and
has \(bT=v_i\ne0\). It too vanishes on that prefix.

## 3. Return to the actual original reveal count

There are \(16-m\) retained independent reads in
the original prefix strictly before the marker.
At each clock they are independent on the local
\(E_6\) room, since this room equals the local
\(E_9\) room. The unretained early rows are
linear combinations of earlier same-clock reads,
so do not create unbooked constraints. Since at
least \(m-1\) independent \(U\) directions are
wholly late, the rank of the early restriction of
\(U\) is at most \(6-r-(m-1)\). If \(m=0\), use
the stronger direct rank bound \(6-r\).
The literal origin contributes its single
now-anchored scalar condition (its constant
read is nonzero but all true pure reads are
zero). Hence at least
\[
                (16-m) - (6-r-(m-1)) - 1=8+r
\]
actual effective nonorigin reveals are observed
inside the prefix. This is a count of the local
true constraints, not an assumption that the
polynomial global rank equals their sum. The
[delayed true unit-marker comparison](../erk12-nineteen-six-pure-unit-marker/README.md)
needs only \(6+r\) of these. It excludes the
entire invariant \(L_2\) case.

[InvariantAdjointBudget.lean](InvariantAdjointBudget.lean)
checks the cleared scalar factor and the
reimbursed stage count in stock Lean. The proof
of the physical and graded ingress is written.
