# Three or more silent weights in the distinct five-evaluation F11 attachment

Use any of the four exact real dense-six F11 heads and any
nonzero real dilation in the
[five-evaluation physical attachment](../erk12-f11-five-eval-distinct-live-order12-veto).
The eight raw clocks are pairwise distinct and disjoint from the
five old evaluation sites \(0,a,b,x,y\); now **at least three**
raw ordinary weights are zero. The raw block is otherwise
arbitrary strict, and both old-primitive actuator columns
and the old output weights are arbitrary.

**No tableau in this chart has ordinary order twelve.**
The proof has different branches for three, four, and at
least five raw ordinary-dead weights. It uses no sign restriction
on the nonzero ordinary weights and no interior restriction
on any clock. Zero ordinary weights do not by themselves make a
stage a non-donor. Combined with the zero-, one-, and two-dead
results, this finishes the exact distinct, off-evaluation
F11 attachment model. It is not a result about all real
nineteen-stage tableaux.

## 1. The original tests with at most five live raw rows

If the physical terminal raw row is dead, its weight is zero
and its column is unread by every earlier row. Strictly
truncating it preserves all elementary weights, contradicting the
[real eighteen-stage exclusion](../erk12-eighteen-real-coverage-join/PROOF.md).
For the rest of the proof the terminal is live.

The actual old ranks, decoder and pure primitive reads from the
prerequisite remain valid with arbitrary raw ordinary weights:
the old output is supported on just the five literal sites,
the scalar rule integrates through degree eleven, and for
each of the two bad old sites \(s=a,b\) the true actuator moments are
\[
                     \lambda C^mU_s=b_s s^m,\qquad 0\le m\le5.
\]
Here \(\lambda\) is the raw ordinary weight covector and
\(C\) multiplies by the primal raw clock. The two actual
rooted deviations used below are
\[
\begin{split}
 \delta_j&=\lambda T^jB-\lambda T^{j+1}/(j+1),\quad T=1-X,\\
 \delta_jE(K_5P_{5-j})&=0,\qquad
 \delta_j(s^m E\ell_s+C^mU_s)=0
                      \quad(0\le m\le4-j),\qquad j=0,1.
\end{split}
\]
These statements are derived from genuine rooted inputs
of total size at most twelve, without division by a raw ordinary
weight; no full-order quadrature beyond degree eleven is used.

Let \(m_L\le5\) be the number of live raw rows and \(N_L\)
the monic polynomial of their distinct clocks. Test the pure
moment equation with \(N_L\), of degree at most five.
The left side is zero, and \(N_L(s)\ne0\), so \(b_a=b_b=0\).
The same moment equations, now homogeneous, use an invertible
\(m_L\)-site Vandermonde submatrix and give \(U_{i,s}=0\)
on every live raw row separately (using its nonzero weight).
They give no restriction yet on \(U_{z,s}\) for a dead row.

Subtract \(s\) times each preceding true paired equation.
The live terms just shown to vanish leave
\[
   \sum_{z\ {\rm dead}} z^k (z-s)\delta_{j,z}U_{z,s}=0,
                         \qquad 0\le k\le3-j.
\]
If the number of dead rows is at most \(4-j\), the Vandermonde
condition over their distinct literal clocks kills each product,
so \(\delta_jU_s=0\). For any nonzero \(\delta_j\) the scalar
part of its test gives a nonzero \(p\in P_{1+j}\) with
\[
       \delta_{j,i}=\frac{p(c_i)}{K_5(c_i)N_8'(c_i)} ,
\]
where \(N_8\) is the polynomial of **all** raw clocks.
The zero-mark paired test now gives
\[
       0=\delta_jE\ell_s
              =-\frac{p(s)}{K_5'(s)N_8(s)},
\]
so \(p(a)=p(b)=0\). In this inference no transported product
or dead weight is divided.

## 2. Exactly three dead rows

Both levels \(j=0,1\) satisfy the preceding Vandermonde
bound. At \(j=0\), a nonzero affine \(p\) cannot have the
two distinct roots \(a,b\). Thus \(\delta_0=0\).
Its equation on the live physical terminal, whose strict outgoing
column is zero, forces that terminal's actual clock to be \(1\).

At \(j=1\), take the latest other live raw donor; it exists
since five raw weights are live. All later receivers either
have zero weight or are at the terminal clock \(1\), so the
actual \(\lambda T B\) on this donor is zero. Its nominal
\(\lambda T^2/2\) is nonzero, by distinctness and liveness.
Hence \(p\) at \(j=1\) is nonzero and \(p(1)=0\) by the
actual marked deviation at the terminal. Its two additional
roots \(a,b\) differ from 1 and each other. A nonzero
quadratic cannot have these three roots.

## 3. Exactly four dead rows

The Vandermonde bound still holds at \(j=0\); it again forces
\(\delta_0=0\), and the **live** physical terminal has
actual clock \(1\). No \(j=1\) Vandermonde assertion is made.
We know \(b_a=b_b=0\), so at most four live raw sites and
three old sites \(0,x,y\) can have a nonzero mass.
There are at most seven distinct sites with nonzero mass.
Here the live raw count and actual distinct support are not
counts of positive weights.

If the actual support has at most five sites, its squared
nodal polynomial has degree at most ten, zero rule value
and strictly positive integral on \([0,1]\).
If there are exactly six sites, one of them is the live
raw \(1\); testing \(1-X\) times the product of the other
five squared nodal factors gives the same contradiction
at degree eleven. This positivity only concerns the test
polynomial, independent of the signs or positions of any
mass. Thus the actual support is exactly seven sites, and
**all** old \(0,x,y\) are live. In particular both endpoints
\(0,1\) have genuine nonzero masses.

Let \(P\) be the monic degree-five polynomial of the other
five actual sites. The original scalar rule annihilates
\(X(1-X)Pq\) for every \(q\in P_4\), by degree eleven.
Thus \(P\) is the monic shifted Lobatto polynomial: its
difference with the monic \(G/132\) below has degree at
most four, and testing that difference in the two equations
gives zero for its integral square weighted by \(X(1-X)\).
That form is strictly positive on nonzero polynomials.
The resulting polynomial is
\[
          G(X)=132X^5-330X^4+300X^3-120X^2+20X-1 .
\]
Its five roots are distinct and interior. They are the
actual nonendpoint scalar sites, so the old contact ratio
\(x/y\) must be one of the twenty ordered distinct interior
root ratios. The [independent exact F11 contact-ratio replay](../erk12-f11-dense-six-tight-suffix-cap/lobatto.py)
excludes every ratio on all four head branches, at any
nonzero real common dilation. The replay covers
opposite-sign contacts separately; it is being reused
only for these actual contacts and the exact scalar rule.

## 4. At least five dead rows

There are at most three live raw sites. Again \(b_a=b_b=0\)
by the pure moment argument, irrespective of how many actuation
products are dead. The possible support has size at most
six. If its size is at most five, the squared nodal
test of degree at most ten applies. If it is six, all
three \(0,x,y\) must carry nonzero ordinary mass and in
particular \(0\) is live. Test \(X\) times the product of
the other five squared nodal factors; its integral is
strictly positive and its quadrature value zero at degree
eleven. This last case needs no canonical marked deviation.

## Replay and relation to the other distinct cases

The standalone audit checks the small Vandermonde and degree
dispatch, exact unit-interval polynomial moments, an
independent polynomial construction of the Lobatto rule, and
cold-replays all four pinned contact-ratio comparisons. It
requires Python 3, SymPy and python-flint. For out-of-tree
replay set RK_RESEARCH_DIR to the research directory:

    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log

This is a written scoped proof. The
[all-live](../erk12-f11-five-eval-distinct-live-order12-veto),
[one-dead](../erk12-f11-five-eval-one-dead-order12-veto), and
[two-dead](../erk12-f11-five-eval-two-dead-order12-veto) cases
use separate proofs. None covers retained raw contact clocks,
raw repeats, or a general real stage-count improvement.
