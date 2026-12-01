# Two literal raw entrances in the remaining three-label ERK12 lower chart

**Result.** At strict real width nineteen and ordinary rooted order
twelve, assume \(f_5=5,f_6=6\), nonalignment with exactly three
first-residual clocks, \(r=2\), nonzero retained living head,
and \(f_3=2,\ f_4=4\). The invariant core \(U\) is supported on
the literal physical stages \(\{2,3,g\}\) with **\(g=4\) or \(5\)**.
The true grade-three pure plane is a graph over actual stages 2 and 3.
Its advance gives a two-port bank, with nonconstant affine second
multiplier, at every retained noncore row. If \(g=5\), actual stage 4
has nonzero clock \(s\), and the second multiplier vanishes at \(s\)
but not identically. This is a necessary original-tableau reduction,
not a chart closure or an improvement over real **19–21**.
It requires neither stationarity nor distinct numerical clocks.

We use true grade equal to rooted size minus one and the
[three-label chronology](../erk12-nineteen-minimal-sixth-three-label-chronology/README.md).
The earlier representatives retained by \(\pi\), with copy map \(S\),
include every literal physical index through 15; the other three
representatives' omitted peers lie after that. The earlier
[escaping-quartic core lemma](../erk12-nineteen-minimal-sixth-three-label-r2-one-port/README.md#1-the-actual-raw-core-consists-of-three-coordinate-axes)
is used **only** for its first section, which does not require \(F_3=U\).
Thus \(U\) has three actual retained coordinate axes,
\(F_4=U+\mathbb Rw,\ F_5=U+wP_1(C),\ F_6=U+wP_2(C)\),
\(v\pi U=0\) for \(v=bS\), and \(A_*=\pi AS\) is strict in original
chronology. The exact comparison is \(E_6=S\ker(zP_2)\), with no
nonzero localized row in \(zP_2\). In particular, two distinct retained
sites at the same clock cannot have identical \(E_6\) reads.
A noncore site means any retained site outside the three \(U\) axes,
including the physical origin and any extra internal raw peer.

## 1. The actual grade-three graph

Two true clock marks give \(F_3\subset U\): if a grade-three pure
had nonzero affine head in \(F_5\), its second mark could not still
have degree at most one on at least four effective head labels.
Use the true \(d=Ac-c^2/2\in F_2\). Strictness gives \(d_2=-c_2^2/2\);
\(c_2=0\) would make literal stage 2 an origin copy, ruled out by
the exact earlier distinction. Thus 2 is a \(U\) axis.
If literal stage 3 were not a \(U\) axis, then \(d_3=(Ad)_3=0\).
Consequently \(A_{32}d_2=0\), \(c_3=0\), and \(A_{31}=0\).
This also gives a literal origin copy and is impossible.

Actual \(F_3\) reads have rank two on rows 2 and 3. If
\(A_{32}\ne0\), use \(d,Ad\), since \((Ad)_2=0\) and
\((Ad)_3=A_{32}d_2\ne0\). If \(A_{32}=0\), the absence of literal
copies of 1 and 2 gives \(c_3\ne0,c_2\). Then \(d_3=-c_3^2/2\ne0\)
and \(d,Cd\) have independent reads at 2 and 3. Write \(g\) for the
remaining \(U\) axis. It is a literal index between 4 and 13:
the last three retained positions 14, 15, and 16 or 17 are
individually scored by \(v\), and all earlier indices are retained.
Writing \(\eta_j=S e_j\), we therefore have the actual grade-three
basis
\[
          \eta_2+\mu\eta_g,\quad \eta_3+\nu\eta_g .
\]
The \(\eta_g\) direction itself is only used at grade four.

## 2. Two strictly causal raw ports and the real first-fresh test

Set \(\omega_i=(\pi w)_i\). Advance the two true grade-three graph
vectors into \(F_4=U+\mathbb Rw\), and advance \(\eta_g\in F_4\)
into \(F_5=U+wP_1(C)\). At **every** retained noncore row \(i\),
regardless of its individual score or \(z\) read, this gives
\[
\begin{split}
 (A_*)_{i,2}+\mu(A_*)_{i,g}&=a_2\omega_i,\\
 (A_*)_{i,3}+\nu(A_*)_{i,g}&=a_3\omega_i,\\
 (A_*)_{i,g}&=\omega_i L(c_i),\qquad L\in P_1 .
\end{split}
\tag{1}
\]
Genuine quadratic and cubic errors \(Ac-c^2/2,\ Ac^2-c^3/3\) are
in \(U\); the genuine quartic error \(Ac^3-c^4/4\) has a constant
\(w\) coefficient \(\beta\). Thus for \(k=1,2,3\) the actual
noncore rows obey
\[
 \sum_{\substack{d<i\\d\notin\{2,3,g\}}}(A_*)_{i,d}c_d^k
       +\omega_i[M_k+L(c_i)Q_k]=\frac{c_i^{k+1}}{k+1},
 \quad
 \begin{cases}
 M_k=a_2c_2^k+a_3c_3^k-\beta\,1_{\{k=3\}},\\
 Q_k=c_g^k-\mu c_2^k-\nu c_3^k .
 \end{cases}
\tag{2}
\]
Every polynomial input here copies under \(S\), and its numerical
advance is the literal retained read of the original advance.
In (1), a physical column that has not yet appeared contributes zero,
including a column with a copied but later original peer.
There is no ordinary rooted-order assumption for \(A_*,v\).

There are at least two distinct nonzero numerical noncore clocks:
\(v\bar c=1/2\) supplies one, and if the only such clock were \(s\),
the original moment for \(X(X-s)^2\) would have zero numerical
value and strictly positive integral on \([0,1]\). These are original
scalar moments, since \(p(c)=S p(\bar c)\) for every polynomial
and \(bS=v\). In particular both raw and individually scored noncore
sites may occur in the chronological scan. If every three-component
port term in (2) were on one fixed line, the first nonzero noncore
clock \(s\) calibrates this line to the vector
\((s^2/2,s^3/3,s^4/4)\). At the first different nonzero clock \(x\),
all prior noncore donors are at \(0,s\). The linear combination
specified by
\[
          H_s(X)=(X^2(X-s)^2)'=4X^3-6sX^2+2s^2X
\]
kills those donors and the calibrated line; its right side is
\(x^2(x-s)^2\ne0\). Thus \(L\) is nonconstant and \(M,Q\) are
linearly independent. Real integration was used to find two
nonzero clocks, not for any sign of a stage's output weight.

In particular one can extend (2) to \(k=4\) without promoting a
grade. The genuine \(Ac^4-c^5/5\in F_5\) head multiplier is affine;
since \(L\) is nonconstant, denote it by \(B_0+B_1L\).
Add
\[
 M_4=a_2c_2^4+a_3c_3^4-B_0,\qquad
 Q_4=c_g^4-\mu c_2^4-\nu c_3^4-B_1 .
\tag{3}
\]
Formula (2) for \(k=4\) follows by the actual grade-five advance.
No quadratic multiplier of \(w\) is used at grade five.

## 3. The entire pre-\(g\) scan, including zero and repeated clocks

Strictness in (1) gives \(\omega_i L(c_i)=0\) for \(i<g\);
equation (2) there has only the \(M\) port. If the first nonzero
noncore clock \(s\) appears before \(g\), its earlier noncore
monomial donors are zero, so
\[
             \omega_s M_k=s^{k+1}/(k+1)\quad(1\le k\le4).
\tag{4}
\]
In particular \(\omega_s\ne0\) and \(M_1\ne0\).
The \(H_s\) test then rules out a second distinct nonzero noncore
clock before \(g\). For an arbitrary earlier or later site before
\(g\) with clock 0 or \(s\), let \(B\) be the sum of its strictly
earlier noncore taps at clock \(s\). The first two equations
are a system in \(B,\omega_i\) with determinant
\[
               s M_2-s^2M_1=-M_1s^2/3\ne0 .
\]
At clock zero its unique solution is \((0,0)\).
At clock \(s\) its unique solution is \((0,\omega_s)\).
These conclusions apply if no such taps are available, and to a
possibly unscored noncore row. Same-clock noncore phases are
completely determined by \(\omega_i\), because their \(U\) reads
are zero and \(E_6=P_6(c)+U+wP_2(C)\). Thus any second zero-clock
noncore stage differs from neither the true origin nor any of
its scalar or pure \(E_6\) reads; any second \(s\)-stage differs
from neither the calibrated row nor its \(E_6\) reads. Both would
create a prohibited localized row, so before \(g\) there is at
most one nonorigin noncore stage.

If there is no nonzero noncore clock before \(g\), every noncore
read there is on the same zero clock and \(E_6\) restricts to the
span of the constant and \(\omega\). Full local rank of the
retained representatives implies there are at most two, including
the genuine origin. This also allows at most one nonorigin
noncore stage, without assuming that the possible zero-clock
phase is a duplicate. Since every physical position from 4 to
\(g-1\) is noncore and retained, we get \(g=4\) or \(5\).

If \(g=5\) and \(c_4=0\), its \(\omega_4\) must differ from the
origin's zero pure read, by full local rank. Then strictness and
the no-positive-donor bank at 4 give \(M_k=0\), \(k=1,2,3\),
contradicting the two-port necessity above. Hence \(s=c_4\ne0\);
by (4) and strictness we get \(L(s)=0\), so
\(L(X)=\lambda(X-s)\) with \(\lambda\ne0\).
At the first fresh nonzero noncore clock \(x\ne s\) after \(g\)
the true \(H_s\) test also gives
\[
      \omega_x L(x)\bigl[H_s(c_g)-\mu H_s(c_2)-\nu H_s(c_3)\bigr]
                     =x^2(x-s)^2\ne0 .
\]
There is no assumption that the first fresh receiver
itself has a nonzero output weight.

The \(g=4\) case has no pre-\(g\) nonzero noncore calibration,
so it does not inherit (4) with any prescribed second
multiplier root. Both genuine two-port cases are left open.

[Replay](check_two_port_chronology.py) checks the symbolic clock and
port identities, including the determinant after calibration.
[Stock helper](TwoPortChronology.lean) checks the reduced physical
chronology and the exact rooted-grade arithmetic. The written proof is
not an end-to-end native Lean theorem.
