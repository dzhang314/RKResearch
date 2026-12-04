# Forward head exclusions for the actual *late* fifth-adjoint surplus

**Theorem.** Let a strict real nineteen-stage tableau have ordinary
order twelve, \(bA=b(I-C)\), \((f_5,f_6)=(5,7)\) and
\(F_6=F_5+CF_5\). In the actual single-escape case
\(\dim(W+WC)=6,\ W=L_5=\operatorname{Ann}E_6\), write
\(U,K\) for the maximal clock-invariant parts of \(F_6,W\),
\(r=\dim(F_6/U),\ q=\dim(W/K)\). Then:

* \(r=3\) is impossible at every \(q\).
* \(r=6,7\) are impossible at \(q=3,4\).
* At \(r=5,q=3\), the original quadratic pure column
  \(d=Ac-c^2/2\) must belong to \(U\).

The actual \(\dim L_4\) here is three. **Neither** \(\dim F_7=9\)
**nor** \(\dim E_7=15\) is assumed: these exclusions hold even with an
additional independent seventh pure and sixteen-dimensional \(E_7\).
No claim is made for the two-escape branch or for all nineteen-stage
tableaux. The table does not exclude the remaining solitary
\(r=5,q=3\) case.

## 1. The actual spaces needed for the transfer

Use [the late-surplus ledger](../erk12-nineteen-aligned-five-seven-full-spread-late-surplus/README.md):
\(\dim (F_6+CF_6)=8,\ W=L_5,\ (\dim L_2,\dim L_3,\dim L_4)=(1,2,3)\);
the original protected penultimate and terminal, \(e_{19}\in E_6\)
and \(b_{19}=1/42\), and the fixed marker \(F(c)-e_{19}\in F_6\)
for \(F=XD,\ D=132X^5-330X^4+300X^3-120X^2+20X-1\) all hold.
The elementary one-escape decompositions are
\[
         F_6=U+w\mathcal P_{r-1}(C),\qquad
         W=K+s\mathcal P_{q-1}(C).
\]
There are at least \(r+1\) effective primal labels for \(w\) modulo
\(U\): otherwise \(F_6\) would be invariant by interpolation. We
do **not** automatically assume \(r+2\), since when \(f_7=10\)
the next primal spread might be invariant. Comparing the first
overflow from \(CF_5\subset F_6\) on those \(r+1\) labels gives
\(F_5\subset U+w\mathcal P_{r-2}\). In particular \(r\ge2\);
at \(r=1\) the entire true \(F_5+CF_5\) would be in \(U\).
The actual \(f_4=3,\ f_3=2\): equality at two consecutive low
grades would give an \(A,C\)-invariant pure room containing the
nonzero quadratic defect, impossible by the strict original
invariant-defect argument. Nonzero \(c_2\) is forced since otherwise
row 2 is a removable origin copy. From \(CF_4\subset F_5\), rank
four or more at \(F_4\) would permit the single marking of the
rank-five \(F_5\) to add at most one, not two. These give the
stated low ranks. All genuine sixth pures are zero at the terminal.

For \(r=3\) these are all the inputs of the [forward
three-head proof](../erk12-nineteen-protected-three-head-complete/README.md).
For precision, where its opening uses at least five effective primal
labels, four suffice: a first overflowing cubic cannot agree with a
quadratic on four effective sites; a nonzero quadratic supported on
a single site cannot vanish at three other effective labels.
Thus \(F_3\subset U,\ F_4\subset U,\ F_4=F_3+CF_3,\ F_5\cap U=F_4\)
and \(F_4\) is invariant exactly as there. The rest of that proof is
entirely on true forward grades through six: the quadratic and its
true square distinguish the raw blocks; the genuine three/four
primitive and a squared primitive exclude their first outside
clock. The algebra case uses the same nonzero terminal with zero
quartic read. No fourth backward rank or seventh pure formula
enters any of these steps.

For \(r\ge q+2\), the [neutral census, §§1--2](../erk12-nineteen-full-spread-neutral-head-census/README.md)
applies to the displayed *spaces*, not via its old fourth-rank
hypothesis. Indeed \(BF_5\subset W,\ B=\operatorname{diag}(b)\),
hence \(BF_6\subset W+WC=K+s\mathcal P_q\). This latter spread
is noninvariant and has at least \(q+2\) effective labels by the
late-surplus ledger. An advancing nonzero head multiplier for \(Bw\)
would overflow within \(r-1\) true marks; \(BU\) is invariant.
Thus \(BF_6\subset K\). The neutral census then gives precisely
\(r+q\) effective primal labels and, at every such \(a\),
\[
                              s\,w^a\ne0 .                         \tag{1}
\]
Here \(w^a\) is the actual clock localization. To recall the reason
for nonzero: \(s w^a=0\) would make \(w^a\in W^\perp=E_6\);
neutrality kills its ordinary mass; the genuine origin anchor and
its six zero scalar moment reads make it a genuine grade-six pure
by the positive \(X\,dX\) Gram. Localization would then put it in
\(U^a\), contrary to effectiveness. No positivity of the individual
stage weights was inferred.

At \(q=3\), one-clock \(h\) is forced, and its genuine third row
\(g=hA\), up to constant scale and reversal, lies outside \(K\):
otherwise \(L_3=\langle h,g\rangle=K\) would be invariant. Its
two marks lie in \(W\), so \(W_2/K\) is a line and \(g\) itself
may serve as \(s\). At \(q=4\) one-clock \(h\) has been excluded;
the many-clock alternative gives \(W=K+h\mathcal P_3\), so choose
\(s=h\). In both cases \(s,sC\in L_4\) are **genuine** and kill
all \(E_7\). We have not used \(K\subset L_4\), which is generally
false in this chart.

## 2. Two-clock separation without a seventh-grade dimension cap

At \(r=6\) the invariant forward core is supported on one clock
\(\lambda\); at \(r=7\) it is zero. In both cases \(q=3,4\)
gives neutrality above. If \(r=6\) and \(d\in U\), the literal
[first-five proof](../erk12-nineteen-aligned-five-seven-six-head-solitary-first-five/README.md)
applies directly: its inputs are the one-dimensional localized core,
\(f_4=3\), no removable duplicate, full spread, and at least seven
distinct off-core active head labels. At least \(r+q-1\ge8\)
are supplied by the neutral census. That proof ends at a true
grade-five repeated-clock read; no seventh-grade room or fourth
adjoint rank is used.

Otherwise put \(d=u+wR(c)\) with \(u\in U,\ R\ne0\).
The four true extra marks of \(d\) give \(\deg R\le1\) at
\(r=6\) and \(\deg R\le2\) at \(r=7\), by first overflow at
the effective sites. There are at least three distinct nonzero
\(d\)-labels off the core after omitting the possible roots of \(R\);
indeed there are at least \(r+q-1-1\) at six and \(r+q-2\)
at seven. Thus \(F_4=d\mathcal P_2\), and the actual square gives
\(d^2=dP(c)\) for a nonzero \(P\in\mathcal P_2\).

For **each** genuine \(u_*\in F_5\), the actual product
\[
                       k=u_*\odot(P(c)-d)\in F_7
\]
is supported on at most **two numerical clock labels**:
the single core label and at most one root of \(R\) at six,
or at most two roots of \(R\) at seven. Indeed away from the
core \(u_*\) vanishes where \(w=0\); at any nonzero \(w_i\)
with \(R(c_i)\ne0\), the actual square says \(d_i=P(c_i)\).
On these at most two labels \(s k=s Ck=0\), so the individual
paired reads \(s k^a\) all vanish by a two-point Vandermonde
(or directly if there is only one).
If an off-core head-active root \(a\) of \(R\) had \(P(a)\ne0\),
choose a true \(u_*\in F_5\) with \(u_*^a\ne0\): full spread
\(F_6=F_5+CF_5\) forbids a new local read from a scalar mark.
Off the core, \(u_*^a\) is a nonzero constant times \(w^a\);
\(d^a=0\), and (1) makes \(s k^a\ne0\), a contradiction.
Therefore **every** off-core active head root of \(R\) has \(P=0\).
In particular there is no missing off-core scalar-fit root, whether
the seventh pure has one additional independent direction or not.

Write the true marker \(F(c)=e_{19}+u_0+wQ(c)\), \(\deg Q\le r-1\).
Then \(FR-PQ\) vanishes at every off-core effective head label:
use \(d=P\) at a nonzero dirty read and the just-proved conclusion
at clean head roots. At \(r=6\) this polynomial has degree at most
seven and at least \(r+q-1\ge8\) roots; at \(r=7\) it has degree
at most eight and at least \(r+q\ge10\) roots. The exact fit
\(FR=PQ\) follows. The [six-head exact-fit
exit](../erk12-nineteen-aligned-five-seven-six-head-smaller-adjoint-quadratic/README.md#2-exact-scalar-fit-and-the-two-missed-chart-transfer)
and [seven-head exact-fit exit](../erk12-nineteen-aligned-five-seven-maximal-primal-many-heads/README.md#3-true-first-and-second-receiver-uses-of-the-scalar-gates)
now apply: they use only the fixed marker, the quadratic square,
true honest receiver(s) and through-six primitives at these receivers.
The neutral pools are fixed; at most \(5-q\le2\) distinct labels
carry a local nonzero \(K\)-row, so there are at least three proper
interior labels with a living honest row by \(BF_6\subset K\).
There is no unearned timing or eighth-rank assumption in this use.

## 3. Neutral three-adjoint localized descent and the five-head noncore exit

A stronger reusable consequence holds at **any neutral \(q=3\)**,
without fixing \(r\). Every genuine grade-seven pure supported on at
most two distinct numerical labels has **each** localization in \(U\).
The same holds at grade eight for support on one label.

To see this, use the [actual invariant
identification](../erk12-nineteen-aligned-resonant-adjoint-support/README.md#what-occupies-the-second-invariant-direction-at-neutral-q3)
\(K=\langle h,\ B'^\xi-\eta e_{\rm orig}\rangle\), where
\(B'=b+2d_{\rm back}\) in normalized reversed coordinates and
\(d_{\rm back}\) is the localized second adjoint (a nonzero scalar
multiple of \(h\)). This \(B'\) is an ordinary **row** correction,
not the diagonal \(B=\operatorname{diag}(b)\) used above.
For such a supported pure \(k\), the genuine ordinary moments
\(bk=bCk=0\) separate its ordinary local pairings (only \(bk\)
is needed for singleton support). The actual localized \(h\) kills
\(k\) by its second grade. And all \(k\)'s and all their localizations
are zero at the physical origin, so the possible endpoint correction
does not contribute. Thus every localization \(k^a\) annihilates
\(K\). For grade seven, \(g k=g Ck=0\) by genuine third and fourth
grades, so \(g k^a=0\) separately. For grade eight on one clock only
the genuine \(g k=0\) is needed. Hence \(k^a\) annihilates
\(W=K+g\mathcal P_2\) and lies in \(E_6\). Its ordinary local
mass was zero, so all its scalar moments vanish; as its origin is
zero the same anchored positive Gram gives \(k^a\in F_6\).
A single-clock vector in \(F_6\) belongs to the maximal invariant
\(U\), proving the descent.

Finally take \(r=5,q=3,\ d\notin U\). Neutrality is automatic.
The same four-mark overflow shows \(d\) has constant nonzero head
coefficient, so use \(w=d\). The genuine low flags in [the five/three
noncore proof](../erk12-nineteen-aligned-five-seven-five-head-three-adjoint-noncore/README.md)
give \(F_5=d\mathcal P_3+\mathbb R u_*\) and
\(U=\langle u_*,Cu_*\rangle\) with nonzero components at exactly
two different numerical clocks. Specifically the four \(d\)-marks
already lie in \(F_5\subset U+d\mathcal P_3\), so the only further
dimension is a literal \(u_*\in U\); full spread spans both
dimensions of \(U\) from it. The true grade-seven pure \(d\odot u_*\)
is then supported on these two labels. The preceding descent gives
\(d\odot u_*\in U\), replacing **the only use** there of the old
exact \(F_7=U+d\mathcal P_5+\mathbb R(JF)(c)\).
Now its two core components are each eigenvectors of multiplication
by \(d\). The cited proof recovers \(F=PQ\) via the nonzero local
head pairings (there are eight by (1)) and then uses only genuine
through-six first-receiver equations and its four exact scalar gates
to exclude this case. No such inference has been made here for
solitary \(d\in U\).

The checker runs all five pinned original arithmetic replays used
above, byte-compares their outputs, and checks the new scalar
rank/count budgets. These are written proofs with exact checks,
not a new unrestricted stage bound or a new end-to-end native Lean
theorem.

    sha256sum -c JOIN_INPUTS.sha256
    sha256sum -c SHA256SUMS
    set -o pipefail
    python -B check.py | diff -u check.expected.txt -
