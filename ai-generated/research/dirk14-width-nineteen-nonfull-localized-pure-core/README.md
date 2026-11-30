# Real DIRK14 width nineteen: a clock-local pure cannot evade the early invariant core

**Result.** In the original real non-full \(E_{11}\) order-14
width-19 ordinary DIRK staircase, every actual clock-local
pure of grade at most eleven is in the maximal clock-invariant
subspace \(U\subset F_6\). In particular a genuine \(U\subset F_5\)
is a coordinatewise algebra, and each of its local members
multiplies true \(F_5\) into \(U\). The rank-three \(U\) branch
is impossible, irrespective of the number or pooled masses of
quadratic-adjoint labels. This is a non-full staircase result,
not a global width-19 exclusion.

Use the
[nonterminal hidden-cubic ingress](../dirk14-width-nineteen-nonfull-hidden-cubic/README.md)
and
[non-full terminal-one exclusion](../dirk14-width-nineteen-nonfull-terminal-one-exclusion/README.md)
with the established original \(C(2)\) theorem. Thus the
actual first row is zero, \(E_{12}\) is full, the ordinary
ranks \(e_7,\ldots,e_{12}\) are \(14,15,16,17,18,19\), and
\(F_6,F_7\) have ranks 5,6 with \(F_7=F_6+CF_6\); neither
pure space is invariant. The true \(\operatorname{Ann}E_j\)
is \(dP_{11-j}(c)\) for \(7\le j\le11\), on at least six
actual \(d\)-labels. In particular none of those \(E_j\) is
invariant: at each degree the leading head power is
independent of all earlier powers by the distinct labels.
Each single ordinary extension is therefore exactly
\(E_{j+1}=E_j+C E_j\). The scalar/pure sum in \(E_7\) is
direct by the anchored \(P_6\) Gram (if \(H\in P_7\) is
a pure profile, then \(H(0)=0,\int H P_6=0\), so \(H=0\)).

Let \(r=5-\dim U\). The genuine real single-exit cyclic
compression for the symmetric clock (as in the
[terminal-one proof](../dirk14-width-nineteen-nonfull-terminal-one-exclusion/README.md))
gives
\[
 F_6=U\oplus wP_{r-1}(c),\quad F_7=U\oplus wP_r(c),\quad
 Z_8:=F_7+CF_7=U\oplus wP_{r+1}(c).
\]
The added direction in \(Z_8\) follows from noninvariance
of \(F_7\): \(CF_6\subset F_7\) makes the exit rank at
most one. The genuine earliest-row anchor applies also
to \(Z_8\subset F_8\). The invariant space \(U\) splits
over numerical clock blocks by finite spectral projection.

## 1. Two exhaustive and exact \(E_8\) charts

**Head exit.** If \(CF_7\not\subset E_7\), then
\(E_8=P_7(c)\oplus Z_8\): the 7-dimensional \(Z_8\)
has just one step outside \(F_7\), which is outside
\(E_7=P_7(c)\oplus F_7\), so the sum has all 15 ranks.
Since \(c^8\in E_8\), there is a monic scalar polynomial
\(S\) of degree eight with \(S(c)\in Z_8\) (subtract the
unique degree-at-most-seven scalar part of \(c^8\)).
It has \(S(0)=0\) and \(\int_0^1 S(x)Q(x)\,dx=0\)
for all \(Q\in P_5\): use the actual pure grade eight
and the \(8+5=13\) scalar tests. At each subsequent
ordinary unit extension, \(CP_7(c)\subset E_8\) and
\(CU\subset U\), so only the next head power can enter.
Thus
\[
 E_j=P_7(c)\oplus U\oplus wP_{r+j-7}(c)\quad(8\le j\le12).
\]
All head/core terms in this decomposition are in the
actual \(F_j\): start with \(Z_8\subset F_8\), and
multiply by the true clock at each new gain.
There are at least \(r+6\) effective head clocks
(clocks where \(w\) is nonzero modulo the local \(U\))
from the independent \(r+6\) head powers at \(E_{12}\).

**Scalar exit.** If \(CF_7\subset E_7\), its scalar
projection is a nonzero line. It is nonzero because
\(F_7\) is not invariant; it has rank one because
\(CF_6\subset F_7\). Its generator \(H_*\in P_7\)
has \(H_*(0)=0\) and \(\int H_*P_5=0\) by the same true
grade-eight pairing on \(CF_7\) and its difference from
\(F_7\). This is the fixed degree-seven line \(xR_6(x)\)
for the weight \(x\,dx\); only its degree and stated
orthogonality are needed. The only new direction of
\(E_8=E_7+C E_7\) is now \(C P_7(c)\). All subsequent
unit gains follow the scalar powers since \(CF_7
\subset E_7\) remains true. Hence
\[
                         E_j=P_j(c)\oplus F_7
                              \quad(8\le j\le12).
\]
In both charts the directness at higher grades is part
of the rank equality, not a Gram of unearned degree.

## 2. The local scalar leakage vanishes in either chart

Take \(f\in F_{11}\) supported on one numerical clock
\(a\), i.e. \(Cf=af\) literally. In the head-exit chart,
write \(f=H(c)+u+wQ(c)\) with \(\deg H\le7\),
\(\deg Q\le r+4\). The head/core part is true \(F_{11}\);
therefore \(H(0)=0\) and \(\int H=0\). Compare \(Cf=af\)
in the **direct \(E_{12}\)** chart. Multiplication of the
scalar \(H\) by \(x\) reduces modulo the monic \(S\),
since \(S(c)\) is a genuine head/core vector in \(E_8\).
Multiplication of the old head/core by \(C\) stays in
the true \(E_{12}\) head/core. Thus
\[
                              (x-a)H=\kappa S
\]
as a scalar polynomial identity. Multiply this identity
by \(x^k\), \(0\le k\le5\), integrate, and use the
already-paid orthogonality of \(S\). From \(\int H=0\)
we obtain \(\int x^j H=0\) successively for \(j\le6\).
These are algebraic consequences of the fixed
orthogonality, not new rooted pairings. Since \(H(0)=0\),
pair against \(H/x\in P_6\) to obtain
\(\int x(H/x)^2=0\) and \(H=0\).
Now local support means \(Q\) vanishes at every
effective head clock off \(a\), at least \(r+5\)
distinct zeros against \(\deg Q\le r+4\).
Hence \(Q=0\) and \(f\in U\).

In the scalar-exit chart write \(f=H(c)+f_7\) with
\(\deg H\le11,\ f_7\in F_7\); again \(H(0)=0,\int H=0\).
Compare \(Cf=af\) in direct \(P_{12}(c)\oplus F_7\);
the scalar profile of \(Cf_7\) lies in \(\mathbb R H_*\).
Thus \((x-a)H=\kappa H_*\). This bounds any nonzero
\(H\) by degree six (no division by \(x-a\) in the
tableau). The same algebraic moment recursion gives
\(\int H P_6=0\), so \(H=0\).
Then the local \(f\in F_7\) is in \(F_6\): the kernel of
\(C:F_7\to E_8/F_7\) is exactly \(F_6\) by its
codimension one and the actual exit. Its invariant
line is therefore in \(U\). This proves the whole
local-pure statement, without assuming an endpoint
mark or vanishing \(d\)-pools.

If \(U\subset F_5\), a clock-local \(u\in U\) and
any \(v\in F_5\) have \(u\odot v\in F_{10}\), localized
at the same clock. Hence \(u\odot v\in U\). It follows
each local \(U_a\) is an actual coordinatewise algebra.
On its physical support partition rows by their
identical coordinate functionals on \(U_a\).
A generic real member separates the finitely many
distinct nonzero functionals and is nonzero on each
(the excluded sets are proper linear subspaces).
Interpolation with constant term zero on that
member gives the actual indicators of all the
disjoint nonzero classes in \(U_a\). These indicators
span it. Moreover, if \(w\in F_5\),
\(1_B\odot w\in U_a\) for each such class \(B\).
Thus \(w\) is constant on \(B\) and its whole mask
value can be subtracted in true grade five.

## 3. No rank-three invariant core remains

If \(\dim U=3\), the bands are \(F_6=U+wP_1\),
\(F_7=U+wP_2\), and the next \(C^2w\) is already
independent of \(F_6\). From \(CF_4,C^2F_4\subset F_6\)
we get \(F_4\subset U\), and \(CF_5\subset F_6\) gives
\(F_5\subset U+w\). If \(f_4=3\), \(F_4=U\) is invariant
and outgoing Hermite demands at least two new
directions to \(F_5\), against the strict gain to
\(f_6=5\). Thus \(f_4=2\). If \(f_5=3\), \(F_4\)
must be noninvariant by the same bound, so
\(F_5=F_4+CF_4=U\).
If \(f_5=4\), \(F_5=U+w\).
In either case \(U\subset F_5\), so §2 gives actual
disjoint single-clock grade-five indicators.

When \(F_5=U\), choose the first two distinct nonzero
outside-mask clocks \(a,t\) in actual forward order
(the scalar quadrature remains after removing the
zero-pooled masks). For each \(T\in P_1\), set
\(p=x(x-a)(x-t)T\) and take the actual \(U\) vector
equal to \(p(c)\) on the mask union, zero outside.
It agrees with \(p(c)\) through the second debut
on the entire original prefix, including all repeats.
The grade-five true \(A p-Jp\) discrepancy is in \(F_5\)
and zero at the two debuts. Thus the actual two-tap
map on \(U\) reaches \((Jp(a),Jp(t))\) for all \(T\).
These have rank two by the double-root argument:
a joint zero gives degree at most five with double
roots at \(0,a,t\). But the map kills \(F_4\) since
\(AF_4\subset F_5=U\). Rank at most one, impossible.

When \(F_5=U+w\), use §2 to remove all true mask values
from \(w\). The
[refunded fifth-debut theorem](../../lower-bounds/proof-dependencies/dirk_grade_five_single_head_refunded_fifth_debut_through_seven_20261123.md)
now reads the actual bands with grade-five head and
class indicators, and allows at most four distinct
nonzero outside-mask clocks. Every mask has zero
pooled weight because its indicator is pure and
supported on a single clock. Exact degree-thirteen
quadrature requires at least seven remaining nonzero
weighted labels (test \(x\) times a putative six-site
hull square). Contradiction.

Therefore \(1\le\dim U\le2\) for the original non-full
staircase. No analogous statement for full \(E_{11}\)
is used or claimed.

## Checks

~~~sh
python3 -B verify_inputs.py --repo /path/to/RKResearch
python3 -B replay.py
lean -j1 LocalizedPure.lean
sha256sum -c SHA256SUMS
~~~

The exact replays check the rank/degree windows and the
integral-moment recurrence algebra on explicit polynomials.
The stock module checks these arithmetic leaves and the
general recurrence identity. The genuine tableau flag,
ordinary scalar pairing and causal mask theorem are
mathematical, not a whole-tableau native proof.
