# A shared-source rank gain at grades six and seven

For a lower triangular Runge–Kutta tableau, the linear word conditions
alone force one of the two pure ranks at grades six and seven to grow by
at least two. This applies in both the forward and the reflected
direction. In particular it is a cumulative result, not a theorem that
the seventh step must always be double. The coefficient domain can be
any nonzero commutative unital ring: the proof computes ranks only
after reduction to a maximal residue field in which the required
factorial is nonzero. The algebra is written, not end-to-end Lean.

The [bare matrix counterexample](DIRK14-PRIMITIVE-CORE.md#why-simply-dropping-the-last-shifted-advance-is-insufficient)
explains why using only the two advance relations through grade seven
cannot work. Here the additional input is that the two residuals come
from the same chronological interpolation at low input grades.

## The shared source supplied by the true filtration

Use the [word filtration and reflected pairing](DIRK-LINEAR-WORD-BOUND.md#pairing-the-two-filtrations).
Write \(T,Z,g\) for either triangular primitive, diagonal clock and
constant model column, reversing the physical order on the reflected
side. Let \(F_j\) be that side's actual zero-model space at grade \(j\)
and assume \(p\ge12\). The earlier unit gains will be used only in
the paid midpoint range in the final count. Suppose \(\dim F_6-\dim F_5=1\) and
\(\dim F_7-\dim F_6\le1\).

Adjoin the isolated virtual origin of the
[chronological rank step](DIRK-LINEAR-WORD-BOUND.md#one-rank-step-with-no-physical-endpoint-assumption)
and put \(H(P)=(P(0),P(Z)g)\), \(U=0\oplus F_6\), \(V=0\oplus F_7\).
The operators on the extended space have a zero first row and column.
Normalize by subtracting the unique \(U\)-interpolant on its earliest
independent physical rows and restrict to the other rows. Write
\(\pi\) for the resulting projection and \(S\) for the zero-pivot
section. With \(p_k=\pi H(X^k)\), write \(B=\pi TS\), \(X=\pi ZS\)
(the matrix \(X\) is the retained diagonal clock). The advances are
\[
 Xp_k-p_{k+1}\in\mathbb F u,\qquad
 Bp_k-\frac{p_{k+1}}{k+1}\in\mathbb F u\qquad (0\le k\le6),
\]
where \(\mathbb F u=\pi V\). The clock error is minus the projection
of \(Z\) applied to the \(U\)-interpolant. For \(k\le5\) the primitive
error is minus the projection of \(T\) applied to that same interpolant:
its other, genuine primitive defect is already in \(U\).
Both maps on \(U\) vanish modulo \(U\) on \(0\oplus F_5\).
Thus if the clock map is zero every clock recurrence is exact;
otherwise there is one scalar \(\mu\) with
\[
 Bp_k-\frac{p_{k+1}}{k+1}
       =\mu(Xp_k-p_{k+1})\qquad (0\le k\le5).
\]

Discard the isolated origin, which all anchored columns read as zero.
The physical columns \(p_1,\ldots,p_6\) are independent: an anchored
combination projecting to zero is in \(U\). Pair its model in
\(X P_5\) against opposite clock powers through five, at grade
\(6+5\le p-1\), using the nonsingular shifted Cauchy matrix. Retain
their earliest six independent evaluation rows, reconstructing any
skipped input rows from earlier retained ones. This makes the six
inputs a basis, keeps \(X\) diagonal and \(B\) lower triangular, and
preserves all six paid advances and the proportionality. The relation
\(p_1\equiv Xv\pmod{\mathbb F u}\), coming from the constant's clock
advance, survives by literal row restriction alone; no interpolation
of the constant or of output \(p_7\) is needed.

A row killing both \(X\) and \(u\) kills \(p_1\) and then every input,
so it vanishes. Consequently the zero clock has multiplicity at most
one. At a nonzero clock a row supported there and killing \(u,p_1\)
kills every input, so its multiplicity is at most two. The first
component of \(u\) is nonzero: otherwise the exact first-row advances
give \(r_{k+1}=x_1r_k=(k+1)B_{11}r_k\). Spanning forces \(r_1\ne0\),
and the constant's clock relation forces \(x_1\ne0\); two advance
indices then conflict.

If the clock map is zero (including when \(\pi V=0\)),
\(p_k=X^{k-1}p_1\) and \(p_1=Xv\), so all six clocks are distinct and
nonzero. Scale rows by their nonzero \(p_1\) entries. On the first two
rows the triangular primitive kills the inputs represented by
\(H_2(T)=(T-x_1)(T-x_2)\) and \(T H_2(T)\), since both vanish
on the first two clocks. The vectors of primitives
\(J[T H_2]\), \(J[T^2H_2]\) at these two clocks, divided in each
row by its clock, must lie on the same line. At \(x_1=1,x_2=r\)
their determinant before row division is, up to sign,
\(r^3(r-1)^3/120\), impossible. Below the clock map is nonzero.

## The six-row obstruction with a common source

Put \(D=B-\mu X\), \(a_n=1/n-\mu\). Then
\[
 Dp_k=a_{k+1}p_{k+1}\quad(1\le k\le5),\qquad
 Dp_k\equiv a_{k+1}Xp_k\pmod{\mathbb F u}\quad(1\le k\le6).
\tag{1}
\]
All changes of coordinates below are lower triangular, so they keep
the leading-row structure. Although \(X\) need not remain diagonal,
it is diagonalizable, as are its invariant subquotients. Its
eigenvalue multiplicities and the joint-left-kernel statement persist.

### An unbroken chain

First suppose \(a_2,\ldots,a_6\ne0\). If \(D_{11}=0\),
then \(p_2,\ldots,p_6\) vanish on the first row, and (1) is
exact for \(k=2,\ldots,5\) there and hence globally. This gives
\(Xp_k=p_{k+1}\) at those inputs. In diagonal clock coordinates
\(p_3,p_4\), positive powers of \(X\) on \(p_2\), have the same
first nonzero row at a nonzero clock. Their exact \(D\)-advances
give different required diagonal values at that row, impossible.

Otherwise scale \(D,B,X\) by \(D_{11}^{-1}\) and \(p_k\) by
\(D_{11}^{-(k-1)}\). Then \(D_{11}=1\), and \(p_1\) is cyclic.
Use the causal basis \(\prod_{a<j}(D-D_{aa}I)p_1\): each vector
starts at row \(j\), by cyclicity on the first \(j\) rows. It
makes \(D\) lower bidiagonal with unit subdiagonal and \(p_1=e_1\).
Normalize \(u_1=1\).

Here is the leading computation, also used on restarted chains.
Write \(n_s\) for the first denominator index (\(2\) here),
\(R_i(n)=(D^{n-n_s}e_1)_i\), \(x_i=X_{ii}\), and
\(y_i=X_{i1}-x_1u_i\). Removing the first-row value of the residual
from (1) gives
\[
 (1-\mu n)\left(y_i+\sum_{2\le j<i}X_{ij}R_j(n)+x_iR_i(n)\right)
       +n u_i=nR_i(n+1).
\tag{2}
\]
This relation does not require interpolating an unearned output.

At row two put \(a=D_{22}\). For \(a\ne1\), \(R_2=(a^{n-n_s}-1)/(a-1)\).
If \(a\ne0,1\), moving the polynomial terms in (2) leaves
\((x_2-(\mu x_2+a)n)a^{n-n_s}\) equal to an affine polynomial.
Two finite differences on four consecutive indices force both
coefficients of the exponential's affine multiplier to be zero:
the difference operator on the multiplier is triangular with
nonzero diagonal \(a-1\). This contradicts \(a\ne0\).
For \(a=0\), \(R_2=1\) away from its initial zero. Substitute
the affine identity from later indices at \(n_s\) and compare the
true initial equation; this gives \(x_2=0\), \(y_2=0\), \(u_2=1\).
The difference of row two and row one would kill \(X,u\).
Thus \(a=1\), \(R_2=n-n_s\), and coefficient comparison gives
\(x_2=-1/\mu\), \(y_2=n_s x_2\), \(u_2=1-n_s-x_2\).

At row three put \(a=D_{33}\). If \(a\ne1\),
\(R_3=[a^{n-n_s}-1-(a-1)(n-n_s)]/(a-1)^2\).
If \(a\ne0,1\), three differences on five samples eliminate the
quadratic remainder and again force a vanishing affine multiplier,
impossible. For \(a=0\), use \(R_3=n-n_s-1\) after its initial
zero. Comparing with the initial equation forces \(x_3=0\);
the remaining terms give \(X_{32}=x_2\), \(y_3=y_2\) and
\(u_3=u_2-1\). The row \((1,-1,1)\) would kill \(X,u\).
Thus \(a=1\), \(R_3=\binom{n-n_s}{2}\), and leading coefficients
give \(x_3=x_2\). Semisimplicity across this adjacent pair
forces \(X_{32}=0\). The next coefficient then gives \(x_2=2\)
and \(\mu=-1/2\). This computation uses at most five paid
nonresonant samples; if \(\mu=1/7\) the first five already
give a contradiction without the last equation.

At \(n_s=2,\mu=-1/2\), the six row-four equations have consistency
determinant \(-c^2(c-1)^2/630\), where \(c=D_{44}\), as checked in
the [exact scalar replay](dirk-grade-seven-shared-source.py).
If \(c=1\), \(R_4=\binom{n-2}{3}\); its leading coefficient
forces a third clock equal to 2. If \(c=0\), the first five coefficient rows have determinant
\(1/70\), so those equations give
\[
 u_{1:4}=(1,-3,6,10),\qquad
 X_{1:4,1:4}=\begin{pmatrix}
 x_1&0&0&0\\4-3x_1&2&0&0\\-6+6x_1&0&2&0\\
 -10+10x_1&-2&2&0
 \end{pmatrix}.
\]
The row \((-1,1,-1,1)\) kills \(X,u\), impossible.

### A broken chain

Suppose \(\mu=1/(m+1)\), \(1\le m\le5\).
The first chain \(p_1,\ldots,p_m\) ends in \(Dp_m=0\), and
the restart is \(p_{m+1}\).

If \(D_{11}=0\), the only possible first reads are those of \(p_1\)
and the restart. Thus clock advances are exact for
\(k=2,\ldots,m-1\) and \(k=m+2,\ldots,5\). When \(m\le4\)
the last congruence \(Dp_6\equiv a_7Xp_6\) is likewise exact
by its first read. For \(m\ge4\), \(p_{m-1},p_m\) are positive
\(X\)-powers of \(p_2\) with identical leading support at a
nonzero clock; \(D\) advances the former and kills the latter.
For \(m\le2\), \(p_{m+3},p_{m+4}\) are positive \(X\)-powers
of \(p_{m+2}\), and their exact \(D\) actions give differing
ratios at the common first nonzero clock. Both are impossible.
For \(m=3\), \(Xp_2=p_3,\ Xp_5=p_6\) and
\(Dp_2=a_3p_3,\ Dp_3=0,\ Dp_5=a_6p_6,\ Dp_6=a_7Xp_6\).
Each of \(p_2,p_5\) must start at the unique zero clock, else
its own two \(D\) comparisons conflict. Choose \(\kappa\) so
\(v=p_5-\kappa p_2\) vanishes there. At the first later nonzero
entry of either column the clock is nonzero. If both columns
read nonzero, \(Dp_3=0\) and \(Dp_6=a_7Xp_6\) conflict on that
diagonal. If only one reads nonzero, \(Dv=a_6p_6-\kappa a_3p_3\)
gives the conflicting ratio \(a_6\) instead of \(a_7\) or
\(a_3\) instead of zero.

If \(D_{11}\ne0\), normalize it to 1. The first row kills the
early chain by recursion from \(Dp_m=0\), and reads the restart.
The clock advances before the break are exact. For \(m\ge3\)
the same leading-support conflict on \(p_{m-1},p_m\) applies.
For \(m=1,2\) let \(i\) be the first row reading the early chain.
Its \(D_{ii}\) is zero and it reads only \(p_1\) among the
early columns, by the leading-row equations. Use causal
coordinates with restart \(p_{m+1}=e_1\), early \(p_1=e_i\),
and the restarted bidiagonal basis before \(i\). Leading
prefix rank of the complete basis permits these choices.

If \(i=2\), let \(\gamma=D_{21}\). The two restart rows read
\(R_1=1\) and \(R_2=0,\gamma,\gamma,\ldots\). Equation (2)
at the first and two later samples gives
\(u_2=\gamma,\ X_{21}=x_1\gamma,\ x_2\gamma=0\).
For \(m=1\), the resonance \(Xp_1=e_1-u\) gives \(x_2=-u_2\),
so \(\gamma=0\). For \(m=2\), \(p_2=Xp_1\) requires \(x_2=0\):
otherwise \(p_1,p_2\) have the same first nonzero row but
\(D\) advances only one of them. Then \(Xp_2=e_1-u\)
forces \(u_2=0\). Row two kills \(X,u\) in both cases.

For \(m=1,i\ge4\), the first three restart rows satisfy the
leading computation on \(n=3,\ldots,7\), forcing
\(\mu=-1/2\) rather than \(1/2\). If \(i=3\), set
\(e_1=p_2,\ e_2=(D-I)p_2,\ e_3=p_1\). The two-row test gives
\(D_{22}=1\), and \(D_{31}=D_{33}=0\). Put \(z=D_{32}\).
Then \(R_2=n-3\) and \(R_3=z(n-4)\) after its initial zero.
The quadratic identity (2) on \(n=4,\ldots,7\), compared
with the true \(n=3\) equation, gives \(x_3z=0\).
If \(z=0\), comparison gives \(y_3=X_{32}=u_3=0\) and
the resonance gives \(x_3=-u_3=0\); if \(x_3=0\), then
\(u_3=0\) and evaluation of the polynomial identity at
\(n=2\) gives \(z=0\). Row three again kills \(X,u\).

For \(m=2\), \(p_2=Xp_1\) starts after \(i\), since a nonzero
\(x_i\) would give inconsistent \(D\) actions at row \(i\).
The relation \(Xp_2=e_1-u\) gives \(u=e_1\) on the prefix
through \(i\). If \(i\ge4\), use the first three restart rows
and \(n=4,5,6,7\). Here \(D_{22}=1\), \(u_3=0\), and the
consistency determinant with columns
\(1,n-4,R_3(n),[n/(1-n/3)]R_3(n+1)\) is
\(3(a-1)^2/4\) with \(a=D_{33}\). At \(a=1\), (2) gives
\(x_3=x_2=-3,\ X_{32}=-15/2\), contradicting diagonalizability
at this adjacent repeated clock. If \(i=3\), use
\(e_1=p_3,\ e_2=(D-I)p_3,\ e_3=p_1\). Then
\(D_{31}=D_{33}=0\), \(x_3=u_3=0\). With \(z=D_{32}\),
the row-three read is zero initially and \(z(n-5)\) thereafter.
Its clock equation gives \(X_{31}=0\) initially and then
\(X_{32}=zn/(1-n/3)\) on \(n=5,6,7\). Thus \(z=X_{32}=0\),
so row three kills \(X,u\), impossible.

Every rational integer needed in these comparisons is a unit:
the primitive indices are at most seven, the shifted Cauchy
denominators at most twelve, and the row-four samples use
additional denominators \(n+2\le9\). The factored determinants
and their nonzero constant pivots require only primes at most seven.
The exponential finite differences divide only after \(a\ne0,1\);
resonant sample denominators were explicitly split off. The proof
therefore applies over any residue field available at order \(p\ge12\).

## The new balanced count

For \(p\ge14\), only the previously paid midpoint grades are
used in the following count. On each side reaching grade seven, the ordinary single gains from
grades three through five and the conclusion above give
\(\dim F_7-\dim F_2\ge6\). If the sixth gain was already double
it pays for the same additional dimension. After grade seven
reuse the existing rank steps. Thus in the
[two-sided count](DIRK-LINEAR-WORD-BOUND.md#count-the-same-residual-layers-from-both-ends)
one may count as if the second DIRK threshold were seven:
the count through grade seven is cumulative, and all later
individual steps pay their stated layers. At order fourteen
only the forward side reaches grade seven; from order fifteen
onward both sides do. There is no change to the endpoint reserves.

The resulting word-only lower bounds at orders 14–20 are
**18, 21, 23, 26, 28, 31, 33**, and at order 256 the bound is
**1,318**. These hold uniformly over nonzero commutative unital
rings. The [native Lean count](../lean/RKCert/ReviewedNative/Chronological/DIRKWordEarlyCount.lean)
now proves this cumulative bound unconditionally for word order at least 14.
It uses the same checked six- and seven-input proof in both directions;
the later written improvements are separate. When a previous rooted proof gives a stronger bound,
retain it. Do not add its grade-six surplus to this cumulative
count: that proof may already be paying the same dimension.

### Order fourteen in characteristic zero

The order-fourteen word floor is 19 over characteristic-zero
fields and nonzero characteristic-zero commutative unital rings.
Only one extra backward dimension beyond the uniform count is
needed here.

Trim trailing zero output weights so \(b_s\ne0\), and cancel the
first actual backward discrepancy
\(D_1=A^{\mathsf T}b-(I-C)b\) by replacing \(A\) with
\(A-e_s D_1^{\mathsf T}/b_s\). This preserves the clocks and all
forward word columns through grade thirteen: the correction kills
all forward inputs through grade twelve by the word pairing.
The modified matrix is still lower triangular and has the same
word order. On the reflected side reverse the indices so the
primitive is lower triangular.

The true reflected word rank at six is at least five. If
\(D_2\ne0\), the four strict gains after rank one at grade two
suffice. If \(D_2=0\), \(D_1=D_2=0\) and the nonzero first
seed force the first reflected clock and first row to be zero.
The [signed cubic obstruction, with its characteristic-zero transfer](DIRK14-PRIMITIVE-CORE.md#an-additional-stage-at-every-even-order-from-fourteen)
then excludes rank four at grade six. Here it applies directly
to the actual pure word spaces: the first two defects vanish,
the next four pure ranks would be \(1,2,3,4\), and the genuine
advances and reflected moments through degree twelve supply
the six scalar and three head identities in the high-support
case and the two smaller support tests. No rooted products
are used in this application.

At \(p=14\) the forward side reaches seven and the reflected
side reaches six. The new cumulative theorem gives six forward
directions beyond the endpoint reserve. The reflected rank gives
five directions, and the [bordered midpoint dimension](DIRK-LINEAR-WORD-BOUND.md#physical-dimensions-at-the-middle)
pays eight (including the unused initial reserve if the forward
endpoint row is missing). Thus \(s\ge 8+6+5=19\).
Localizing the nonzero integers and passing to a maximal residue
field transfers this separate improvement to characteristic-zero
rings. No such transfer is asserted for positive characteristic.
