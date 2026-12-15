# Three triangular rank gains at grade eighteen

**Written theorem, independently audited; not Lean-certified.** Let \(F_j\)
be either word residual filtration of a lower triangular Runge–Kutta
method satisfying the word conditions through order \(p\). Over a field
with \(p!\ne0\),
\[
    \dim F_{j+1}-\dim F_j\ge3
        \qquad(p\ge34,\quad 17\le j\le p-17).
\]
Thus the third threshold is \(d_3=18\). This improves the two-sided stage
floor for every nonzero commutative unital ring, by residue-field descent.
No physical endpoint, sign, or nonsingular diagonal is assumed. The
thresholds for the fourth and higher gains are unchanged.

The proof uses the same two intervals as the
[higher-gain argument](DIRK-HIGHER-GAIN.md).
Here two dimensions can be missing from their expected sizes: in that
case a rational transfer can attain the allowed degree growth rather
than exceeding it. We show it cannot then accommodate the independent
actual columns. The only exception to the usual interval geometry is a
two-row first interval that does not yet detect both errors. We handle
that exception without changing the input identities.

## 1. The compressed bank and its intervals

Apply the [isolated-origin compression](DIRK-LINEAR-WORD-BOUND.md#one-rank-step-with-no-physical-endpoint-assumption)
with \(N=18\), retaining the virtual origin and 17 physical coordinates.
The shifted Cauchy matrix for the 17 positive powers is paired through
opposite grade 16, using \(j+16\le p-1\) and denominators at most 34.
Power 18 is used only for the two advances, through grade \(j+1\).
If the gain is at most two, the compressed data are a diagonal \(X\),
a lower triangular \(B\), an error space \(W\) of dimension at most
two, and a basis \(\mathbf p_1,\ldots,\mathbf p_{17}\) with
\[
 \mathbf p_1\in\operatorname{im} X+W,\quad
 \mathbf p_{a+1}-X\mathbf p_a\in W\ (1\le a<17),\quad
 (a+1)B\mathbf p_a-X\mathbf p_a\in W\ (1\le a\le17).
 \tag{1}
\]
There is no paid physical \(\mathbf p_0\). Neither (1) nor the arguments
below require the virtual column of the compressed primitive to be zero.
On a clock fiber the inputs lie in the span of the first input and
the restricted errors; a nonzero clock occurs at most three times, and
zero at most twice. The first physical row must see \(W\): otherwise
it is either zero on all the inputs or the first two inputs demand
different primitive ratios at its proper clock.

Use \(i\) for a physical prefix and subscript \(i\) for restriction
to it. Let \(P_i\) have full row rank and kernel \(W_i\), and set
\(T_i=P_iX_i,\ D_i=P_iB_i\). Both have full row rank by (1):
a row killing \(T_i\) kills all inputs, and the primitive equations give
the same for \(D_i\). We say the prefix detects the errors if the map
\(W\to W_i\) is injective, and detects them by the primitive if also
\(D_i|_{W_i}\) is injective. Once earned, these properties persist by
zero extension of the annihilating rows.

Use the flag \((L_a,f_a,\kappa_a,d_a,S)\) of the
[anchored rank estimate](ANCHORED-CHRONOLOGICAL-RANK.md).
The old threshold excludes \(\dim W<2\); hence \(\kappa_{18}=15\).
The five positive levels have interval caps \(2,4,4,2,0\) and their
entries cost at most five further units. The total cap is 17, so
there are exactly two units of slack. Both central levels \(f=2,3\)
occur. Their deficits sum to at most two. Put \(s=\dim S\) on an
interval of cuts \(a\le c\). The internal split
\((s-d_a,d_c-s)\) satisfies \(d_c-s\le s-d_a\le2\). Thus an
interval of gain 4, 3 or 2 has the following possibilities:
\[
\begin{array}{c|c|c}
\text{gain}&\text{internal split}&
   \text{primitive block when physical length equals gain}\\ \hline
4&(2,2)&\text{two distinct clock pairs, one arrow in each}\\
3&(2,1)&\text{rank one and square zero, preserving clock fibers}\\
2&(2,0)&\text{zero block}\\
2&(1,1)&\text{one clock pair with one nonzero arrow}.
\end{array}
\tag{2}
\]
Indeed the row-image inclusion for \(U|_L\) and row-kernel inclusion
for \(V|_L\) from the anchored estimate give dimensions \(d_c-s\)
and \(s-d_a\), which exhaust the block. The fiberwise half-dimension
bound is saturated. At length four this gives two pairs, since no
fiber has size four. At length three, if its clocks do not all
coincide, the pair supplies the image line and one kernel direction;
it cannot supply another direction in the row kernel. The invariant
row kernel therefore includes the singleton row. This gives
clock preservation also in that case.

For clarity about the prefix ranks, the physical restrictions of
\(L_a\cap C\) are the row space of \(D_{a-1}\). Its source rows in
\(R=(W+\langle h_0\rangle)^\perp\) are exactly the physical
\(W\)-annihilators completed by a virtual entry to kill \(h_0\).
The virtual entry does not contribute to the physical primitive
image by triangularity. The error-reading rank of those rows is
\(f_a-(d_a-\kappa_a)\), since \(E=C\cap W^\perp\).
Also \(\kappa_a=a-1-\dim W_{a-1}\).

Call the first and second central intervals \(I,J\). If the first
split starts with 2, \(\dim(S\cap E)=s-f_a=d_a\le\kappa_a\).
Thus \(L_a\subset C\), and the prefix of length \(b=a-1\le6\)
detects both errors by the primitive. From there physical interval
lengths are their \(\kappa\)-gains, with one intervening row. Their
end is at \(\ell\le15\), decreased by each unit of central deficit.
If the first split is \((1,1)\), all slack is spent there. The second
start has \(f=3,\ \kappa=7,\ s-d_a=2\), so \(d_a-\kappa_a\le1\).
It detects both errors by the primitive at physical row 9, and \(J\)
is full on rows 10–13. The first start has \(\kappa=4\) and
\(d_a-\kappa_a\le1\), so it occurs at row 5 or 6. In the former
case the visible rank is one. In the latter it is two throughout
the first interval (rows 7,8); the primitive rank there is one or
two, since \(d_a-\kappa_a\) is constant on a plateau.

At the end of any block with first split coordinate two, its
two-dimensional column kernel extends by earlier zeros to all of
\(\ker D_i\) at that end. This follows from (2), full row rank of
\(D_i\), and detection of \(W\) there. This kernel is \(X_i\)-invariant.
In the both-full case with \(\ell=15\), crop the last row of \(J\):
it is the later row of a pair. The resulting three-row block has
rank one and an invariant two-dimensional kernel, again the entire
\(\ker D_i\) on the prefix. No claim about a new physical stage is
involved.

## 2. An invertible rational transfer on the final prefix

Write \(P,T,D\) at the chosen final prefix and \(H=\ker T\cap\ker D\),
\(h=\dim H\). We will use a rational matrix \(R(n)\) of positive
column rank, whose columns lie in \(K(n)=\ker(T-nD)\), with
\[
                    P R(n+1)G(n)=T R(n),                    \tag{3}
\]
where \(G\) is invertible over the rational function field.
The normalization prefix at which both errors are detected by
the primitive will be denoted \(b\): it is the first central
start in the usual case and row 9 in the exceptional first-\((1,1)\)
case. In all cases \(K_i(n)\) has dimension two and \(P_i\) is
injective on \(K_i(n)\) for \(i\ge b\) (rationally and at infinity).
A vector in \(\ker D\) vanishes through \(b\), by block support,
also when only the first block has full kernel support. It follows
that \(H\) is its part on the zero-clock fiber. A full, cropped full,
or length-three block has at most one kernel axis on the zero clock
(the length-three block would need all three clocks zero for two).
For a second \((1,1)\), its later axis is in \(\ker D\) and
is not in \(\ker T\) if proper. If the pair is zero it consumes both
zero clocks, with only its later axis killed by the primitive.

Here are the determinant cuts giving (3). Use two shifts if \(h=0\)
and one if \(h=1\), with consecutive states in \(K(n),K(n+1),\ldots\),
each linked by \(P\mathbf v=T\mathbf u\). Restrict the first state
to a complement of \(H\). For \(t\) shifts keep all \(t(\ell-2)\)
constant rows and extend them to a square minor with \(\ell+2t-h\)
primitive rows. There is a loss \(2-h\) at zero from the first state's
\(\ker T\), and the same loss at infinity when the end kernel is clock
invariant (use successive \(X\)-multiples). This is the determinant
argument of the higher-gain proof. In particular any displayed degree
below is after canceling the zero factors.

Three successive actual columns cannot all vanish through the
prefix: the two advances then become exact, and the last two columns
start at the same nonzero clock, forcing different primitive ratios.
For one shift, a projected zero pair has first state in \(H\) on
the prefix and second state zero there. The union of such pairs
lies in a space of dimension \(18-\ell\); a run contains at most
two pairs by the three-column observation. Thus at most
\(2(18-\ell)/3\) of the 16 starts vanish. They cannot overlap at all
when all tail clocks are proper, since then two zero prefix columns
cannot be consecutive.

* For an invariant end kernel with \(h=0\), after any needed crop
  \(\ell\le14\), the triple degree is at most \(\ell\), and all
  15 starts are nonzero. For \(h=1\) the pair degree is at most
  \(\ell-1\), strictly below \(16-2(18-\ell)/3\).
* For a second split \((1,1)\), \(\ell=13\) and the later pair
  axis \(e_{13}\) lies in \(\ker D\). For \(h=0\) it supplies one
  infinity loss, giving triple degree at most \(13+4-2-1=14\).
  If \(h=1\) and the pair is proper, choose the complement to
  contain \(e_{13}\); the degree is at most 12 with at least 13
  starts. If the pair is zero, \(H=\langle e_{13}\rangle\),
  and loss at zero alone gives degree at most 13. The zero pair
  uses both zero labels, so the projected zero pairs do not
  overlap and there are at least 14 starts.

In each case the minor vanishes identically. If \(h=0\), the
decreasing chain flag in \(K(n)\) stabilizes with positive rank,
since there is a two-step chain and \(\dim K=2\). If \(h=1\),
there is a transition with initial state outside \(H\), and not
every generic nonzero transition can land in \(H\). Otherwise
\(TK(n)\subset PH\), and specialization at infinity gives
\(T\ker D\subset PH\). But \(T\ker D\cap PH=0\): if
\(T\mathbf v=P\mathbf h\) with \(\mathbf v\in\ker D,\mathbf h\in H\),
both vanish through \(b\), so \(X\mathbf v=\mathbf h\) exactly,
which forces \(\mathbf h=0\) on the zero fiber. This contradicts
\(\dim T\ker D=1\). Hence the transition induces an isomorphism
on the one-dimensional moving quotient \(K(n)/H\).
Taking its image (with shift undone) gives a complement of \(H\)
and (3); this is the same stabilized-chain construction.

The only case with \(h=2\) is a final \((2,0)\) block with both
clocks zero. Here \(\ell\le13\), the two coordinate axes span
\(\ker D=\ker T=H\), and the square quotient pencil of size
\(r=\ell-2\) has invertible constant and leading terms. Of
the 17 distinct sample values, exactly \(r\) must be singular:
at most \(r\) by the determinant, at least \(r\) to span the
quotient. Their projected columns are independent. There are
at least six ordinary slots. A transition from singular to ordinary
puts the nonzero \(T\)-value of the preceding column in \(PH\).
Independence and \(\dim PH=2\) allow at most two such transitions,
hence at most three ordinary runs. No run has length three: from
its second slot onward the prefix column must be zero, and all
advancing errors there are zero (the columns vanish through \(b\)).
The two
successors are proper-clock columns, so they start at the same
proper clock and impose different primitive ratios there.
Finally at most two runs can have length two. In any family of
globally exact pairs \(\mathbf v=X\mathbf u\),
\(nB\mathbf u=X\mathbf u,\ (n+1)B\mathbf v=X\mathbf v\),
the initial projections to the zero fiber are independent:
on a dependency, take the earliest proper coordinate of any
participating initial column. If two columns reach it, their
successors impose distinct ratios there; otherwise compare the
combination that cancels the zero entries with that column's
successor. The zero fiber has dimension two. Thus at most five
ordinary slots can be accommodated, a contradiction.

## 3. Which transfers can reach the final prefix?

We use two facts from the [higher-gain argument](DIRK-HIGHER-GAIN.md):
normalize (3) on a prefix \(b\) detecting the errors by the primitive,
so \(R_{\le b}\) is regular and of full column rank at infinity and
its leading values are in \(\ker D_b\). Then \(G\) is regular at
infinity, and every proper clock row has growth degree at most two.
This upper bound is the diagonalizable action of
\(\mathbf f(n)\mapsto\mathbf f(n+1)G(n)\) on the row span modulo
rows regular at infinity. The primitive equation puts
\(n^{-1}\mathbf f(n)\) in that same space on every proper clock.

For a block \(L\) following a prefix of length \(c\), lift its error
from the first \(c\) rows by a constant map \(E\). Its equation is
\[
 (X_L-nB_L)R_L=(C+nA)R_{\le c},
 \qquad C=E X_c,\qquad A=B[L,1{:}c]-E B_c.
 \tag{4}
\]
If the end kernel is supported on \(L\), then \(A\) on \(\ker D_c\)
is injective modulo \(\operatorname{im}B_L\): otherwise a nonzero
earlier leading column would extend to the end's kernel.
Thus from preceding degree \(d\) at least one proper row reaches
\(d+1\). A full block reaches \(d+2\), by applying \(B_L\) to
(4), since it commutes with \(X_L\) and has \(\ker B_L=\operatorname{im}B_L\).
For rank two with leading rank two through \(c\), a full block
has rank two at degree \(d+2\) and all of its clocks are proper:
the map on \(\ker D_c\) to the block quotient is an isomorphism,
so \(B_L A\) has rank two. Neither pair can carry a zero label
in the equation \(X_L B_L R_L=B_L(C+nA)R_{\le c}\).
The degree-\((d+2)\) columns then span its end kernel.

These facts give the following reductions.

1. **Both full, full/length three, or full/\((2,0)\).**
   After the possible last-row crop there is still a full block
   and a block with supported two-dimensional kernel. Together
   they force at least three degrees. The \(h=2\) case was already
   excluded in §2.
2. **Both length three.** The intervals are \(7{:}9\) and
   \(11{:}13\) (endpoints included). A rank-two transfer would
   already gain two degrees on \(I\), because
   \(\ker B_I/\operatorname{im}B_I\) has dimension only one:
   \(B_I A\) cannot kill the entire earlier leading plane.
   Then \(J\) adds at least one. A scalar transfer must gain
   exactly one on each interval. Its limit \(G_\infty=\tau\)
   is a proper clock and every zero-clock row stays regular
   in the normalization, since its shifted value times \(G\)
   is read from \(W\) through row 6. When \(H\ne0\), it is a line
   (two zero labels cannot supply two kernel directions of a
   length-three block). Both intervals have a singleton at clock
   \(\tau\): (3) shows that every growing row has label \(\tau\),
   and (4) gives a nonzero class for the new leading column after
   applying \(X_L\), hence also before, modulo \(\operatorname{im}B_L\).
   The leading column lies in \(\ker B_L\), by the next highest
   degree in (4). If the labels all coincided, the two intervals
   would exceed multiplicity three at \(\tau\). With a pair and a
   singleton, \(\ker B_L/\operatorname{im}B_L\) is the singleton. Thus the final pair is zero if \(H\ne0\).
3. **Second split \((1,1)\).** The first block is full, at
   \(7{:}10\), and the second consists of rows 12,13. At rank
   two the first block reaches rank two at degree two, so
   \(G_\infty\) is invertible by (3) on its invariant proper end
   kernel. Zero rows remain regular, and all other rows have
   degree at most two. The final leading matrix would be in
   \(\ker D_{13}\) and have rank two through the first block,
   impossible since \(e_{13}\) lies in that kernel. At rank one
   the full block already forces both allowed degrees.
   The leading final column is a proper-clock eigenvector in
   \(\ker D_{13}\) by (3); it reads nontrivially through the first
   block and together with \(e_{13}\) spans the final kernel.
   This recovers full clock invariance. If \(H\ne0\) the pair
   must therefore be zero and \(H=\langle e_{13}\rangle\).
4. **First split \((1,1)\).** Normalize through row 9. The full
   second block already forces both degrees in the scalar case.
   Its final kernel is invariant and \(H\ne0\) means a zero
   pair in \(J\). The rank-two case is treated in §6.

All remaining scalar transfers end at \(\ell=13\), have a clock
invariant end kernel, and after clearing denominators have a primitive
polynomial column \(\mathbf r(n)\) of maximum degree \(d\).
Here primitive means its coordinates have gcd one.
The normalization and growth statements give \(G_\infty=\tau\ne0\),
maximum degree through \(b\) equal to \(d-2\), and
\[
 G(n)=\frac{\beta(n)}{\alpha(n)}
     =\tau\bigl(1-d/n+O(n^{-2})\bigr)                        \tag{5}
\]
in coprime polynomials. To obtain the subleading coefficient, compare
the two highest coefficients on a row of degree \(d\) in
\(G\mathbf r(n+1)-X\mathbf r(n)\in W\); the error has degree at
most \(d-2\) since it is read through \(b\). In the rank-one case
the growth at a proper row first earns \(\tau\ne0\); then every
zero row has degree at most \(d-2\). The degree bounds below
give \(2\le d\le12\), so (5) is nonconstant over the field.

## 4. A scalar transfer cannot fit the seventeen samples

First record how to detect a predecessor when \(H\) is a line.
It is the later axis of a final zero pair and all other
clocks, including the whole tail, are proper. In
the both-short and second-\((1,1)\) cases, the end of the first
block has no common kernel and can be used to read the preceding
column through \(b\). In the first-\((1,1)\) case, delete the
dead axis **only on the thirteen-row prefix**. Its actual
primitive and clock columns there are zero. The projected
inputs still span, so the new \(T',D'\) have full row rank.
The proper pair's later axis and the unmatched earlier zero
axis span its \(\ker D'\), supported in \(J\). Consequently,
in each case the relation \(T\mathbf u=P\mathbf h\) with
\(\mathbf u\in K(n)\), \(n\ne0\), \(\mathbf h\in H\) forces
\(\mathbf u\) to vanish through \(b\), by restricting to the
earlier end or deleting the axis. Visibility then gives
\(X\mathbf u=\mathbf h\) exactly, hence \(\mathbf h=0\).
The same argument applied to a difference determines a predecessor
through \(b\) when its successor is known modulo \(H\). These
claims hold rationally and at any nonzero finite value, also
after extension of the field. For \(H=0\) the predecessor on
the whole prefix is unique, since \(T\) is injective on \(K(n)\)
for \(n\ne0\).

### Multiplier and exceptional samples

The two-state pencil has generic kernel dimension one, after
restricting the first state modulo \(H\). Indeed at \(H=0\),
a two-dimensional transition would be an invertible rank-two
transfer because \(P,T\) are injective on the successive
kernels. Those cases have already been excluded except first
\((1,1)\), where this scalar argument is used after excluding
rank two in §6. If \(h=1\) the quotient already has dimension
one. Let \(\nu\) count actual starts \(n=2,\ldots,17\) of
nullity greater than one. Use maximal pair cofactors containing
all eleven shift rows. When \(h=0\), they use fourteen primitive
rows, lose one degree at each endpoint (deleting a column
leaves at least one of the two endpoint kernel directions),
and have degree at most 12 after removing the zero factor.
At every exceptional start all cofactors have a further linear
factor. The primitive pair is \((\alpha\mathbf r(n),
\beta\mathbf r(n+1))\). Thus \(d+\deg\beta+\nu\le12\).
Every nonzero root of \(\beta\) would put the primitive
\(\mathbf r\) in \(H\), by \(T\mathbf r=nD\mathbf r\).
A multiple root at zero would do the same. Therefore
\[
                  G=\tau n/(n+d),\qquad d+\nu\le11\quad(h=0).
 \tag{6}
\]

For \(h=1\), write \(\mathbf r^\circ\) for the deletion
of the dead axis and \(q_0=\gcd(\beta,\gcd \mathbf r^\circ)\).
The primitive pair is
\((\alpha\mathbf r^\circ(n),\beta\mathbf r(n+1))/q_0\).
The cofactors use thirteen primitive rows, giving
\(d+\deg\beta-\deg q_0+\nu\le13\) without endpoint losses.
At a nonzero root of \(\beta\), the corresponding value of
\(\mathbf r\) lies in \(H\). Its full multiplicity divides
\(\mathbf r^\circ\), since \(T\mathbf r\) and \(D\mathbf r=T\mathbf r/n\)
vanish to that order and \((T,D)\) is injective off \(H\).
The [valuation form of no-predecessor](DIRK-SUPPORTED-TWO-SLACK.md#a-valuation-form-of-no-predecessor)
applies to the finite predecessor property just proved.
It shows that the only possible nonzero root is one,
and \(\mathbf r(0)\notin H\). Thus zero is simple if it is
a root, and it is indeed a root: if one is a root use the
clock equation at zero, while with no other roots (5) excludes
a constant numerator. Hence \(q_0=\beta/n\) up to a unit and
\(d+\nu\le12\).

For the two-short or second-\((1,1)\) profile, the first block's
end kernel is supported on that block. The final clock-invariant
kernel has one proper direction and the later axis of its zero pair.
On that pair the primitive image and kernel are both \(H\).
After quotienting by \(H\), the projected proper direction and
the earlier zero axis span the new end kernel; the detecting prefix
is unchanged. These are the hypotheses of the
[dead-kernel quotient argument](DIRK-SUPPORTED-TWO-SLACK.md#a-quotient-supported-on-the-final-block).
It excludes a nonzero numerator root, leaving the linear multiplier
with the \(d+\nu\le12\) budget above.

For the remaining first-\((1,1)\) profile we do not use that
quotient exclusion. At the good edges both nondead projected
columns lie in the coefficient span of \(\mathbf r^\circ/q_0\), even if
the projected pair is zero. Good edges miss at most \(\nu\)
vertices of the 17-vertex path. The projected basis spans
dimension 12, so \(12\le d-\deg\beta+2+\nu\).
Thus the only possibilities are
\[
       G=\tau n/(n+d)
       \quad\text{or}\quad G=\tau n(n-1)/\alpha,\quad \deg\alpha=2
       \qquad(h=1).                                         \tag{7}
\]

### Linear multiplier: extend the whole sampled path

In the dead-axis case, discard \(n=2\). At each other
nonexceptional start the first state initially agrees only modulo
\(H\); recover its missing coordinate by reading the clock
advance from its predecessor through \(b\). The predecessor
prediction has invertible multiplier \(G(n-1)\) by (6)–(7),
and the difference has zero read through \(b\) by the preceding
uniqueness argument. Therefore both prefix states agree with
the scalar prediction; they cannot both be zero because all
tail clocks are proper.

For \(H=0\), at most one actual pair has both prefix states
zero. Such pairs are exact by (1) and cannot overlap, and the
independence of their initial zero-fiber projections was proved
in §2. This settles the case of at most one zero tail label.
The two units of slack for all these scalar profiles are spent
on the central levels, so the later full two-row plateau is
at physical rows 15,16. If two zero clocks lie in those rows,
two zero prefix pairs would span all four tail rows but put
the entire primitive image in the proper plane, contradicting
their arrow. Otherwise the two zeros are rows 14,17, and any
such pair's successor would start at a proper tail row
with primitive diagonal zero, impossible. Discard the at most
one zero pair and \(n=2\). In both cases there are at least
\(d+3\) retained starts: \(14-\nu\) for \(h=0\) and
\(15-\nu\) for \(h=1\).

Here is the row continuation. At a new row of clock \(x\) and
primitive diagonal \(a\), put \(\rho(n)=x-na\). From (4)
write \(\rho r_{\rm new}=f(n)\), with \(\deg f\le d+1\).
The target clock relation is
\(\beta r_{\rm new}(n+1)-x\alpha r_{\rm new}(n)=e(n)\), with
\(\deg e\le d-1\) because the error lift uses only the first
\(b\) rows. If \(\rho\ne0\), inserting \(f/\rho\) gives the
cleared residual
\[
 \beta(n)f(n+1)\rho(n)-x\alpha(n)f(n)\rho(n+1)
                         -e(n)\rho(n)\rho(n+1).
 \tag{8}
\]
This vanishes at every retained start by the two actual
primitive readings and the clock equation, without division
by \(\rho\). It vanishes also at zero because \(e(0)=-df(0)\)
by the common error lift. Its degree is at most \(d+3\), so it
is identically zero. A proper-clock pole would require its
location to be both \(-d\) and 1, by (8) at the pole and one
before it; a zero-clock pole at zero is ruled out by (8) at
\(-1\). The new row is thus polynomial of degree at most \(d\):
in the constant-\(\rho\) case a degree \(d+1\) term first
forces \(x=\tau\), then contradicts the subleading term (5).
Its values on both sample states are forced by the adjacent
primitive readings and the clock (the two adjacent \(\rho\)
values cannot both vanish; if \(x=0\), both values are units). At
these starts and their predecessors the integers \(n,n+d\) in
(6)–(7) are nonzero, since \(d\le12\) and \(p\ge34\).

The case \(x=a=0\) occurs only when \(H=0\). Then \(f\)
vanishes at the retained starts, hence identically. If \(L\)
denotes the fixed lift from the first \(b\) rows to this row,
take
\[
 r_{\rm new}(n)=L\mathbf r(n)-
                     L X\mathbf r(n-1)/G(n-1),
 \tag{9}
\]
where only those first \(b\) coordinates are used. There is
no pole at \(n=1\), since \(f(0)=LX\mathbf r(0)=0\);
the degree is at most \(d-2\). The clock reads the second state
correctly and the first from its paid predecessor, uniquely
determined on the original prefix by \(T|_{K(n-1)}\).
Neither predecessor argument needs that preceding edge to
have been retained.

The continuation is polynomial on all 17 rows. The retained
edges miss at most \(\nu+2\) full input columns (\(h=0\)) or
\(\nu+1\) (\(h=1\)). Their total rank is therefore at most
\(d+1+\nu+2\) or \(d+1+\nu+1\), respectively, each at most 14.
This contradicts (1).

## 5. The quadratic multiplier fails on the first paid plateau

Only the first-\((1,1)\) profile remains for this multiplier.
Scale the clock to make the nonzero limit one: divide \(X,B,G\)
by \(\tau\) and replace each actual \(\mathbf p_a\) by
\(\tau^{-a}\mathbf p_a\). This preserves (1) and the anchored flag
(the lowering map on divided powers scales by \(\tau\)).
Let \(V\) be the coefficient span of \(\mathbf r\). The images
\(TV,DV,PV\) coincide by (3) and the pencil relation, or by
testing their annihilators. Write \(w=\dim(V\cap W)\).
If \(w=0\), the row polynomial span of \(D\mathbf r\) would equal
that of \(\mathbf r\) and be invariant under multiplication by \(n\).
If \(w=1\), it has codimension one and both it and its \(n\)-multiple
are contained in the row span of \(\mathbf r\). Successively
requiring one more \(n\)-multiple to remain loses exactly one
dimension each time: the previous condition loses at most one,
and a nonzero stable space would be \(n\)-invariant. The last
generator and its consecutive powers of \(n\) therefore span the
whole row space. Primitivity forces the common factor to be a
unit, so this space is \(\mathcal P_d\), the polynomials of degree
at most \(d\). But \(\alpha\) divides \(P\mathbf r(n+1)\).
At its two roots, or using value and derivative at a double root,
this gives two independent vectors in \(V\cap W\), a contradiction
(extend the field to split \(\alpha\) if necessary).

Thus \(W\subset V\), and \(TV=DV=PV\) implies \(X V,B V\subset V\).
Causally quotient by \(V\) by subtracting the canonical interpolant
on its earliest pivot rows. The clock remains diagonal, since
\(V\) is invariant, and the primitive remains lower triangular.
All error vanishes. A nonzero quotient would have its first
nonzero input in the image of the clock, and the first and second
primitive ratios would conflict on the same proper clock.
Therefore \(V\) fills the thirteen rows. Since \(d+\nu\le12\),
this gives \(d=12,\ \nu=0\), the coordinate profiles are a basis
of \(\mathcal P_{12}\), and (5) fixes \(\alpha=n^2+11n+\eta\).

Put \(q(n)=\alpha(n-1)\). A row has zero \(W\)-reading exactly
when its polynomial is divisible by \(q\). Indeed
\(\mathbf r^\circ=(n-1)\mathbf s\), and canceling in (3) gives
\(P\mathbf r(n+1)=\alpha(n)D^\circ\mathbf s(n)\).
The eleven rows of \(P\) give all multiples of \(q\) in
\(\mathcal P_{12}\). Also every proper profile is divisible
by \(n(n-1)\). At one the column lies in \(H\). At zero,
\(T\mathbf r(0)=0,\ D\mathbf r(0)=-P\mathbf r(1)/\alpha(0)\).
Deleting the final dead axis as in §4 makes both residuals
zero on the deleted prefix, whose primitive kernel is supported
on \(J\). Thus \(\mathbf r(0)\) vanishes through the normalization
prefix and \(X\mathbf r(0)=0\).

The final proper pair is at clock one. The first central
interval's fiber bound \(d_c-s=1\) supplies a separate repeated clock,
also when its physical length exceeds the \(\kappa\)-gain.
This clock is proper because the final pair uses both zero
labels, and it differs from one by the multiplicity bound.
If \(q(0)=0\), the two independent proper profiles at that
clock would read only one dimension of \(W\), as both vanish
at zero. Their nonzero \(W\)-neutral combination
would satisfy \(G(n)F(n+1)=xF(n)\), forcing \(x=1\) by leading
terms. Thus \(q\) is coprime to \(n(n-1)\) (and \(q(1)=\alpha(0)\ne0\)).

Divide the eleven proper profiles by \(n(n-1)\). They now form
a basis of \(\mathcal P_{10}\), with \(W\)-reading given by the
remainder modulo \(q\). Let \(S_i\) be the span of the first
\(i\) of these profiles. All of the first six physical rows
are proper and \(S_6\subseteq\mathcal P_8\) by the degree gap
through the normalization prefix. Each \(S_i\) for \(i\le6\)
is invariant for \(X,B\) by causality, and \(X\) is diagonalizable
on the proper space. On \(U=q\mathcal P_8\) the actions are
\[
           X(qg)=n(n+1)g(n+1),\qquad B(qg)=(n+1)g(n+1).
 \tag{10}
\]

The first two rows already read both errors. The first cannot
have zero reading by (10), since its clock is nonzero and its
primitive scalar cannot satisfy \(Xf=nBf\).
If \(S_2\) reads only one dimension, \(S_2\cap U\) is a line.
Let \(m\) span its primitive image. Then \(m(-1)=0\)
and \(S_2=m\mathcal P_1\), since it contains \(m,nm\).
Write \(\gcd(q,m)=n+c\), \(q=(n+c)\ell_0\), as the gcd has
degree one. The primitive of \(m\ell_0\) is \(m\) by leading
coefficients. By (10),
\[
             (n+1)m(n+1)=(n+c+1)m(n).
\]
Thus \(c=\deg m\in\{1,\ldots,7\}\); the solution is a multiple
of \(\prod_{j=1}^c(n+j)\), by subtracting the matching leading
product. The other factor \(\ell_0=n+9-c\) is distinct from
\(n+c\) and does not divide \(m\); hence \(c\le4\).
For \(1\le l\le10-c\), \(m\mathcal P_l\) is invariant by
(10) after dividing its polynomial factor by \(\ell_0\):
the actions on \(m\ell_0g\) give \(mng(n+1)\) and \(mg(n+1)\).
The clock eigenvalue one has multiplicity at least \(9-c\)
on the successive degrees beyond \(m\mathcal P_1\).
Its neutral eigenspace there is at most one-dimensional
because \(ng(n+1)=\ell_0(n)g(n)\) fixes the degree of \(g\)
and determines it up to scale. The \(W\)-reading adds at
most one dimension (every row has factor \(n+c\)). This
contradicts diagonalizability and \(9-c\ge5\).

Now the saturated first level \(f=1\) has physical prefixes 3 and
5 as endpoints: \(\kappa\) runs from 1 to 3 and both errors
are visible. Its rows 4,5 are a proper repeated clock \(x\)
with zero diagonals and a nonzero arrow. As \(s-d_a=1\) and
\(\kappa_a=f_a=1\), \(\dim(S\cap E)=d_a\le\kappa_a\);
hence \(L_a\subset C\), and \(L_c\subset L_a+E\subset C\).
The primitive row spans \(M_i=B(S_i\cap U)\), \(i=3,5\),
therefore have \(W\)-reading of rank one. Equivalently
\[
      M_i=\{h\in S_i:\ h(-1)=0,\ nh\in S_i\};
\]
in the converse direction invert \(X\) on \(S_i\) using (10)
and its proper labels.

For \(h(-1)=0\) put
\[
       \mathcal R h=nh-\frac{q(n)h(n-1)}n .
\]
It does not raise degree and acts on the leading degree \(a\)
by the coefficient \(a-9\). Also
\(\mathcal R(nh)=(n-1)\mathcal R h+nh\).
If a new zero-diagonal row \(f\) has clock \(x\), choose
\(s\in S_3\) with its \(W\)-reading and put \(h=B(f-s)/x\).
Then \(f=Xs/x+nh\) and \(\mathcal R h=(I-X/x)s\) by (10).
This applies to both rows of the pair.

Let \(w_0\) span \(S_3\cap U\), and \(m=Bw_0\) (its reading is
nonzero, since \(M_3\) has rank one). Applying the preceding
formula to row 4 gives \(h,\mathcal R h\in S_3,\ nh\notin S_3\).
After scaling row 5, its arrow gives the corresponding
\(k=nh+t\), with \(t,\mathcal R k\in S_3\).
Since \(h,k\in M_5\), their reductions are multiples of \(m\).
Thus \(h=A_0m+B_0w_0\) and \(k=B_0nw_0+C_0m+D_0w_0\).
Here \(B_0\ne0,\ nw_0\notin S_3\), as \(nm=Xw_0\in S_3\).
Also \(w_0(-1)=0\) since both \(h\) and \(m\) vanish there.
As \(\mathcal R m=nm-w_0\in S_3\), the two conditions give
\(\mathcal R w_0,\mathcal R(nw_0)\in S_3\).
Now \(q\) divides \(\mathcal R w_0\), so \(\mathcal R w_0=\lambda w_0\).
The identity for \(\mathcal R(nw_0)\) forces \(\lambda=-1\)
since \(nw_0\notin S_3\). Thus \(\deg w_0=8\). This makes
\(nh=A_0nm+B_0nw_0\) of degree nine, contradicting
\(nh\in S_4\subseteq \mathcal P_8\).

## 6. The first split \((1,1)\) at rank two

Only \(H=0\) can support rank two. At the first central entrance
the visible error rank is one or two (§1). If the primitive
already detects both errors there, normalize through row 6.
The second full block forces an increase of two over the
maximum degree through row 9, so the earlier rows must all
be regular. In (4) at \(I=[7,8]\), equality of degree-one
terms gives \(A(\ker D_6)\subseteq\operatorname{im}B_I\).
Every vector in \(\ker D_6\) therefore extends to \(\ker D_8\).
But \(\ker D_8\) has dimension two and contains \(e_8\),
so it cannot project onto a two-dimensional space.

### The five-row entrance

If only one direction of \(W\) is visible, the first prefix
has five rows. We show it forces eight consecutive input columns
to vanish there. Write its error line as \(\mathbb F\mathbf u\).
The first entry \(u_1\) is nonzero: otherwise the initial clock
image forces the first row either to vanish on every input
or to force two primitive ratios on the same proper clock.
Normalize \(u_1=1\), put \(s_a=(\mathbf p_a)_1\), \(t=X_{11}\),
and subtract \(B_{11}\mathbf u e_1^{\mathsf T}\) from \(B\),
calling the result \(\widehat B\). Then
\(n\widehat B\mathbf p_a=X\mathbf p_a-t s_a\mathbf u\) for \(n=a+1\).
On row two with profile \(z_a\), clock \(x\), and coefficients
\(b_2=u_2,\ c=\widehat B_{22},\ e=\widehat B_{21}\), this is
\[
 (x-nc)z_a=(t b_2+ne)s_a.
 \tag{11}
\]
If \(xe+t b_2c\ne0\), write \((s_a,z_a)=
(x-nc,t b_2+ne)v_a\). The second clock equation gives
\(n v_a=(\gamma+\delta n)v_{a+1}\), so the nonzero \(v_a\)'s
form a terminal interval. Apply the
[one-error polynomial continuation](DIRK-EARLY-GAINS.md#polynomial-continuation):
if length at least five, it fits the next two rows at \(q=1,2\)
and requires \(\gamma/\delta=3\), as \(s_a/v_a\) is affine.
Then all \(v_a\) are nonzero, and the fifth row (at \(q=3\))
requires \(\gamma/\delta=4\). The zero-clock guard in that
lemma holds: a later zero has nonzero error entry and both
first clocks proper, so the initial affine factor does not
vanish at zero. Thus length at most four leaves the first
thirteen \(s_a\)'s zero.

If \(xe+t b_2c=0\), either \(x=c=0\) and (11) allows only
one nonzero \(s_a\) (here \(tb_2\ne0\)), or
\(tb_2=\lambda x,\ e=-\lambda c\). Then \(z_a-\lambda s_a\)
is supported on one exceptional index \(k\) with \(x\ne0\).
It is nonzero by row independence, and its clock equation
forces \(\operatorname{supp}s\subseteq\{1,k,k+1\}\):
the error coefficient \(b_2-\lambda\) cannot vanish, since
a nonzero geometric sequence of nonzero ratio cannot be supported
at only one index. On a zero run of \(s\) of length at least
three, only its first column can survive, on the single
zero-clock axis: the others advance exactly and would impose
conflicting primitive ratios. If one of the at most two runs
has length at least nine, at least eight consecutive columns
vanish on the prefix. Otherwise both runs have length at least
six, and their possible surviving columns span just the one
zero axis. Together with the at most three other columns this
cannot span five rows. This proves the claim.

Those eight full columns are independent on the remaining rows.
Their errors vanish through row five and therefore lie in a line.
Discard the first column to earn the initial clock-image relation
from the preceding paid clock step. Compress the next seven
independent columns to their earliest independent row readings;
the diagonal clock, causal primitive and common error line
are preserved by this row interpolation. The same one-error
argument works on any seven consecutive paid sample indices.
Three consecutive zero first-read values are impossible by exact
advancing and independence. Two disjoint zero pairs are impossible
by zero-fiber independence as in §2. Thus the dependent alternative
in (11) fails; the affine alternative has \(v_3,\ldots,v_7\ne0\),
so continuation at \(q=1,2\) forces ratio 3 and makes \(v_2\ne0\).
Then \(q=3\) conflicts again. A zero error line instead fails
immediately by the first proper primitive ratios. The continuation
only compares \(n,n+1\) and tests polynomials of degree at most
five, so shifting the consecutive inputs changes neither the
degree argument nor its guard; every actual index and its shift
by three is at most 21.

### The six-row entrance with primitive rank one

Here the error is visible through 6, \(I=[7,8]\) is a pair at
clock \(\xi\), and the primitive read on \(W\) is rank one through
8 and rank two at 9. Normalize the rank-two transfer through
9 and let \(V_9=R_{\le9}(\infty)\), a basis of \(\ker D_9\).
The full \(J\) has proper pairs and reaches rank two at degree two
by (4). Equation (3) at that degree shows \(G_\infty\) is similar
to the clock on its end kernel.

Let \(w\) span \(W_8\cap\ker D_8\); then
\(\ker D_8=\langle w,e_8\rangle\).
The projection of \(\ker D_9\) to this plane is not contained in
\(\mathbb Fw\): if \(B_{99}\ne0\) it is onto, while if
\(B_{99}=0\) a lift of \(w\) differs from its \(W_9\)-lift
only by the primitive-null axis \(e_9\), contradicting rank
two on \(W_9\). If \(V_9\) vanishes through 6, it then spans
\(e_8,e_9\), and (3) at infinity gives eigenvalue \(\xi\).
Otherwise its projection through 6 spans \(w_6\);
taking the limit of (3) gives \(X_6 w_6\in W_6\). Also
\(B_6w_6\in W_6\).

To propagate this last assertion about \(X\), the rational plane
must retain rank two through row 6, not just at row 9.
If rank first drops on deleting row \(i\in\{7,8,9\}\),
choose a rational basis at \(i\) with second column \(e_i\).
The pencil forces \(X_{ii}=B_{ii}=0\) since \(P_i e_i\ne0\).
If the earlier first column has nonzero \(P_{i-1}\)-read,
equation (3) through \(i-1\) forces \(G_{12}=0\), and then
through \(i\) it forces \(G_{22}=0\). If that first read is
zero, the earlier first column lies in \(W_{i-1}\) and is
killed by \(T_{i-1},D_{i-1}\). On \(W_{i-1}\) the latter has
rank at least one, so rescale this column to a constant.
Its extension differs from the constant \(W_i\)-lift only
by a multiple of \(e_i\), killed by both \(T_i,D_i\).
The pencil on the constant lift makes both images zero
separately. Thus \(T_i R_i=0\) but \(P_i R_i\ne0\), again
contradicting invertibility in (3).

The rational plane at row 6 is now \(K_6(n)\). Change rational
basis so the second column restricts to the constant \(w_6\).
The other column has nonzero \(P_6\)-read, so
\(G_{12}=0,\ G_{22}\ne0\) in this basis. With \(E\) the
error lift to \(I\), its second-column equation is
\[
       (X_I-nB_I)r_{I,2}=E X_6 w_6-nB_I w_I
\]
by \(B_8 w\in W_8\). At the first pair row, if \(\xi\ne0\)
it identifies \(\xi r_{7,2}\) with the clock lift;
if \(\xi=0\) it says the clock lift there vanishes.
In both cases the clock read is zero, so (3) (using the
triangular transfer) forces \(r_{7,2}=w_7\).
The second primitive row then gives the analogous zero
clock read there, using the single arrow. Once again (3)
forces \(r_{8,2}=w_8\), and \(X_8w\in W_8\).

Return to the original normalization through 9. On row prefix
8 its leading transfer gives
\[
                (P_8V_8)G_\infty=P_8X_8V_8=\xi P_8V_8 .
\]
The read is nonzero because the projection to \(\ker D_8\) is not in \(W_8\).
Thus in either branch \(\xi\) is an eigenvalue of \(G_\infty\).
But it would then occupy twice in \(J\) as well as twice
in \(I\), exceeding multiplicity three. This excludes rank two
and completes all allocations.

## Consequence for the stage floor

Use \(d_1=3,\ d_2=6,\ d_3=18,\ d_k=2k^2+k-2\) for \(k\ge4\)
in the [balanced count](DIRK-LINEAR-WORD-BOUND.md#count-the-same-residual-layers-from-both-ends),
with the earlier grade-six treatment unchanged. The local result
applies at orders 34 and 35, but only enters the balanced
floor at order 36. Replacing 19 by 18 adds one at order 36,
two at every order at least 37, and zero at smaller orders.
The [exact arithmetic replay](dirk-higher-rank-count.py) gives:
\[
\begin{array}{c|rrrrrrrr}
p&34&35&36&37&38&70&128&256\\ \hline
\text{prior word floor}&70&73&75&78&81&196&480&1340\\
\text{new word floor}&70&73&76&80&83&198&482&1342
\end{array}
\]
This is a word-only bound; ordinary rooted order implies those
conditions. For a method over a nonzero commutative unital
ring the cleared tall condition makes \(p!\) a unit. After
reducing the same-width tableau modulo a maximal ideal the
field has characteristic zero or \(>p\), which pays all
sample integers, shifted Cauchy denominators and polynomial
comparisons above. No ordered-field structure or positivity
is used.
