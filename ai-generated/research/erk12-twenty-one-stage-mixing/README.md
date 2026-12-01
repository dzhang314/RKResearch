# True stage-mixing deformations and compression limits of the exact 21-stage ERK12

The [published real 21-stage tableau](../erk12-twenty-one-real/README.md)
is **not isolated**. It belongs to an exact nine-parameter local real
family of tableaux of ordinary order twelve. We give a characteristic-zero
Jacobian rank sandwich \(214\le\operatorname{rank}J\le219\) at the
published tableau, for all 7,813 true rooted conditions and all 231 strict
tableau coordinates. The upper rank bound is a twelve-dimensional
tangent construction, not an integration of all twelve directions.

The entire equal-clock linear mixing orbit of the **fixed published**
tableau has no finite singular similarity limit, no literal fused row,
and no removal preserving all surviving actual rooted profiles through
size twelve. Separately, varying the old first clock and one reverse
tap together with the six matched signed masses permits neither further
literal row fusion nor elimination of an output-silent row by preserving
all surviving profiles. These are scoped compression vetoes, not a
general lower bound or an order-twelve tableau of width twenty.

## A true rooted conjugacy, not a same-abscissa substitution

Write \(c=A\mathbf1\), \(C=\operatorname{diag}c\), and let \(\Phi_t\)
be the original elementary weight vector of the actual rooted tree
\(t\). A stage is called truthful here if
\[
 (A\Phi_u)_i=c_i^{|u|}/u!\qquad (|u|\le5),
\]
where \(u!\) is the rooted tree factorial. Consider a real invertible
lower-triangular matrix \(S\), with \(S\mathbf1=\mathbf1\), supported
on blocks of equal clocks, and with nonidentity rows supported only
on truthful stages in the same block. Set
\[
 A'=SAS^{-1},\qquad b'=bS^{-1}.
\]
Strict lower triangularity survives and \(A'\mathbf1=c\).
For every true rooted tree \(t\) of size at most twelve,
\(\Phi'_t=S\Phi_t\). This follows by induction:
\(A'\Phi'_u=SA\Phi_u\) for the children, and on every mixed row
each incoming child factor of size at most five is constant
over that row's support. There is at most one larger child,
since two children of size at least six would make size at
least thirteen. Thus the root product commutes with the mixing
on that row; the leaf uses \(S\mathbf1=\mathbf1\). This proves
\(b'\Phi'_t=b\Phi_t\) without assuming all elementary weights can
be conjugated at arbitrary order. The size-thirteen bush is also
unchanged, because all its children are leaves and \(Sc^{12}=c^{12}\).
The existing nonzero bush therefore still separates exact order twelve.

We use \(F_1,\ldots,F_9\) for the forward rows, \(P_r\) for the six
positive-labelled old reverse donors, \(r=0,\ldots,5\) in **reverse**
chronology, and \(S_j\) for the six interior scalar rows indexed
\(j=0,\ldots,5\) in reverse chronology. Positive-labelled does not
restrict the actual old donor mass to be positive. All suffix rows
are truthful as above: the original \(D_F\) pays all true input
sizes through five, and the attachment \(B=(I-TE)D_F\) cancels
their true suffix powers on each strict row. The origin \(F_1\)
and the output row \(F_8\) are also truthful by the old ordinary-six
method. The available mixing groups used here are
\[
 (F_1,P_4,P_3),\quad (F_8,P_0),\quad
 (S_0,P_5),\quad(S_3,P_2),\quad(S_4,P_1),
\]
each in primal chronology. Row sums one leave seven free strictly
lower entries, with diagonal entries fixed by those row sums.
Nonzero diagonals give an open seven-parameter family.

In particular, varying the six nonzero equal/opposite masses
\(M_r,-M_r\) in the raw reverse assembly is already inside this
orbit at fixed forward block and scalar taps. In each scalar
innovation replace the signed pair coefficient by \(M_r/\lambda_j\)
at its matched scalar clock. This retains the equal normalized
columns for the negative/scalar fold. To see the precise
conjugacy, let \(\alpha_r\) be the physical scalar or forward
endpoint matched to \(P_r\), and introduce the paid difference
\(w_r=M_r(u_{P_r}-u_{\alpha_r})\) on any vector \(u\).
The induced linear engine is independent of the masses in
the coordinates consisting of \(w_r\) and all non-\(P\) rows.
Indeed \(M_r[(Au)_{P_r}-(Au)_{\alpha_r}]\) contains an old
term \(\sum_{k>r}L_{kr}w_k\); all other terms come from the fixed
scalar primitive and decoder coefficients on \(u_{S_i}-D_Fu_F(x_i)\).
The extra \(M_r/\lambda_j\) scalar correction is exactly the
matched scalar transpose row and was subtracted. The ordinary
readout becomes the fixed scalar readout plus \(\sum_r w_r\).
Thus a change \(M_r\mapsto M'_r\) rescales the difference
\(P_r-\alpha_r\) by \(M_r/M'_r\). It is not an additional six
independent degrees of freedom.

## Two more directions, and no false rank drop in the forward head

Use \(\alpha\) for the earliest rough forward clock (not the
mesh parameter with the same letter in the original construction).
Replace the old first nonzero row by \(a_{21}=\alpha\ne0\).
In each later row of the seven-stage ordinary-six submethod,
divide its old second-column coefficient by \(3\alpha\) and
compensate on the origin column to keep its row sum fixed.
The exact rational original-root replay verifies all 37 old
conditions identically as functions of \(\alpha\). Its old
output vector \(b_F\) is unchanged and has zero coefficient
on that moved stage, so \(b_F C_F\), both appended rows and the
quartic decoder are unchanged in their stage coordinates.

Here is why this extends to the *actual* order-twelve assembly,
also for any old tableau variation over the dual-number ring.
For an actual ordinary-six old head, the cubic decoder uses its
literal endpoint evaluations, the zeroth moment \(b_F\), and
the first moment \(b_F C_F\). The quartic decoder adds the true
midpoint evaluation at the \(I_{1/2}D_3\) row. Both decoders
are exact through their possible degree using these readouts:
\(b_F C_F\Phi_t\) is the original tree formed by adding a
leaf to the root, and the endpoint and midpoint values
are genuine incoming low integrations. The quartic and cubic
decoders have the same half-primitive because their difference,
when padded, is proportional to
\(X(X-1)(X^2-X+1/5)\), which integrates to zero on \([0,1/2]\).
Thus the degree-four decoder is truthful through size five.
The size-six sources have degree at most five, vanish at
\(0,1/2,1\), and integrate to zero by actual ordinary six.
They lie in the same two-dimensional space \(U_6\) as in the
published construction. The sources of nonunary size seven have
degree at most six and vanish at the same three sites, so lie
in \(U=X(X-1)(2X-1)\mathbb R[X]_{\le3}\). The unary size-seven
source at the midpoint reads exactly \(I_{1/2}\rho_t\) for its
size-six child \(t\); at the endpoints it vanishes. These are
exactly the forward source hypotheses of the published one-source
proof. That proof only uses these containments, the nominal
primitive/Fubini relations and the fixed reverse payments;
no additional head rank assumption is used. The two forward
endpoint fusions continue to be literal identities.

The specialized exact minors for \(V_5=\operatorname{span}
\{\Phi_t|_F: |t|\le5\}\), the size-six source space and the combined
size-six/nonunary-seven source space are respectively
\[
 \alpha^2(9\alpha-4)^2/45349632,\qquad
 -(9\alpha-4)/108,\qquad
 -(9\alpha-4)^2/11664
\]
on one choice of genuine source rows. At \(\alpha=4/9\), the
first selected minors vanish but alternate exact rooted rows
give the **same complete ranks \(9,2,4\)**. In particular this
is not a shortcut to a narrower forward block.

For the scalar tap direction, write \(\tau=\Gamma_{4,0}\)
in zero-based reverse interior chronology. Let \(\Gamma\)
solve the same twelve linear gates of the original witness
with \(\Gamma_{1,0}=k\), \(\Gamma_{5,4}=g\) fixed as in its
construction, and with \(\Gamma_{4,0}=\tau\) instead of zero.
The exact 15-by-15 coefficient determinant is nonzero.
The four coupled gates do not change. For each of the two
\(h\in U_6\) basis rows, its \(C_h\) has fixed four
\(B_5\) moments, its fifth coordinate is fixed by \(g\),
and its last coordinate is zero. These fix \(C_h\), because
\(Y(Y-1)\mathbb R[Y]_{\le3}\) evaluated on the first four
distinct interior sites has full rank. For each actual length-four
old discrepancy \(\sigma\), the change of \(\delta(\sigma)\)
annihilates the four \(U\)-moments and vanishes on the first
two coordinates due to the pin at \(k\). The remaining four
distinct nodes, with all \(\lambda_i X_i(X_i-1)(2X_i-1)\ne0\),
give another invertible Vandermonde. Thus each \(\delta(\sigma)\)
and every \(\mathcal E_h(Y)\) is unchanged in the coupled equations.
The original exact proof therefore still applies for every
real \(\tau\).

The seven stage-mix directions change only rows/weights in or
after the old block. They are independent at the literal:
if their infinitesimal change in the tableau vanishes, the
rooted conjugacy gives \(H\Phi_t=0\) for the mixing differential
\(H\), hence \(H=0\) by full actual \(V_{11}\) below. The
\(\tau\) direction is detected in the unchanged pre-old block
at \(A_{S_0,S_4}=\lambda_4\tau/\lambda_0\). The
\(\alpha\) direction changes \(a_{21}\). These give a local
nine-parameter exact chart at the published tableau, whose
nine independent derivatives have just been distinguished.

The rational 37-by-28 old Jacobian (21 strict entries plus
seven old weights) has rank 24 and four independent exact
null vectors. Each yields an actual ordinary-six old tableau
over \(\mathbb R[\epsilon]/(\epsilon^2)\), by the first-order
rooted recursion. Both decoder linear systems have fixed
real invertible coefficient matrices; all head and source
identities above hold over this ring, as do the same reverse
payments and the signed folding identities. The physical
first seven rows and appended old output retain all 28 head
coordinates, so the four extended tangents are independent
of one another and of the other eight tangent directions
(\(\tau\) and seven mixings). This proves \(12\) true ambient
tangents. The other three old null vectors beyond the
\(\alpha\) tangent are not claimed to be integrable.

## Exact finite-limit and profile-preserving removal vetoes

In the fixed published tableau, exact replay gives all of the following.

* The span \(V_{11}\) of the true rooted profile vectors through size
  eleven is all of \(\mathbb R^{21}\).
* The 21 selected actual covectors \(bW(A,C)\), for words \(W\) in
  \(A,C\), span the dual of \(\mathbb R^{21}\).
* On each equal-clock group \(G\), the columns of \(\binom{A}{b}\)
  restricted to \(G\) have full rank \(|G|\), not just for groups
  that happen to contain a zero-output row.

All three statements use explicit minor choices evaluated at both
square-root signs at a good split place (and corroborated using
a second prime). For example the 21-word determinant is \(93,8\)
at \(137\) and \(115,24\) at \(139\). The transfer to the
oriented real point is exact: if the real determinant \(a(v)+s b(v)\)
vanished, its norm \(a(v)^2-s^2b(v)^2\) in the irreducible
degree-28 base would vanish. The paired field values of the
norm are their two nonzero determinants multiplied together.
All rational denominators used in the reductions are checked;
no assumption that the quadratic quotient is itself a field
is needed.

If \(A_n=S_nAS_n^{-1}, b_n=bS_n^{-1}\) converge finitely
with \(S_n\) in the supported mixing orbit of the fixed
literal, the true rooted relation for a basis of \(V_{11}\)
bounds \(S_n\) (indeed determines its limit). The word relation
\(b_nW(A_n,C)=bW(A,C)S_n^{-1}\) similarly bounds \(S_n^{-1}\)
and determines its limit. Those limits are mutual inverses.
Thus there is no finite singular similarity limit, including
a path on which the six masses in the original unnormalized
description approach zero. This statement holds with the
literal \(\alpha,\tau\) fixed, and is not a compactness theorem
for all other real deformations.

A rank-20 quotient \(P\) supported on equal-clock groups, with
\(PA=A'P,\ PC=C'P,\ b=b'P\), would have an \(A,C\)-invariant
kernel annihilated by \(b\), which the word rank excludes.
Alternatively its one-dimensional kernel lies in a clock
group and is killed by \(A\) (strict nilpotence), so the joint
minor vetoes it already. This does not require assuming that
the hypothetical quotient has a viable chronology. Conversely,
lower-triangular invertible mixings do preserve explicit
chronology, as established above. No nonconjugate
20-stage construction has been excluded by this argument.

Every tableau in this fixed similarity orbit retains full
\(V_{11}\), and so no pair has equal actual rooted profiles
through eleven. In a deletion preserving the other actual
profiles through twelve, exact outputs through eleven force
the original removed weight to be zero by full \(V_{11}\).
For each surviving row, the unary-root readings of \(V_{11}\)
force equality of its full original linear functional with
the new row padded by a zero on the deleted coordinate.
This would require \(A'_ne_i=0\) and \(b'_ne_i=0\) in the
pre-deletion tableau, writing \(A'_n,b'_n\) for a member of
the orbit. Its pullback \(S_n^{-1}e_i\) is nonzero and
supports only the same clock, contradicting the block joint
minor. This profile-preserving deletion veto allows free
output weights and arbitrary chronological re-tapping; it does
not cover changing any surviving original rooted profile.

## Separate uniform audit of the unmixed \((\alpha,\tau,M)\) charts

For all \(\alpha\ne0\), real \(\tau\), and all six \(M_r\ne0\)
in the explicitly normalized reverse assembly, no ninth
literal merge occurs. All nine forward rows are distinct by
full actual \(V_5\); the moved second head row has \(Ac=0\),
so it cannot equal any same-clock truthful suffix row with
that nonzero clock. For the fixed other forward clocks, the
six nonendpoint scalar sites are separated from \(0,1,1/2,1/3,2/3\)
at the certified real root. In the suffix the only other
equal-clock cases are:
* \(P_5,S_0\), separated by the nonzero actual read of \(S_0\)
  in \(P_5\), from \(L_{12,5}=I_rD_{R,5}\);
* \(P_2,S_3\) and \(P_1,S_4\), separated by the nonzero
  chronological old reads \(L_{3,2}\) and \(L_{2,1}\),
  respectively, of an already distinct old donor;
* \(P_4,P_3\) at the origin, separated from the origin and
  each other by their guaranteed reads from \(P_5,P_4\)
  using \(L_{5,4},L_{4,3}\); and \(P_0\) at clock one,
  separated from every forward stage by its read from \(P_1\),
  using \(L_{1,0}\).
The indicated old coefficients are multiplied only by live old
mass ratios; earlier literal aliases do not cancel these
reads. The arithmetic replay certifies the indicated old
entries individually, not just a numerical rank of \(A\).

An output-silent stage can be removed without changing the
other elementary weights only if every affected later incoming
row can be rewritten on earlier survivors for all the necessary
true stage reads. The eight scalar masses are strictly
positive at the oriented root, and no positive-labelled
\(P_r\) can be output-silent while \(M_r\ne0\). Among
the interiors, therefore, possible output silence occurs only
on the matched \(S_0,S_3,S_4\) after a mass cancellation.
All forward rows are already essential as reads: for \(F_1\)
through \(F_8\) there is a later forward row with a fixed
nonzero tap (or nonzero for every \(\alpha\ne0\)), and for
\(F_9\) the first primal scalar row reads its nonzero decoder
half-column primitive at \(x=(1+v)/2\). Full forward \(V_5\)
forces that read in the unary profiles of size at most six.

For the two later matched scalar labels \(j=3,4\), the fixed
\(\sigma_2=Y(Y-1)(Y-1/2)(Y-r)\), with \(r=y_0\), has nonzero
actual action \(\sum_{\ell<j}\Gamma_{j\ell}\sigma_2(y_\ell)\),
respectively in \((-0.037038,-0.037037)\) and
\((-0.013145,-0.013143)\). This action is unchanged by
\(\tau\) by the \(\delta\)-invariance above. Since
\(\sigma_2(y_0)=0\), some \(\ell\ge1\) has a nonzero incoming
tap from \(S_j\) in the later primal row \(S_\ell\), namely
\(\lambda_j\Gamma_{j\ell}/\lambda_\ell\). No folded old row
contributes a cancelling tap from \(S_j\) to this receiver.
For \(j=0\) likewise the old recipient \(P_5\) has the nonzero
tap described above, even when the output weight of \(S_0\)
cancels.

These nonzero taps have **actual rooted separators** at the
affected prefixes. For a tree with all children of sizes
at most five, its suffix derivative is \(g_t(c)\).
Subtract a combination of true size-at-most-five profiles
matching its first nine entries, using full \(V_5\) on the
head. The result is zero on the head and exactly
\(\rho_t\) at the suffix clocks. Up to tree size seven these
residuals span \(X(X-1)(2X-1)\mathbb R[X]_{\le3}\).
There are at most four distinct preceding scalar phases
at \(S_\ell\), \(\ell\ge1\), so evaluation gives a separator
for the deleted \(S_j\), zero on all other predecessors.
For \(P_5\), the first old recipient, all six interior scalar
phases can instead be separated by adding the size-eight and
size-nine bushes. Their residual polynomials vanish at the
same three clocks by the genuine small-child inputs, and
have degrees seven and eight, adding independent highest
terms. This gives \(X(X-1)(2X-1)\mathbb R[X]_{\le5}\).
Taking a unary parent of a separator shows a changed original
survivor profile by size eight in the first two cases and
by size ten in the last. Thus simple output silence is
insufficient even though it can be forced exactly.

## Ambient derivative check and replay

The Jacobian program differentiates the actual rooted recursion
with respect to every strict entry and every output weight.
For \(u=A\Phi_t\) the rule is
\(\dot u=A\dot\Phi_t+\dot A\Phi_t\), and the componentwise
root products use the product rule without dividing by
stage values. All 7,813 trees are generated by independent
leaf graft enumeration. At each good place the rank ladder
through the twelve orders is
\(1,2,4,8,15,26,42,66,97,134,174,214\).
The same selected exact minor has units at both signs
at each prime. This yields a characteristic-zero rank
**lower** bound of 214 only. The twelve independent tangent
vectors above supply the other inequality. No exact rank 214,
17 characteristic-zero null vectors, or nonlinear integration
of the entire tangent space is inferred from the modular ladder.

Generate the original two archival inputs with
\[
\texttt{python3 -B ../erk12-twenty-one-real/build21.py --emit LITERAL --trace TRACE}
\]
using absolute paths (under Python 3). Run
\(\texttt{./replay.sh LITERAL TRACE}\) and
\(\texttt{sha256sum -c MANIFEST.sha256}\) in this packet.
The checkers pin the uncompressed original bytes, check the
irreducible base factor, signed place determinants and the
outward-oriented real guards, reconstruct the rational head,
check the affine causal matrix and true old tangent space,
and differentiate the true rooted recursion. Dependencies:
Python 3, python-flint, SymPy, NumPy. No Lean build or
standalone new upper endpoint is claimed.
