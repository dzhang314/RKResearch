# No proper grade-(5,5) contact at word order fourteen

**Claim.** In a DIRK tableau of word order at least fourteen,
there is no one-site contact between an anchored forward
grade-five column and an anchored reflected grade-five column
at a zero primitive diagonal with clock \(\mu\ne0,1\).
The proof uses no width, clock multiplicity, or output-weight restriction.
It works over any field in which \(14!\ne0\).
A contact means the forward column starts and the opposite
one ends at that site, with both entries nonzero. Anchored
means the two scalar models vanish at zero in their own variables.

### The Jacobi constraint

Use the [finite-grade pairing lemma](DIRK-MATCHED-FINITE-BANK.md).
The paid advance budget is three, so the fixed-shift test requires
at least four occupied exponents on either side. The two independent
opposite grade-six advances, centered clock and primitive, annihilate
the forward two-step descendant space. Its dimension is at least
five and its paired rank against \(y\mathcal P_5\) is at most four.

If the forward model had degree at most four, its descendants
would lie in \(x\mathcal P_5\), where that pairing is nonsingular,
a contradiction. Its degree is therefore five. The pairing on
\(x\mathcal P_6\) against \(y\mathcal P_5\) has just one kernel mode,
the
[Jacobi model](DIRK-MATCHED-FINITE-BANK.md#when-the-top-jacobi-model-is-in-the-five-dimensional-span)
\(xD_6(x)\). The dimension counts force the descendant space to
have dimension five and to contain that mode. It annihilates
the opposite anchored model by definition. The conditional
Jacobi obstruction now rules out the proper contact, over the
same fields: every denominator of the computation is paid
by \(14!\).

Zero- and unit-clock contacts are not excluded. This is a written
proof, not a Lean certificate.

[Earlier expanded proof](https://github.com/dzhang314/RKResearch/blob/a388820377edfa682b4bf456f7271a7d6ae33bac/ai-generated/research/DIRK14-NO-PROPER-FIVE-FIVE-CONTACT.md).

## A consequence at width twenty

**Result.** A real width-twenty DIRK tableau of order fourteen with
exactly five zero diagonals must have a *nonliteral* zero-diagonal
stage at clock 0 or 1. In particular five zero diagonals are
impossible when both endpoint clocks are singleton among all
twenty physical stages. No assumption on weights, the forward
cubic, live multiplicity, or the location of the two early gains
is needed. This is a necessary condition, not a larger
unrestricted stage bound.

Use the [two exact borders and low-grade kernels](DIRK-EVEN-TIGHT-BORDERS.md): the literal endpoints have clocks 0,1
and zero diagonal; \(b_{20}\ne0\); \(F_3^\pm,F_6^\pm,F_7^\pm\)
have dimensions \(1,5,7\). The three possible early placements
A, B, C have \((f_4,f_5)=(3,4),(2,4),(2,3)\), respectively,
by strict early growth. For \(j\le6\),
\(\dim E_j^\pm=j+1+f_j^\pm\). Write \(L=CA-AC-A^2\).
Use the anchored right/left grade-\(j\) kernel pivot sets
\(P_j^\pm\) from that note: they are nested subsets of the
interior zero diagonals. The anchor removes exactly one
dimension from the kernel because \(L\mathbf1=0\) and
\(L^{\mathsf T}\mathbf b=0\), with nonzero anchor reads.
The remote endpoint axes are excluded from \(E_6^\pm\).
The budget \(LE_j^+\subset F_{j+2}^+\) and its transpose give
\[
                     |P_3^\pm|\ge4-f_5^\pm,\qquad
                     |P_5^\pm|\ge f_5^\pm-2.
\]
Assume for contradiction that all three interior zero
diagonals \(r_1<r_2<r_3\) have proper clocks, different from
0 and 1.

Two prior contact tests are used. The
[top paid shift moment](DIRK-MATCHED-FINITE-BANK.md#a-reusable-finite-bank)
forbids a proper match if the number of occupied low exponents is
at most \(13-j-k\); in particular it forbids
\((3,5),(3,6),(3,7),(4,5)\). The specialization above excludes
proper \((5,5)\).
For disjoint supports use the [disjoint constraint and localized pure test](DIRK14-TEN-CLOCK-BB.md): a nonpure
grade-three column and an opposite grade-five column
cannot have disjoint supports, whether the latter's model
is nonzero (the disjoint clock/primitive reads) or zero
(the localized five-input test). These tests only use
the actual spans and support, not the clock inventory of
that file's later sections.

In a C direction the grade-three pivot model is nonzero.
Indeed, take the first stage in the relevant orientation whose clock mark
of the starting vector is nonzero. The starting vector is \(\mathbf1\)
forward or \(\mathbf b\) reflected. The second primitive identity makes
the diagonal entry there one-half the nonzero clock in that orientation.
The third primitive discrepancy is nonzero there, with
normalized value \(x^3/6\), so its pure line is not in the
commutator kernel. Thus every \(P_5\) pivot in the opposing
orientation is strictly on the other side of this C direction's
grade-three pivot; a disjoint order or a match would violate
the preceding tests. In particular, for a reverse grade-three
pivot \(b\) every forward \(P_5^+\) position precedes \(b\), and
for a forward grade-three pivot \(a\) every reverse \(P_5^-\)
position follows \(a\).

### The true interior pivot calculation

Remove the literal endpoints from the commutator system.
In the right anchored system the first coordinate is fixed
zero, the last coordinate is free because \(L e_{20}=0\),
and the last equation follows from \(b^{\mathsf T}L=0\) and
\(b_{20}\ne0\). In the left anchored system the last coordinate
is fixed zero, the first is free because the first row of
\(L\) is zero, and the first equation follows from
\(L\mathbf1=0\).

In the interior matrix let \(Z=\{r_1,r_2,r_3\}\) and let \(D\)
be the other indices. Triangular substitution eliminates
the \(D\)-coordinates, with the common Schur complement
\[
                 K=L_{ZZ}-L_{ZD}L_{DD}^{-1}L_{DZ}.
\]
Here \(L_{DD}\) is invertible lower triangular because
\(L_{ii}=-a_{ii}^2\). The product term can connect a column
\(r_j\) to a row \(r_i\) only through indices
\(r_j<d'\le d<r_i\), so \(K\) is strictly lower triangular.
A substituted right coordinate only reads earlier zero
positions, and a substituted left coordinate only later
ones. Thus the right first and left last true interior
pivots are exactly those of \(\ker K,\ker K^{\mathsf T}\).

In particular \(r_3\) is always a true right pivot. At rank
two the two consecutive subdiagonal entries are nonzero;
the only right pivot is \(r_3\), the only left pivot \(r_1\).
At rank one write \(K=uv^{\mathsf T}\). Every column label of
nonzero \(v\) precedes every row label of nonzero \(u\).
The omitted right pivot is the latest nonzero \(v\)-label
(by the equation \(v^{\mathsf T}w=0\)); the omitted left pivot
is the earliest nonzero \(u\)-label. Hence the omitted right
pivot strictly precedes the omitted left pivot.

For visibility, if \(LE_5^+=F_7^+\), every anchored true
opposite pivot can be realized in \(E_6^-\) by the swapped
seam \((F_7^+)^\perp=E_6^-\oplus\mathbb R e_1\): subtract
its remote \(e_1\)-axis, without changing its last support.
Mirror in the other orientation. If \(L^{\mathsf T}E_4^-=F_6^-\),
every true right kernel column already lies in
\(E_7^+=(F_6^-)^\perp\); again mirror if needed.

### The placement count

* **Both \(f_5=4\).** Both grade-five pivot sets have at least
  two of the three interior sites. They meet, a forbidden
  proper \((5,5)\) contact. This includes A/B, B/A, B/B;
  there is also the older independent A/A count.
* **One C and one A or B.** Orient so C is reverse and choose
  its grade-three pivot \(b\). The forward fifth set has at
  least two positions before \(b\), so \(b=r_3\) and the
  forward fifth set contains \(r_1,r_2\). The true right set
  also contains \(r_3\), so \(K=0\). Any additional reverse
  grade-four pivot would meet a forward grade-five pivot at
  a proper \((4,5)\) contact. Thus the reverse fourth set is
  the singleton \(b\). Its unanchored kernel dimension is
  two, while \(E_4^-\) has dimension seven, so
  \(L^{\mathsf T}E_4^-=F_6^-\). The true right pivot \(r_3\)
  is now in grade seven and meets reverse grade three
  there: forbidden proper \((3,7)\).
* **C/C.** Choose forward and reverse grade-three pivots
  \(a,b\). The prior disjoint/matched tests give \(a<b\),
  with all forward fifth pivots before \(b\) and all reverse
  fifth pivots after \(a\). The fifth sets are disjoint by
  the proper \((5,5)\) result, so one is a singleton; orient
  so it is the forward one. Since \(E_5^+\) has dimension
  nine and its unanchored kernel dimension is two,
  \(LE_5^+=F_7^+\). Thus \(a\) cannot be a true left pivot:
  its grade-six visibility would give a proper \((3,6)\)
  contact. Rank zero of \(K\) is therefore impossible.
  Rank two would have only right \(r_3\), only left \(r_1\),
  contradicting \(a<b\). At rank one the omitted left pivot
  is \(a\), and the omitted right one is strictly earlier.
  Together with \(a<b\) this forces \(a=r_2,\ b=r_3\). The
  reverse fifth set is therefore the singleton \(r_3\),
  since every reverse fifth pivot follows \(a\).
  Now \(L^{\mathsf T}E_5^-=F_7^-\); the true right pivot \(r_3\)
  is visible in forward grade six and meets reverse grade
  three at \(b=r_3\), again forbidden.

The same proof uses only the word pairing, early ranks and
written contact exclusions; its real statement avoids needing
a separate transfer check for the inherited localized test.
It does not require the endpoint-clock pivot itself to be live.
This extension is independently audited in writing, not Lean-certified.


## Both cyclic fifths force six zero diagonals in the all-live DIRK14 case

**Written result.** A real ordinary order-fourteen, twenty-stage DIRK tableau with all twenty individual output weights nonzero and both actual word-pure fifth ranks equal to three has at least **six zero diagonal entries**. In particular this holds in either native branch of 5bfe09318: exactly four cubic support labels, or at most nine abscissae with a genuine nonzero weighted sixth pool and at least three cubic labels. The [Lean applications](../lean/RKCert/ReviewedNative/DIRKAutomaticFifthRank14.lean) pay the cyclic ranks and ordinary order of the normalized reflected tableau in those branches. The pivot and contact proof below is written only. It does not rule out width twenty, require a repeated endpoint clock, or constrain repetition of the nonzero diagonal values.

### Both grade-three square contacts, without a proper-clock assumption

Work in original physical coordinates with \(B=\operatorname{diag}(b)\), \(L=CA-AC-A^2\), and the \(E_j^{\pm},F_j^{\pm},P_j^{\pm}\) of [the tight borders](DIRK-EVEN-TIGHT-BORDERS.md). Opposite spaces here are unnormalized. The written [rooted square contact lemma](DIRK-EVEN-TIGHT-BORDERS.md#ordinary-rooted-order-five-zeros-in-every-admissible-characteristic) forbids a right grade-\(j\), left grade-\(k\) match when \(2j+k\le13\), including endpoint clocks. Its compensated column \(u^{\odot2}-2A(G'(C)u)\) has zero scalar model; at the actual zero diagonal only the square contributes on the contact. In the two native branches apply the same lemma in the ordinary reflected tableau for the reverse grade-three contact: reversal and the nonzero diagonal weight maps preserve supports and zero primitive diagonals, and the double weighted reflection recovers the original tableau.

In fact the only reverse square needed is at grade three, and the weaker input is available for every all-live tableau here. The genuine original \(3+10\) pairing and \(F_3^-=(E_{10}^+)^\perp\) give \(BF_3^+=F_3^-\) since both pure ranks are one and \(B\) is invertible. After applying \(B^{-1}\), the two grade-three word spaces agree: their scalar parts are polynomial evaluations and \(Y=I-C\). The scalar models of a common column agree in the same variable by pairing both representations with the original clock powers \(0,\ldots,3\) and using the invertible degree-three moment Gram. Thus a normalized reverse grade-three column \(v\) with model \(H(Y)\) is an original rooted grade-three column with model \(H(1-X)\). Its square is genuine original rooted grade six. The column \(2N(H'(Y)v)\), \(N=B^{-1}A^{\mathsf T}B\), is genuine reflected word through grade six with the same model by \(2J(H'H)=H^2\) and the anchor \(H(0)=0\). Test the terms separately against an original column of grade at most seven by the original–original and original–opposite-word pairings. Their scalar pairings cancel. At contact \(r\), \(v\) ends there and the original tester starts there. The primitive term vanishes on the tester's support by upper triangularity and \(N_{rr}=0\). The remaining product \(b_r u_r v_r^2\) is nonzero. This pays the same reverse contact veto without full reflected ordinary order.

### Three interior zero diagonals are not enough

The existing ordinary five-zero bound leaves exactly five as the only smaller possibility, with the two literal endpoints and three interior zero diagonals \(r_1<r_2<r_3\). We are in placement C/C of the [written pivot calculation](#a-consequence-at-width-twenty): both fourth ranks are two, both fifth ranks three. Take a forward and reflected grade-three pivot \(a,b\). Their scalar models are nonzero by the actual leading-clock argument. The [disjoint nonpure/pure tests](DIRK14-TEN-CLOCK-BB.md#2-three-facts-about-matched-pivots) and the two grade-three contact vetoes give \(a<b\), with every \(P_5^+\) pivot strictly before \(b\) and every \(P_5^-\) pivot strictly after \(a\). No endpoint-clock assumption enters these orderings.

Use the same interior Schur complement \(K\) on \(r_1,r_2,r_3\). Its true pivots are those of the full anchored commutator kernels, before a word grade cutoff. In particular \(r_3\) is always a true right pivot, and at rank one the omitted right pivot strictly precedes the omitted left pivot.

* If a fifth pivot set is a singleton, take it on the right for this step, using only the symmetric word seams and the two grade-three square vetoes. Its sole pivot is \(a\). The anchored kernel has dimension one, so \(\dim E_5^+=9\) gives \(LE_5^+=F_7^+\). A true left pivot at \(a\) would be visible in \(E_6^-\) by the swapped seventh seam, subtracting the remote \(e_1\) without changing its last read. The rooted \((3,6)\) veto excludes it. Thus \(K\) has positive rank. There are at least two true right pivots, \(a\) and \(r_3\), so the rank is one. The omitted left pivot is \(a\), the omitted right pivot is earlier, and \(a<b\); hence \(a=r_2,b=r_3\). Every left fifth pivot follows \(a\), so the left fifth set is a singleton as well. Now \(L^{\mathsf T}E_5^-=F_7^-\) makes the true right pivot \(r_3\) visible in \(E_6^+\) by the other swapped seam, meeting the left grade-three pivot \(b\) in the forbidden reverse square contact.
* Otherwise both fifth sets contain at least two positions. The strict orderings force \(a=r_1,b=r_3\) and the sets \(\{r_1,r_2\},\{r_2,r_3\}\). No \((5,5)\) exclusion is used. With the two right fifth pivots and the always-true right pivot \(r_3\), \(K=0\), so \(r_1\) is a true left pivot. Use the original forward orientation for this step. The shared \(r_2\) cannot lie in \(P_4^+\), because its left fifth would meet the right fourth in a rooted \((4,5)\) contact. Thus \(P_4^+=\{r_1\}\). Since \(\dim E_4^+=7\) and the unanchored kernel has dimension two, \(LE_4^+=F_6^+\). Every true left kernel vector lies in \((F_6^+)^\perp=E_7^-\). Its pivot \(r_1\) therefore meets the actual right grade-three pivot in a rooted \((3,7)\) contact, again impossible.

Both cases are contradictions, including when the middle interior zero-diagonal stage is at a numerical endpoint. There is no new arithmetic or Lean pivot certificate.


## Exactly six zero diagonals need a cubic-clean interior stage

**Written result.** Suppose a real ordinary order-fourteen DIRK tableau of width twenty is all-live, both actual word-pure fifths have rank three, and the original cubic \(d=\Delta X^2\) is nonzero at three or more numerical labels. If exactly six primitive diagonals vanish, at least one of their four nonliteral stages has \(d_r=0\). In particular the [nine-clock cubic-square-pool-leak carrier](DIRK14-NINE-ABSCISSAE-CUBIC-SQUARE-POOL.md), with both cyclic fifths and all nonliteral cubic reads nonzero, needs **at least seven zero diagonals**. This is not an exclusion of width twenty. The [native reflection applications](../lean/RKCert/ReviewedNative/DIRKAutomaticFifthRank14.lean) pay the two cyclic ranks in their stated cases; the contact and pivot argument below is written only.

### The contact mark and the true pivot sets

If a right grade-\(j\) column \(u\) and left grade-\(k\) word \(\lambda\) meet at a single actual pivot \(r\) and \(j+k+3\le13\), pair the original rooted pure \(d\odot u\) with \(\lambda\). The payoff is zero by the true rooted–opposite-word pairing and equals \(d_r u_r\lambda_r\) by support. Hence \(d_r=0\). This includes endpoint clocks and uses no reflected rooted product. Also, \(Bd\) is a nonzero generator of the actual opposite \(F_3^-\), by the original \(3+10\) seam and invertible \(B=\operatorname{diag}(b)\). In original coordinates the **normalized** reflected cubic is therefore a nonzero multiple of \(d\), not of \(Bd\). Its fourth is \(d\mathcal P_1(C)\), like the original fourth, since the two clocks are complementary, \(f_4^\pm=2\), and \(d,Cd\) are independent.

Write \(r_1<r_2<r_3<r_4\) for the nonliteral zero diagonals, and assume all four cubic reads are nonzero. Use the [written six-zero lower bound](#both-cyclic-fifths-force-six-zero-diagonals-in-the-all-live-dirk14-case) for the same anchored pivot sets \(P_j^\pm\), and the same strictly lower triangular interior Schur complement \(K\). Its full right and left pivot sets \(T^\pm\) have size \(4-\operatorname{rank}K\); \(r_4\in T^+\), \(r_1\in T^-\); at rank one its omitted right pivot precedes its omitted left pivot. For true grade-three pivots \(a,b\), respectively right and left, \(P_5^+<b\) and \(P_5^->a\) by the written disjoint and contact tests. Both grade-three square vetoes apply to any opposite grade at most seven, with no clock condition. A singleton \(P_5\) fills its \(F_7\) by the commutator image of \(E_5\), making every true opposite interior pivot visible at grade six by the swapped seam. If \(P_5\) has size two, that image has codimension one in \(F_7\), losing at most one true opposite interior pivot at grade six. In each use the remote axis is removed without changing the interior pivot.

### The singleton fifth cases

With both fifth sets singletons, \(a\notin T^-\), \(b\notin T^+\) by the opposite sixth visibility and square vetoes. Rank zero is impossible, rank one would require the omitted right pivot \(b\) to precede the omitted left \(a\), and \(a<b\) with \(r_4\in T^+,r_1\in T^-\) leaves rank two with \(a=r_2,b=r_3\). The extreme true pivots \(r_4,r_1\) are genuine sixth columns, each disjoint from the other side's grade-three pivot. The localized pure test makes both sixth models nonzero.

Here the disjoint grade-\((3,6)\) scalar bank forces a monomial \(X^m\), \(1\le m\le3\), on the grade-three side. Indeed, fixed shifts through length four with a clock-only row separate six moment indices for nonadjacent two-term support. Adjacent two-term support gives five from shifts one through four and a sixth from shift zero. Three terms give indices 3 through 7 from shifts two through four and index 2 from shift one. Six such indices contradict the opposite anchored sixth's nonzero moment numerator of degree at most five. Thus the opposite sixth model, in the monomial's variable, is proportional to \((1-X)Q_m(X)\) with \(Q_m\) monic degree five orthogonal under \(X^m(1-X)\). The two extreme sixth columns are disjoint, but their scalar pairing is proportional to \(I_{mn}=\int_0^1 X(1-X)Q_m(X)Q_n(1-X)\,dX\ne0\). To see this, apply Rodrigues to \(Q_m\) and integrate by parts five times; all boundary terms vanish. The sign for \(m=1\) is from the fifth derivative of \(Q_n(1-X)\), namely \(-5!\); for \(m=2\) it is from \(-5!Q_n(1)X^{-6}\). For \(m=3\) it is the sign of \(-6+(2/9)Q'_n(1)/Q_n(1)\), which is negative since the Rodrigues endpoint expansion gives \(Q'_n(1)/Q_n(1)=5(n+7)/2\) and \(Q_n(1)>0\). This is an arithmetic-free disjoint-bank obstruction.

With exactly one singleton fifth set take it on the right. Its sole pivot \(a\) is missing from \(T^-\) by opposite sixth visibility and the square veto. The left fifth set has at least two pivots after \(a\), and \(r_1\) is an additional true left pivot, so \(K\) has rank one. The omitted right pivot is before \(a\), forcing \(a=r_2\) and \(P_5^-=\{r_3,r_4\}\). Both are true right pivots, so the left fourth set cannot be singleton: its commutator image would fill \(F_6^-\), exposing the left grade-three pivot at right grade seven. Hence \(P_4^-=\{r_3,r_4\}\). At least two of the three true right pivots are visible in \(E_6^+\) because the left fifth commutator image has codimension one. At least one is \(r_3\) or \(r_4\); its \((6,4)\) contact contradicts the cubic mark. The scalar example for the unmarked tests at the endpoint \(r_3\) only survived before that mark: its grade-\((6,4)\) square would cost fourteen, whereas the linear cubic mark costs thirteen.

### Neither fifth set is singleton

The two fifth sets partition the four positions by the \((5,5)\) mark. In particular \(r_1\in P_5^+\), \(r_4\in P_5^-\), and \(|T^+|,|T^-|\ge3\), so \(\operatorname{rank}K\le1\).

* At rank zero at least three true left pivots are visible through grade six by the codimension-one argument. A two-element \(P_4^+\) necessarily meets these in a forbidden \((4,6)\) cubic mark. A singleton \(P_4^+\) instead fills \(F_6^+\) by the commutator and makes the true left pivot at \(a\) visible through grade seven, forbidden.
* At rank one the omitted right pivot is the middle member of \(P_5^-\), and the omitted left pivot the middle member of \(P_5^+\). Their ordering forces \(P_5^+=\{r_1,r_3\}\), \(P_5^-=\{r_2,r_4\}\), \(a=r_1\), \(b=r_4\). Neither fourth set can be singleton: the corresponding sixth saturation would expose its own grade-three pivot as a true opposite grade-seven pivot. Thus \(P_4^\pm=P_5^\pm\). The right fourth starting at \(r_3\) and the left fourth ending at \(r_2\) are disjoint. The [disjoint and localized pure tests](DIRK14-TEN-CLOCK-BB.md#2-three-facts-about-matched-pivots) force both pure. The right \(d\)-affine fourth vanishes before \(r_3\), so all cubic-active sites there share its one root \(c_{r_2}\). The normalized left \(d\)-affine fourth vanishes after \(r_2\), so all cubic-active sites there share its one root \(c_{r_3}\). The two cuts cover every row, leaving at most two global cubic labels, a contradiction.

Thus an interior zero diagonal must be cubic-clean. No new exact replay or Lean pivot certificate is asserted.
