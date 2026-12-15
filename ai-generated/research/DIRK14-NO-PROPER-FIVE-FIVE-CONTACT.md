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
