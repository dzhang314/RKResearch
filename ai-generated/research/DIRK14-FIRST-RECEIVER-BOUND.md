# A single zero weight must be used by stage thirteen

**Independently audited written proof.** In a real ordinary rooted-order-fourteen, twenty-stage
lower triangular Runge–Kutta tableau with exactly one zero output weight
\(b_j\), the first later row \(h\) with \(a_{hj}\ne0\) exists and
\[
                         j<h\le13 .
\]
No placement, diagonal-count, distinct-clock, sign, or cubic-silence
condition is imposed. The proof uses neither a matched pivot nor a
commutator. In particular it applies also to nonproper or unmatched
interior zero-diagonal configurations. It is not an exclusion of width
twenty. With a silent cubic the known stage-two normalization gives
the sharper first receiver three; this result targets the other masks
with one dead stage.

## Low-order replacement

Use the [tight-border results](DIRK-EVEN-TIGHT-BORDERS.md), with
grade equal to tree size minus one. In particular \(E_{11}^-\) is
full, \((F_6^-)^\perp=E_7^+\), the full rooted and word forward
spaces agree at grades six and seven, and the two primitive identities
are exact on both sides. A zero column below row \(j\) allows deletion
immediately, contrary to the twenty-stage word floor. The one-dead
weight-mask lemma gives \(e_j\perp E_6^-\): either \(e_j\in F_6^+\)
and this follows by pairing through grade seven, or
\(BF_6^+=F_6^-\) by injectivity and the equal ranks. Here
\(B=\operatorname{diag}b\); reflected polynomial columns have a
factor \(b_j\) at \(j\).

There must be \(U\in E_6^+\) with
\[
            U_i=\delta_{ij}\qquad(1\le i\le h).
\]
Indeed, otherwise there is an interpolation vector \(r\) supported
on \(i\le h,\ i\ne j\) with \(v=r-e_j\) killing \(E_6^+\).
Change \(A\) to \(A+(Ae_j)v^T\). Its clocks are unchanged,
column \(j\) becomes zero, and only the discarded row \(j\) can
gain above-diagonal entries: all other changed rows have index at
least \(h\). This edit preserves full rooted order, as follows.

Any original whole-subtree-hole output row with at most six vertices
outside the hole belongs to \(E_6^-\). Its scalar model acts by
integration against a polynomial of degree at most six: descend the
path to the hole, multiply by the other branch models, then integrate
backward along each edge. Pairing with every word profile through
grade seven agrees with this model by grafting (at most
\(6+7+1=14\) vertices). Subtracting the matching reflected
polynomial column leaves a member of
\((E_7^+)^\perp=F_6^-\). This proves the needed containment only.

Expand every rooted output multilinearly in its edge matrices, marking
the changed factors. A bottommost mark vanishes if its child subtree
has at most seven vertices, since \(v\) kills all rooted profiles
through grade six. Two incomparable bottommost marks would need two
disjoint child subtrees of at least eight vertices. Thus in a possibly
nonzero term all marks lie on one chain. At the topmost mark the
original exterior, including the edge \(A\) acting on \(e_j\), is a
whole-subtree-hole row of grade at most \(14-8=6\). It kills \(e_j\).
So every changed term vanishes and cropping \(j\) contradicts the
word floor. This proves the assertion about \(U\) by row duality.

## The last possible seven-site suffix

The restriction of \(E_k^-\) to any suffix of size \(n\) has
rank at least \(\min(k+1,n)\): reverse advances preserve that
restriction, so a plateau would be permanent, but \(E_{11}^-\)
is full. The nonzero column
\[
          z=Ae_j-a_{jj}e_j
\]
starts at \(h\) and annihilates \(E_5^-\) since \(A^TE_5^-
\subset E_6^-\). Therefore \(h\le14\). If \(h=14\), the
suffix \(S=14{:}20\) has size seven and its reflected fifth
rank is exactly six. Hence its reflected third rank is exactly
four. All stages on \(S\) are live.

Write \(I=15{:}20\), \(w=U-e_j\), and \(G\) for the scalar
model of \(U\), of degree at most six. Then
\[
     w,\ Cw,\ e_{20}\in E_7^+\text{ supported on } I,
      \qquad AU-a_{jj}e_j\in E_7^+\text{ starting at }14 .
\]
Indeed \(e_j\perp F_6^-\) gives \(e_j\in E_7^+\), and
\(Cw=CU-c_j e_j\), not an unpaid clock advance of a grade-seven
profile. The terminal axis belongs to \(E_7^+\) by the tight seam.

Here \(G\ne0\). Otherwise \(U\in F_6^+\) would annihilate
\(E_7^-\); subtract \(e_j\) to see that \(w\) annihilates
\(E_6^-\) and hence is zero by fullness on \(I\). Then
\(e_j=U\in F_6^+\), forcing \(z\perp E_6^-\), impossible on
\(S\). Moreover \(w\) is independent of \(e_{20}\):
for every \(P\in\mathcal P_7\),
\[
              \int_0^1 G P=\sum_{i\in I} b_i w_i P(c_i),
\]
by the paid pairing and \(b_j=0\). A functional supported only at
clock one is impossible by taking \(P=(1-x)G\). In particular
this step does not assume \(j>1\) or that \(e_j\) has zero model.

On each of \(I,S\), the restricted \(F_6^-\) has rank at least
four. Otherwise a plateau occurs from grades two through six. Its
space is invariant under both reflected operators and contains the
second and third primitive discrepancies. In the same-clock causal
quotient, the first nonzero clock times the seed would require the
same diagonal to equal both half and one third of that clock. Hence
the clock times the seed belongs to the plateau. The first primitive
identity then puts the whole generated space in the seed plus this
plateau, contrary to fullness. For the quotient, eliminate earliest
independent rows separately on each clock fiber in reverse order;
the quotient clock stays diagonal and the primitive lower triangular.
If a plateau occurs already at grade two, all later pure spaces need
not equal it; use instead that the actual third discrepancy belongs
to grade three, contained in any plateau beginning at grade two or
later.

Thus \(\dim (F_6^-|_I)^\perp\le2\), forcing
\(Cw=\alpha w+\beta e_{20}\). The three independent supported
columns \(w,e_{20},AU-a_{jj}e_j\) similarly force
\(\dim F_6^-|_S=4\). The same plateau argument excludes any
vanishing gain through six on \(S\), so its pure ranks at grades
three through six are \(1,2,3,4\).

All nonterminal nonzero entries of \(w\) have clock \(\alpha\).
The integral test above implies \(\alpha\ne1\) and
\(m=\sum_{c_i=\alpha,\ i\in I} b_i w_i\ne0\). For every
\(P\in\mathcal P_6\), integrate by parts, using the degree-seven
test with \(x\mapsto\int_x^1 P(t)\,dt\), to obtain
\[
  \sum_{i\in S} b_i (AU)_i P(c_i)
      =\int_0^1 (JG) P=m\int_\alpha^1 P ,
      \qquad JG(x)=\int_0^x G(t)\,dt .
\]
The only earlier possible entry of \(AU\) is at the dead row.
This quadrature needs at least five distinct labels on \(S\):
both endpoints \(\alpha,1\) are present, so with at most two
other labels the product of \((x-\alpha)(1-x)\) and the squared
nodal product on those other labels is a degree-at-most-six
contradiction. This holds also for \(\alpha>1\) or \(\alpha<0\).

## The restricted cubic cannot fit

On \(S\) put \(y=1-c\), reverse the stage order, and normalize
each reflected entry by its nonzero weight; the primitive is
\(N=B_S^{-1}(A_{SS})^T B_S\) in the corresponding order.
The normalized cubic \(d=Ny^2-y^3/3\) is nonzero by the ranks.
Since the reflected third total rank is four and at least five
labels occur, \(d=P(y)\) for a nonzero polynomial \(P\) of
degree at most three, with \(P(0)=0\) by the literal terminal.
At least two labels have \(P\ne0\), so \(d,yd\) span the
two-dimensional normalized fourth pure space. Both \(Nd\)
and \(Nd-(JP)(y)\) belong to it, by advance and by the scalar
primitive discrepancy, respectively. Hence
\[
                    JP=(a+b y)P
\]
on at least five labels, therefore identically in degree at most
four. The lowest term forces \(a=0\), and the primitive ratios
\(1/(k+1)\) are distinct, so \(P\) is a monomial. But
\(w\perp F_6^-\) now implies \(0=mP(1-\alpha)\), impossible.

The denominator-sensitive steps are only the stated field-level
seam results, live normalizations on \(S\), the two low primitive
ratios, and scalar integrals of degrees at most thirteen. The
real sign tests are applied to actual integrals, never to individual
weights. The tap vector \(z\) was not assumed to vanish
on repeated labels, and in fact its first component on \(S\) is
essential. No equality between all reflected words and all rooted
contexts is asserted.

The [exact arithmetic replay](dirk14-first-receiver-index.py) checks the
size and support bookkeeping, the integration identities, and a tapped
order-four example. It does not certify the general theorem in Lean.
