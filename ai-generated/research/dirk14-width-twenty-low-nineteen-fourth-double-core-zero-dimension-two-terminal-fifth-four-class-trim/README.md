# Dimension-two reflected zero: the actual terminal class and its fifth-four trims

**Scope.** Take a real ordinary lower triangular twenty-stage Runge–Kutta
tableau of order fourteen, with original ranks
\[
 (e_6,\ldots,e_{12})=(12,14,15,16,18,19,20),\qquad \dim U=3,
\]
where grade is rooted size minus one, \(M_j=\operatorname{Ann} E_{13-j}\),
\(K=M_3\), \(U\) is the maximal clock-invariant part of \(M_4\),
and \(U_0\) is its component at reflected clock zero. Assume
\(\dim U_0\ge2\). Then the literal last forward row \(s\) has
\(c_s=1\), \(\dim U_0=2\), and every generator \(q\ne0\) of the
true \(M_2\) is supported on that clock and satisfies \(q_s\ne0\).

If in addition \(f_5=4\), the physical support of \(U_0\) must be
two disjoint pairs of raws agreeing through \(E_9\).
The terminal pair \(T=\{r,s\}\) is different from the pair
\(B=\{o,p\}\) containing the first retained scalar-live reflected
zero \(o\). In forward order \(o<p<r<s\), with no separate
clock-one row before \(p\). The terminal pair has zero ordinary
weight pool and nonzero common cubic defect, whereas \(B\) has
nonzero ordinary weight pool and zero cubic. The line \(q\)
is nonzero on both pairs. All other dimension-two fifth-four
cases are excluded below. This is a necessary configuration, not
its exclusion. The fifth-three dimension-two case is covered
only by the first paragraph.

## 1. Original terminal and generator

Use \(Y=I-C\), the reversed-transpose operator \(N\), reversed
weights \(v\), and the genuine earliest-pivot reduction \(\pi\),
zero insertion \(E\), and omission \(Q=I-E\pi\). Write
\(X=Y|_{\rm retained}\), \(\beta=\pi v\), \(h=\pi\xi\), and
\(N'=\pi NE\). The
[nonterminal theorem](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-dimension-nonterminal/README.md)
excludes \(\dim U_0\ge2\) when \(c_s\ne1\) at exactly these
ranks. The
[buried slope](../dirk14-width-twenty-low-nineteen-fourth-double-rank-three-buried-weight/README.md)
gives \(K\subset U\), the bands \(M_{4+j}=U+\xi\mathcal P_j(Y)\)
for \(0\le j\le2\), and a linear form \(L\) on \(U\) with
kernel \(K\), for which
\[
      L\bigl(Q(vP_0(Y))\bigr)\ne0,\qquad P_0=x(x-a)(x-b).
\]
Here \(a,b\) are the genuine first two distinct nonzero
retained scalar labels. Since \(Q\) commutes with the clock
and \(P_0(0)=0\), dimension three at zero is impossible.
Thus \(U=U_0\oplus U_\sigma\) with one proper local line
\(U_\sigma\), \(\sigma\notin\{0,a,b\}\), and
\(U_\sigma\not\subset K\). If \(q\) had any component in
\(U_\sigma\), \(Yq\in K\) would span it, a contradiction.
So \(q\in U_0\).

The actual \(b_s\) is nonzero: otherwise the trailing row
and column could simply be deleted, contradicting
[real width nineteen](../dirk14-width-nineteen-original-complete-audit/README.md).
If \(s\) were outside \(\operatorname{supp} U_0\), its
literal first reflected coordinate would be untouched,
with \(\beta_s=v_s\ne0\) at reflected zero. This contradicts
the [first retained zero cut](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-first-retained-cut/README.md).
Consequently \(s\in\operatorname{supp}U_0\), and it is an
actual earliest omitted pivot. The identity \(D_1=0\)
from full \(E_{12}\) gives \(b_s A_{ss}=b_s(1-c_s)=0\),
so the literal entire column \(Ae_s\) is zero.

In forward indices put \(D_j=A^{\mathsf T}Y^{j-1}b-Y^jb/j\).
Apply the
[terminal normalization, §1](../dirk14-width-twenty-terminal-one-cubic-normalization/README.md#1-the-terminal-one-tableau-admits-two-corrections-preserving-original-low-data)
to set \(D_2=0\) without assuming its original value.
The \(D_1\) correction is already trivial. The \(D_2\)
source kills \(E_{11}\), is supported only through the
last actual nonzero entry of \(Yb\), and the two donors
give moments \(0,-1\) against \(b,Yb\). This preserves
each rooted stage vector through grade twelve, full
order through grade thirteen, actual clocks, weights,
\(K,U,q\), and the zero terminal column. The change of
\(N\) has range in \(M_2\subset U\), so it does not
change the projected operator or slope. We work with
this normalized array and still refer to its physical
coordinates.

In this array take \(d=D_3\in K\). At the first raw
weighted proper reflected row \(i\), let \(t=Y_i\ne0\).
All earlier \(v_jY_j\) vanish. The actual \(D_2(i)=0\)
gives \(N_{ii}=t/2\), and
\(d_i=v_i t^3/6\ne0\); hence \(K\cap U_0=\mathbb Rq\).
The physical \(d_s=0\), since \(Ae_s=0\) and \(Y_s=0\).
If \(q_s=0\), all of \(K\) vanishes there. As evaluation
at \(s\) is nonzero on \(U_0\), its kernel on \(U\)
has dimension two and contains \(U_\sigma\), whereas
\(K\) cannot contain \(U_\sigma\). This is the actual
terminal marking implication behind
[the marked companion, §1](../dirk14-width-twenty-low-nineteen-fourth-double-terminal-one-marked-fifth-four-complete/README.md#1-pay-the-actual-mark-rather-than-a-projected-origin),
with the omitted-pivot alternative made explicit.
Thus \(q_s\ne0\); \(d\) spans the terminal-zero part
of \(K\) and \(Nq\in\mathbb Rd\).

## 2. At fifth pure rank four the whole support partitions into true classes

Set \(I=\operatorname{supp}U_0\) in physical coordinates, and
\(\mathcal T=E_5|_I\). The shared bands in
[the fifth-four local trace proof, §1](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-line-fifth-four-complete/README.md#1-the-true-fifth-trace-and-its-maximal-forward-core)
give \(E_5|_I=E_6|_I=\cdots=E_9|_I\). Indeed the true
\(F_5\)-to-\(F_6\) exit is the unit clock exit (an invariant
\(F_5\) violates the two-detector test), and \(E_6=E_5+CE_5\).
The subsequent true clock exits follow from \(E_7=E_6+CE_6\)
and from the backward caps of the \(U+\xi\mathcal P_j\) bands
at the at least four effective head labels. These are the
arguments before the dimension-one local annihilator count
in that proof. In our case \(\operatorname{Ann}_{\mathbb R^I}
\mathcal T=U_0\): extend an annihilator by zero, then it kills
\(E_9\) and its line is clock invariant, hence lies in \(U_0\)
by maximality; the reverse inclusion is immediate.

For \(f\in E_4\), multiplication by \(f|_I\) preserves \(U_0\):
the pairing tests use \(E_4\odot E_5\subset E_9\). By symmetry
it preserves \(\mathcal T\). If \(f_4=3\), the same outgoing
two-detector obstruction forbids invariant \(F_4\) with its
single \(F_5\) gain, so \(F_5=F_4+CF_4\). All scalar
polynomials are constant on \(I\), hence \(\mathcal T=E_4|_I\)
is a unital algebra.

Otherwise \(f_4=2\) by the shared forward cap. Let \(Z\) be the
maximal forward clock-invariant subspace of \(F_6\).
The
[forward-only fifth-four cap, §3](../dirk14-m4-forward-core-at-most-two/README.md#3-if-f5u_fw-the-projected-grade-five-bank)
used in the local trace proof gives \(z=\dim Z\le2\);
it uses true \(A,C\) grades, causal local forward omission,
and exact real scalar moments, not the dimension of \(U_0\).
The symmetric compression and unit clock exit in that same
local trace proof give the actual
\(F_5=Z+w\mathcal P_{3-z}(C)\). Thus \(Z,w,Cw\subset F_5\)
and \(\mathcal T=\operatorname{span}(1,Z|_I,w|_I)\).

The true pairing of \(E_{10}\) against \(U\) has rank one,
since its annihilator inside \(U\) is exactly the rank-two
\(K\). Localize a \(Z\)-profile \(z_0\) at clock one; it
is still in \(Z\subset F_5\) and has the same trace on \(I\).
If its product with any \(f\in E_5\) reads any \(u\in U_0\)
nontrivially, that grade-ten pairing, supported on clock
one, spans the entire rank-one pairing and kills \(U_\sigma\).
This contradicts \(U_\sigma\not\subset K\).
Hence multiplication by each \(Z|_I\) preserves \(\mathcal T\).
Both \(w^{\odot2}\) and \(Cw^{\odot2}\) are grade ten.
If the first reads some \(u\in U_0\) nontrivially, the two
pairings must be identical, by their equality at \(u\).
On the proper \(U_\sigma\) they differ by the nonzero
clock difference from one times the first pairing. It
follows again that all of the rank-one pairing would kill
\(U_\sigma\), impossible. Thus \(w^{\odot2}|_I\in\mathcal T\).
This proves that \(\mathcal T\) is a unital algebra also at
\(f_4=2\).

Partition the full physical \(I\) by equality of evaluations
on \(\mathcal T\). A real linear combination in \(\mathcal T\)
separates these finitely many classes (avoid the finitely
many pairwise hyperplanes); its Lagrange polynomials give
their indicators. Thus \(\mathcal T\) is precisely the
space of constants on each class, and \(U_0\) is precisely
the direct sum of its within-class sum-zero covectors.
A singleton class has zero covector coordinate and cannot
belong to \(I\). Because \(\sum_H(|H|-1)=2\), there is either
one triple or two pairs. The trace equality above ensures
agreement of true \(E_9\) on each class.

## 3. The first retained weighted zero supplies an actual sink combination

By the first retained zero cut, the first retained row \(o\)
with \(X_o=0,\ \beta_o\ne0\) is strictly before the fifth
proper witness and belongs to \(I\). Let \(B\) be its
class. Earliest reflected elimination of the full
within-class difference spaces retains exactly the latest
reflected member of each class and sums the entries there;
it never mixes the two classes. Thus in forward order
\(o=\min B\), and the **actual** selector and its weight are
\(m=\pi^{\mathsf T}e_o=\mathbf1_B\) and
\(B_*:=b^{\mathsf T}m=\sum_{i\in B}b_i=\beta_o\ne0\).

We use the physical preparation in
[the contained-pair proof, §§1–2](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-line-in-third-fifth-four-complete/README.md#1-an-actual-physical-pair-and-its-original-pure-column),
with the \(E_9\) rather than \(E_{10}\) ingress of
[the anchored pair proof](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-pair-same-clock-anchor-complete/README.md).
Here is why it applies to the whole selector, independent of
the size of \(B\) and the second class.

* The two early affine detectors, or the third/fourth
  commutator and primitive before the next witness, give
  \(h_o=0\) and \(N'_{oo}=0\). They use just the original
  no-previous-retained-weighted-zero history and the
  afforded proper labels; their pre-fifth prefix bounds
  apply as stated. In \(N'_{oo}=(\pi Ne_o)_o\), every other
  member of \(B\) is earlier reflected, so cannot read
  column \(o\). Hence \(N'_{oo}=N_{oo}\) literally.
  Since \(m\) kills \(U\) and the head band at \(o\),
  \(m\in E_7\). The \(F_6\)-trace on \(B\) is constant by
  \(E_9\) equality; the genuine \((6,7)\) weighted pairing
  with \(m\) forces it zero since \(B_*\ne0\).
  \(F_7=F_6+CF_6\) gives the same vanishing.
* For each original clock \(\rho\),
  \((\pi Nv_\rho)_o=(N'\beta_\rho)_o\) because omitted
  \(U\)-advances have zero head read at \(o\). At zero
  this is zero by the diagonal and no earlier retained
  weighted zero; at the up to four paid earlier proper
  labels the first positive-power primitive equations
  give the corresponding zero sums by Vandermonde.
  Hence all ordinary clock moments of \(w_0=Am\) vanish.
  To test \(C^kw_0\) against \(M_6\), the \(U\)-part
  advances into the zero head read, and the head part
  uses the original reinserted prefix as in the pair
  proof: affine interpolation at \(a,b\) before the
  third, or the paid scalar/head ratios after it.
  A possible exceptional fourth label is removed by
  subtracting the constant value of the multiplier
  there; the constant head itself advances into the
  zero read. Thus \(C^kw_0\in E_7\) for all \(k\).
  It is supported strictly after \(o\) forward by
  the literal zero diagonal and \(o=\min B\).
  The anchored scalar Gram and unit clock exit give
  \(w_0\in F_6\).
* The scalar model of \(m\) is \(G=xL'_7/56\): it has
  value zero at the literal initial zero and one on
  \(B\); its moments against \((1-x)\mathcal P_5\)
  are zero. The \(F_7\) vanishing at \(B\) just paid
  makes this the same anchored model. In the grade-four
  source sensor for \(f\in E_4\) vanishing strictly
  earlier forward than \(o\), clear
  \(f|_{Y=0}-f_o m\) on the entire zero fibre.
  It kills the clock-local \(U_0\) and the head (no
  zero head on that prefix, \(m\in E_7\)).
  Its ordinary weight sum is zero: the omitted zero
  weights kill \(f\), and the lone retained weight
  there contributes exactly \(B_* f_o\); the subtraction
  removes that. All other scalar moments follow by
  clock support. This gives the actual \(F_6\) clearing
  and has zero \(o\)-entry. The proper-clock clearings
  and the at-most-four-label determinant sensor now
  leave precisely \(\Omega(1)f_o m\), with the same
  \(G\)-model and \((C-1)m=0\). The three actual primitive
  reads \(Af,ACf,AC^2 f\) at \(o\) use the true zero
  diagonal and true \(F_7(o)=0\); the cited sensor
  forces \(f_o=0\). No vector used here is an individual
  weighted axis of the other class.

Consequently there is a physical \(\eta\) supported at or
before \(o\) forward, with \(\eta_o=1\) and
\(\eta^{\mathsf T}E_4=0\). Its read of \(m\) is one.
The pure update \(A'=A-w_0\eta^{\mathsf T}\) is lower
triangular and fixes \(c\) and \(b\); it gives \(A'm=0\).
The
[two-direction grade comparison, §3](../dirk14-width-twenty-low-nineteen-fourth-double-four-label-prefix-zero-sink/README.md#3-the-weaker-source-relation-still-preserves-all-true-ranks)
applies to this actual \(w_0\in F_6\) and source.
Through grade five there is no change; all later
differences lie in the old true \(F_j\) by unary advance
and full product expansion. Then \(F'_6\subset F_6\),
and the unchanged \(f_3=1\) and universal sixth-grade
bound give equality, permitting the same comparison
in reverse. The literal terminal remains weighted
and its column stays zero because \(o<s\), so no move
is needed for this rank recovery. Full order and the
actual \(E_j,F_j\) are unchanged. Since
\(b^{\mathsf T}w_0=(Yb)^{\mathsf T}w_0=0\), the normalized
\(D'_1=D'_2=0\) hold for these **physical** weights and
clocks. In particular \(A'e_s=0\) and \(A'm=0\) now hold
simultaneously.

## 4. Real nineteen-row trims, with no assumption on their higher ranks

If \(B=\{o,s\}\), the two literal columns at \(o,s\)
are zero. Keep the other eighteen rows and append the
weighted average of the two sink rows, with weight
\(B_*\) and zero diagonal. It is lower triangular.
A unary stage factor takes that exact average, and at
most one factor in a product through grade thirteen
can differ on the old pair (first possible grade ten).
Thus all rooted outputs are unchanged, a width-nineteen
contradiction.

For the triple write \(B=\{o,p,s\}\), \(o<p<s\).
Let \(\ell\) be the literal first forward row (\(c_\ell=0\)),
so \(\ell<o\). Define a rank-nineteen coordinate map
\(R\) retaining the exterior coordinates and replacing
the triple by
\[
 y_o=(b_o x_o+b_p x_p+b_s x_s)/B_*,
 \qquad y_p=x_p-x_o+x_\ell .
\]
Give these weights \(B_*,0\), respectively. The second
case uses the same construction when \(B=\{o,p\}\)
and the terminal pair is \(T=\{r,s\}\) disjoint from
\(B\). Keep \(r\) and every other exterior coordinate
except \(s\), and use
\[
 y_o=(b_o x_o+b_p x_p+b_s(x_s-x_r))/B_*,
 \qquad y_p=x_p-x_o+x_\ell .
\]
Give \(y_o,y_p\) weights \(B_*,0\) and give the unchanged
coordinate \(r\) new weight \(b_r+b_s\).
Other exterior weights are unchanged. We use this
cross-pair map only if
\(e_s-e_r\in K\) **or** the two classes have the same
true cubic value.

In both maps the kernel is exactly
\(\mathbb R(e_s-(b_s/B_*)m)\): exterior zero forces
\(x_\ell=0\) and, in the cross case, \(x_r=0\);
\(y_p=0\) forces \(x_p=x_o\), and \(y_o=0\) is the
remaining independent relation. Both \(e_s,m\) are
killed by \(A'\), so \(R A'=\widehat A R\) defines
an operator on the full nineteen coordinates.
In either map \(Rm=e_{y_o}\), so the \(y_o\) column is
zero. Put \(y_p\) at the old \(p\) position, keep the
literal exterior order, and move \(y_o\) to the end.
Every old row before \(p\) read neither \(x_p\) (causality)
nor \(x_o\) (the zero \(m\)-column combination and zero
\(s\)-column). Every later kept row, and each of the
old rows used for \(y_p\), can read \(x_o,x_p\) only
through their difference. That difference is \(y_p-y_\ell\).
No row reads \(x_s\). This pays literal triangularity
including for any position of \(r\), as the only new
row involving \(x_r\) beyond its retained read is the
now-terminal average.

The new clock is \(\hat c=R c\): \(y_o\) is at one,
\(y_p\) is at zero, and other clocks are unchanged.
For any polynomial \(P\), \(R P(c)=P(\hat c)\).
This also proves literal \(C(2)\) for \(\widehat A\),
by unary intertwining. For \(j=0,1,2\) there is the
actual row identity
\(\hat b^{\mathsf T}\hat Y^j R=b^{\mathsf T}Y^j\),
\(\hat Y=I-\hat C\), since all weighted mixed entries
have original clock one. Surjectivity of \(R\)
and \(R A'=\widehat A R\) therefore give the actual
\(\widehat D_1=\widehat D_2=0\) individually.

Consider a root product through grade thirteen with
original factors of specified grades. At most one
factor of grade at least ten can vary within a class.
In the triple, the weighted row is an exact average
of products. In the cross case, let \(\Delta_T\) be
the varying factor's actual \(s-r\) difference, and
\(L_B,L_T\) the products of its lower complementary
factors on the respective classes. The difference
between the \(R\)-image of the product and the product
of \(R\)-images at \(y_o\) is exactly
\((b_s/B_*)\Delta_T(L_T-L_B)\); if there is no such
varying factor it is zero. When \(e_s-e_r\in K\),
\(\Delta_T=0\) through grade ten and a nonzero difference
has a complement of grade at most two, equal at the
same clock by true \(C(2)\). Under the other guard the
complement has grade at most three; the true
\(E_3=\mathcal P_3(c)+\mathbb Rg\), with
\(g=Ac^{\odot2}-c^{\odot3}/3\), is equal on the two
classes since \(g\) is equal and clocks coincide.
Thus the cross term also vanishes, with no restriction
on individual signs. Retained exterior coordinates
intertwine products as coordinate evaluations.

The sole possible direct product error is then at \(y_p\).
All genuine profiles through grade nine agree inside
\(B\), so on those inputs \(y_p\) is exactly the original
anchor read; a direct error first occurs at grade eleven,
where a differing factor of grade ten can have a positive
complement. Unary advances intertwine; a propagated
single mismatch or a direct mismatch can never meet a
second mismatch through grade thirteen. Consequently
the error is in \(\mathbb Re_{y_p}\) at grade eleven,
in the span of \(e_{y_p},\widehat A e_{y_p}\) at grade
twelve, and at grade thirteen in the span adding
\(\hat C\widehat A e_{y_p}\) and \(\widehat A^2 e_{y_p}\).
In detail a product can only advance an already
unary-propagated error by multiplying by the grade-one
clock at grade thirteen; if it multiplies a direct
\(e_{y_p}\) error it stays on that axis. At grade thirteen
a unary can propagate either a grade-twelve direct
error or the prior unary error. These are all branches.
The weight at \(y_p\) is zero. The three other directions
have zero ordinary weight by the identities
\(\hat b^{\mathsf T}\widehat A=\hat b^{\mathsf T}\hat Y\)
and
\(\hat b^{\mathsf T}\hat Y\widehat A=\hat b^{\mathsf T}\hat Y^2/2\).
Thus full rooted order fourteen survives each asserted
nineteen-row trim, a contradiction.

## 5. The genuinely remaining two-class case

Even in the cross case, a separate clock-one row
\(\ell_1<p\) would give the
[same-clock similarity](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-pair-same-clock-anchor-complete/README.md)
on \(B\) alone, after §3's paid preparation. This step is
an invertible change of coordinates, not the cross quotient:
take the ordinary weighted average of \(B\) and the synthetic
\(x_p-x_o+x_{\ell_1}\), move the average last, and retain
every exterior row. Its causality uses \(A'm=0\) and
\(\ell_1<p\); its clocks all commute with the similarity.
The \(E_9\) pair equality gives exact stage transport
through grade twelve, since any grade-ten differing factor
then has scalar complement of total grade at most two.
Only a direct grade-thirteen mismatch at the zero-weight
synthetic coordinate remains. The original true
\(m\in E_7\) is the new weighted literal terminal axis
at clock one, with the exact old rank tuple and invariant
dimension. The marked fifth-four theorem now excludes it.
No dimension-one hypothesis is used in this similarity
or the marked endpoint. Thus there is no separate
clock-one row before \(p\), so in particular \(r>p\).

We are left only with \(e_s-e_r\notin K\) and distinct
cubic values between the classes. The true weighted
\((3,7)\) product of \(g\in F_3\) with the mark \(m\)
forces the common \(g_B=0\) since \(B_*\ne0\).
Hence \(g_T\ne0\). As \(b\odot g\in K\subset U\) by the
true grades \(3+10\), its actual sum on \(T\) is zero,
so \(g_T(b_r+b_s)=0\) and \(b_r+b_s=0\).
Finally \(q_s\ne0\), and if \(q\) were supported just
on \(T\) it would put \(e_s-e_r\) in \(K\), already
excluded. Thus both \(q\)-components are nonzero.
The case with these guards, and the dimension-two
fifth-three case after §1, remain open here.

This packet is source-only. No new numerical roles
or Lean replay are invoked, and no wider stage bound
or different rank tuple is inferred.
