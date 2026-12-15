# An actual repeat and a two-clock core for the thin fourth rank

**Independently audited written result.** Let \(A\) be a real strictly lower triangular RK matrix in
a real method of ordinary order at least seven. Use genuine rooted grade
(size minus one) and its pure spaces \(F_j\); put \(f_j=\dim F_j\),
\(c=A\mathbf1,\ C=\operatorname{diag}(c)\), and \(d=Ac-c^2/2\).
Assume no padded duplicate physical rows, \(f_6\le7\), and the single
length-three escaping chain
\[
 F_5=U\oplus\operatorname{span}\{w,Cw,C^2w\},\qquad
 CU\subseteq U,\quad\dim U=2 .
\]
If \(F_3\not\subseteq U\) and \(f_4=3\), then:
* \(f_3=2\), \(d\) is supported at the sole dirty clock \(a=c_2\ne0\),
  and every nonzero \(d\)-read has value \(-a^2/2\).
* \(t=c_3\ne0\), rows 3 and 4 are clean, \(c_4=c_5=2t\), and
  \(A_{54}\ne0\). If row 5 is dirty, then \(a=2t\).
* The full invariant core \(U\) is supported at the two numerical
  labels \(\{a,2t\}\). If they differ its two nonzero clock fibres
  have dimension one each; if they coincide the single fibre
  has dimension two.

In a hypothetical real width-19 ordinary order-12 method, the no-duplicate
hypothesis follows from the existing real width-18 exclusion: equal padded
rows have the same full rooted profiles, and one can redirect every later
use to the earlier duplicate, absorb the removed output weight there, and
retain strictness and full order. No assumptions on alignment, adjoint
grades, \(BF_5\), living statuses, a pole, or full sixth clock spread enter.
This is a necessary condition and does not close the chart or change the
unrestricted real interval.

## Genuine low forward spaces

The invariant-intermediate debit says that a clock-invariant
\(F_{n-1}\subseteq V\subseteq F_n\) implies
\(f_n-f_{n-1}\ge\lfloor n/2\rfloor\) at ordinary order
at least \(n+1\). At \(n=6\), \(f_6-f_5\le2\) excludes
invariance of \(F_5\); hence \(C^3w\notin F_5\).
Successively using \(CF_j\subseteq F_{j+1}\) and comparing the
highest independent chain coefficient gives
\[
 F_4\subseteq U+wP_1(C),\quad F_3\subseteq U+\mathbb Rw,\quad
 F_2\subseteq U.
\]
It also follows that every single-clock column in \(F_5\) lies in \(U\):
an eigenvector and all its marks stay in \(F_5\), and the same three
successive comparisons remove all its head coefficients.

Row 2 has \(a=c_2\ne0\) or duplicates row 1, and
\(F_2=\mathbb Rd\) with \(d_2=-a^2/2\). If \(f_3=1\), then
\(F_2=F_3\) is clock invariant, contradicting \(n=3\) of the
debit. If \(f_3=f_4\) the same argument at \(n=4\) applies,
so \(f_3=2\). Write \(u_0\in F_3\setminus U\). Its head coefficient
is a nonzero constant, so \(u_0,Cu_0\) are independent modulo \(U\).
Thus \(F_3\cap U=F_4\cap U=\mathbb Rd\);
\(Cd\in F_3\cap U\) gives the single clock \(a\), and the true
product \(d^{\odot2}\in F_4\) is also local at \(a\), so
\(d^{\odot2}\in\mathbb Rd\) and its nonzero amplitude is constant.

If row 3 were dirty, \(c_3=a,\ d_3=d_2\) imply \(A_{32}=0\)
from \(Ac=c^2/2+d\), duplicating row 2. Hence it is clean.
If \(t=c_3=0\), the same equation makes \(A_{32}=0\), duplicating
row 1. For \(u=Ad\), the first two reads vanish and
\(u_3=A_{32}d_2=-at^2/4\ne0\).
Consequently \(F_3=\langle d,u\rangle\),
\(F_4=\langle d,u,Cu\rangle\), and \(F_5=U+uP_2(C)\).

The genuine pure primitive errors \(Ac^2-c^3/3\in F_3\),
\(Ac^3-c^4/4\in F_4\), and \(Au\in F_4\) now give
\[
 Ac^2=c^3/3+(2a/3)d+\beta u,\quad \beta=(4t-6a)/(3a),\qquad
 Ac^3=c^4/4+(a^2/2)d+L(c)\odot u,\quad \deg L\le1 ,
\]
\[
 Au=\alpha(C-tI)u .
\]
The coefficients along \(d\) are fixed by row 2. The value of \(\beta\)
is the actual row-3 read, and the factor \(C-tI\) uses \(Au_3=0\),
\(u_3\ne0\). Powers of the column \(c\) here are entrywise. These are
original forward identities, not polynomial fits to adjoint data.

## Physical fourth and fifth rows, including dirty fifth

Put \(r=c_4\). Since row 3 is clean, \(u_4=d_2 A_{42}\).
If row 4 is dirty, then \(r=a,\ d_4=d_2\), and the first two
primitive equations, moving the \(\beta u\) term to the left in the
second, read
\[
 a A_{42}+t A_{43}=0,\qquad (2t/3)a A_{42}+t^2 A_{43}=0 .
\]
Both taps vanish and row 4 duplicates row 2. Thus row 4 is clean.
The same left sides now equal \(r^2/2,r^3/3\), respectively, giving
\[
 A_{43}=\frac{r^2(r-t)}{t^2},\qquad
 \frac{u_4}{u_3}=R^2D,\qquad R=r/t,\quad D=3-2R.
\]
If \(R=0\) or \(1\), the two taps reproduce the origin or row 3,
respectively, so \(R\notin\{0,1\}\) and \(A_{43}\ne0\).
Then \(Au_4=A_{43}u_3\ne0\) forces \(u_4\ne0\), hence \(D\ne0\),
and the exact \(\alpha\) is \(1/D\).

Write \(S=c_5/t,\ W=u_5/u_3,\ Y=A_{53}/t,\ Z=r A_{54}/t^2\).
Because only row 2 is dirty among the predecessors, \(a A_{52}/t^2=W/2\).
Normalize the linear quartic multiplier by
\(M(S)=u_3 L(tS)/t^4-a^2/(2t^2)\). Row 3 fixes \(M(1)=-1/4\);
row 4 fixes \(M(R)=(R-1-R^2/4)/D\). Thus
\[
 M(S)=-1/4-(R-1)(S-1)/(4D).
\]

If row 5 is **clean**, the two low primitives give
\(Y+Z=(S^2-W)/2\) and \(6(R-1)Z=S^2(2S-3)+W\).
The true \(Au\) and quartic equations give
\[
 Y+RD Z=(S-1)W/D,\qquad Y+R^2 Z=S^4/4+W M(S).
\]
For an exact two-row check, their residuals after substituting for
\(Y,Z\), multiplied by \(3D,12D\), respectively, are
\[
 \begin{split}
 P&=D S^2[3R-(2R-1)S]+[R(2R-1)-3S]W,\\
 Q&=D S^2[6+2(R+1)(2S-3)-3S^2]
       +[D(2R-1)+3(R-1)(S-1)]W.
 \end{split}
\]
The combination \(P_W Q-Q_W P=9D S^2(R-S)^2(S-1)\) leaves
\(S\in\{0,1,R\}\). At \(S=0\), \(P\) forces \(W=0\) except when
\(R=1/2\), where \(Q=3W/2\) does; this is row 1. At \(S=1\),
\(P\) forces \(W=1\) except when \(R=-1\), where
\(Q=-15(W-1)\) does; this is row 3. At \(S=R\), the equation
\(2R(R-2)(W-R^2 D)=0\) forces row 4 unless \(R=2\).
The first-column equality in every duplicate follows from the fixed
row sum. Hence \(S=R=2\), and \(W\ne-4\) to avoid duplicating
row 4. Here \(A_{54}=t(4+W)/12\ne0\).

If row 5 is **dirty**, then \(S=a/t,\ d_5=d_2\). In this case
all three pure primitive scalar right sides, after the \(d\)-corrections,
vanish. The corresponding equations are
\[
 Y+Z=-W/2,\quad Z=W/[6(R-1)],\quad
 Y+RD Z=(S-1)W/D,\quad Y+R^2 Z=W M(S).
\]
If \(W=0\) all three later taps vanish and row 5 duplicates row 2,
so division by \(W\) is legitimate. Using
\(RD-1=-(R-1)(2R-1)\), the third equation gives
\[
 (S-1)/D=-(R+1)/3,\qquad S=R(2R-1)/3 .
\]
The fourth gives \((R-2)/6=(R^2-4)/12\), hence \(R=2\)
since \(R\ne0\). Thus \(S=R=2\), \(a=2t\) and
\(A_{54}=tW/12\ne0\). This branch does not assume \(d\odot u=0\).

## The whole invariant core

If row 5 is clean, the true grade-five column
\(v=A((C-tI)u)\) gives \(v_4=0\) but
\(v_5=(r-t)A_{54}u_4\ne0\). Since \(u_4\ne0\), these two
columns have rank two on 4 and 5, which share clock \(2t\).
The head span \(uP_2(C)\) has at most one direction there, so
\(U\) has a nonzero fibre at \(2t\). If \(a\ne2t\) this exhausts
the two clock directions together with \(d\) at \(a\).
If \(a=2t\), this new local core read is independent of \(d\)
on that same clock, because \(d\) vanishes on rows 4 and 5.
In the dirty fifth branch, \(d\odot u\in F_5\) is local at \(a\)
and lies in \(U\); it is independent of \(d\) by its zero
second and nonzero fifth reads. Thus both directions are at \(a=2t\).

## Provenance and nearby rank-two case

At main \(51b1553c33c18c208b511972573422a7ae466bf0\):
* `ai-generated/PROOF-CORE.md`, “Rank gain across an invariant
  intermediate”: provider for the \(n=3,4,6\) debit. The only hypotheses
  used above are strictness, genuine forward grades, and ordinary
  real quadrature order. No published backward identities are imported.
* `ai-generated/research/erk12-eighteen-real-coverage-join/PROOF.md`:
  the existing real width-18 exclusion used only for no padded duplicate
  in an original width-19 tableau.
* `ai-generated/research/erk12-nineteen-nonneutral-four-three-first-six/README.md`
  §§1–2: existing exact fourth/fifth clean arithmetic, reproduced above.
  Its original protected full-spread chart and globally zero \(d\odot u\)
  are not assumed here. The explicit dirty fourth exclusion, dirty fifth
  equations, and inferred core support are the relevant extensions.

In the different one-escape *length-two* case
\(F_5=U\oplus wP_1(C),\ \dim U=3,\ f_6\le7\), the same \(n=6\)
debit gives \(C^2w\notin F_5\). Comparing the successive actual
clock marks gives \(F_4\subseteq U+\mathbb Rw\) and
\(F_3\subseteq U\). Thus there is no length-two noncore-third case.
This does not refer to a full-spread space with two independent escapes.


### Automatic rank-three ingress within length three

The explicit \(F_3\not\subset U\) hypothesis is redundant if \(f_4=3\):
the \(n=3,4\) no-plateau arguments give \(f_3=2\), and then
\(F_3\subseteq U\) would mean \(F_3=U\) is invariant, so the \(n=4\)
debit would require \(f_4-f_3\ge2\), contrary to \(f_4=3\).
As \(F_4\subseteq U+wP_1(C)\) and \(f_4>f_3\ge2\), the only possible
fourth ranks are 3 and 4. Thus every length-three chart with no duplicate
rows, \(f_6\le7\), and failure of the displayed early repeat or core
composition must have \(f_4=4\), irrespective of its third-core status.

## Actual adjoint signatures on the forced early repeat

**Scoped consequence.** Retain the audited rank-one-escape length-three
chart proved above
in a hypothetical real ordinary width-19 ERK12 tableau:
\[
 F_5=U\oplus wP_2(C),\quad CU\subseteq U,\quad\dim U=2,
 \quad f_6\le7,\quad f_4=3 .
\]
There is no alignment, pole, living-list, or raw-space assumption.
The deductions are necessary conditions, not a width-19 exclusion.
Order twelve is used for the paid \(b,h\) moments and the indicated
separation rank; the local-row test itself only uses the true \(E_6\)
features.

Use \(a=c_2\ne0,\ t=c_3\ne0,\ q=2t=c_4=c_5\), \(u=Ad\) with
\(d=Ac-c^2/2\), and \(Y=I-C\). The preceding proof gives
\(A_{54}\ne0,\ d_i\in\{0,d_2\}\) everywhere, with \(d_2=-a^2/2\)
and every nonzero \(d_i\) at clock \(a\). Rows 3 and 4 are clean.
If row 5 is clean, \(u_5\ne u_4\); if dirty, \(q=a\) and \(u_5\ne0\),
whereas \(u_2=0\). At row 4, \(u_4/u_3=-4\), and \(u_3=-at^2/4\),
so \(A_{42}=u_4/d_2=-2t^2/a\ne0\).
Define the early set and its size by
\[
 I_q=\{4,5\}\text{ if }q\ne a,\qquad
 I_q=\{2,4,5\}\text{ if }q=a,\qquad m=|I_q|.
\]
Let \(G_q\) denote both the entire physical clock fibre and, in
intersections, its coordinate plane; \(U_q=U\cap G_q\).
The two-clock core result gives \(\dim U_q=m-1\).

### One extra nonzero adjoint read forces a literal pair

The actual grade-three local feature space at \(q\) is
\(\langle\mathbf1,d,u\rangle|_{G_q}\), since \(F_3=\langle d,u\rangle\)
and polynomial clock reads are locally constant. It has rank exactly
\(m\) and is onto on \(I_q\). If \(q\ne a\), this is because the two
early \(u\)-values differ. If \(q=a\), group the three early reads by
\(d\): if row 5 is clean, rows 4 and 5 have different \(u\); if dirty,
rows 2 and 5 have \(u_2=0\ne u_5\). The other \(d\)-group is a
singleton, and the two \(d\)-values \(0,d_2\) are distinct.
Equivalently, the displayed three-feature matrix has nonzero
determinant at \(2,4,5\).

In \(\operatorname{Ann}(E_3)\), the space of rows supported on \(G_q\)
therefore has dimension \(|G_q|-m\). Its coefficients outside \(I_q\)
determine each row uniquely (use the invertible first \(m\) features).
In particular no nonzero localized adjoint at this label can have all
its support contained in \(I_q\).

More strongly let \(0\ne\rho\in\operatorname{Ann}(E_6)\) be supported
at \(q\), with at most one nonzero read outside \(I_q\).
It must have that read, say \(j\). The true protected local features
\[
       \mathbf1,\ d,\ u,\ d\odot u,\ u^{\odot2}\ \in E_6
\]
have grades \(0,2,3,5,6\). Group by the two possible \(d\)-values.
The first four tests give vanishing zeroth and first \(u\)-moments in
each \(d\)-group (use \(d/d_2\) as the dirty indicator). Any group
not containing \(j\) has at most two early reads with distinct \(u\),
so all its coefficients vanish. In the group containing \(j\), the
quadratic \(u\)-moment is now also zero. There are at most three
physical reads here, of which the early ones have distinct \(u\).
Vandermonde separates the \(u\)-pools; as \(\rho_j\ne0\),
\(u_j\) must equal one early value \(u_i\), and
\[
                     \rho=\rho_j(e_j^{\mathsf T}-e_i^{\mathsf T}),
                     \qquad i\in I_q .
\]
Consequently the two original rows coincide on every true \(E_6\)
profile. If \(\rho\) is a genuine adjoint of grade \(k\le5\), the
same literal pair coincides on \(E_{11-k}\) by its paid annihilation;
in particular \(E_8\) at grade three. No claim about arbitrary
tableau coefficients or equality above that grade is made.

For any \(z\in U_q\), \(b\odot z\) annihilates \(E_6\) by grade
\(5+6=11\). Hence the preceding implication applies also to such
a row when nonzero and supported on at most one extra peer. In this
case the twin has \(z_i=z_j\ne0\) since \(z\in F_5\subset E_6\);
thus \(b_i=-b_j\), not just opposite weighted-\(z\) reads.
When \(|G_q|=m+1\), the one-extra support hypothesis is automatic
for every localized \(\operatorname{Ann}(E_6)\) row. With more peers
it remains a support condition.

### Minimal fibre: double silence, and a causal receiver cost

Put \(h=2bYA-bY^2\). No alignment \(bA=bY\) is needed for
\(hE_9=0\): on a true model \(P\) of degree at most nine, the order
identities evaluate \(h\) by
\(2\int_0^1(1-X)JP\,dX-\int_0^1(1-X)^2P\,dX=0\)
by integration by parts. Thus for \(z\in U_q\), both \(b\odot z\)
and \(h\odot z\) annihilate \(E_3\): \(z\odot E_3\subset E_8\)
and ordinary output and \(h\) are paid there. More precisely
\(h\odot z\) also annihilates \(E_4\), but that supplies no new
\(q\)-local features. For a general \(G_q\) both images lie in the
\((|G_q|-m)\)-dimensional local annihilator just described.

If the entire physical fibre is \(G_q=I_q\), this annihilator
is zero. At least \(m-1\) stages in it are therefore double-silent,
meaning \(b_i=h_i=0\), since the \((m-1)\)-dimensional \(U_q\)
is supported only on double-silent sites. If exactly one stage is
scored (\((b_i,h_i)\ne(0,0)\)), every other axis of the fibre is
literally in \(U\), so all adjoints through grade six vanish at
those sites. In the coincident \(q=a\) dirty-fifth case the core
is the span of \(d,d\odot u\), hence on a minimal fibre it equals
the two literal axes \(e_2,e_5\), whether or not row 4 is scored.

If the fifth is scored on a minimal fibre, \(e_4\in U\) and
\(v=Ae_4\in F_6\) has \(v_5=A_{54}\ne0\). All its nonzero
reads are strictly after row 4. At \(q\) its \(b\)-pool is
\(b_5A_{54}\), and its \(h\)-pool \(h_5A_{54}\) since all other
peers are double-silent. The moments
\[
                 b C^j v=0\ (j\le5),\qquad
                 h C^j v=0\ (j\le3)
\]
force at least seven distinct nonzero \(b\)-pools if \(b_5\ne0\),
and at least five distinct nonzero \(h\)-pools if \(h_5\ne0\).
Each is a physical receiver clock with a nonzero scored tap.
In particular a wholly raw \(F_6\) forbids a **living fifth** on
a minimal fibre (it does not forbid an \(h\)-only fifth).
For \(q=a\) with row 4 scored instead, row 2 is quiet and
\(e_2\in U\), and the same count applies to \(v=Ae_2\) using
\(A_{42}=-2t^2/a\ne0\). This latter clock count follows from
the same unique scored status at \(q\).

### Exact grade-five local covector rank

In every such fibre (even with extra peers),
\(E_5\cap G_q=F_5\cap G_q=U_q\).
Indeed a vector \(z\in E_5\) supported at \(q\ne0\) has zero
literal origin read, so its genuine scalar model is \(P(X)=XR(X)\)
with \(\deg R\le4\). Its true quadrature with the multiplier
\((X-q)^2R(X)\) of degree at most six has zero left side by support
and right side \(\int_0^1 X(X-q)^2R(X)^2\,dX\).
Positivity implies \(R=0\), hence the vector is pure. A localized
pure in \(F_5\) belongs to \(U\) by the actual chain erosion
\(C^3w\notin F_5\): all marks of a clock eigenvector must stay in
\(F_5\), successively killing its three head coefficients.
Therefore the restriction of \(\operatorname{Ann}(E_5)\) to
the fibre has rank \(|G_q|-m+1\), in particular exactly one
on a minimal fibre. This statement is about restriction of
all adjoint rows, not the distinct space of rows supported there.

Provider: preceding audited thin-fourth result for all forward
ingress, and the ordinary grade rules \(CF_j,AF_j\subset F_{j+1}\),
\(E_i\odot E_j\subset E_{i+j}\), and true scalar quadrature/primitive
identities. No published choice of \(b,h,\sigma\) beyond the defined
\(h\) and its true scalar pairing is used.
