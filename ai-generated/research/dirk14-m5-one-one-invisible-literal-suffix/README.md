# Original real DIRK14 M5: the remaining one-axis disjoint cell has an invisible cubic and a literal five-row suffix

**Scope.** Real ordinary width 19 and order 14, full-\(E_{11}\),
with the original \(M_5\) gain \(E_8\to E_9\), and
\((k,z)=(1,1)\). The
[original dispatcher](../dirk14-width-nineteen-full-eleven-dispatch/README.md)
and the
[local nonidentity reduction](../dirk14-m5-one-one-local-nonidentity-chronology/README.md)
already reduce this cell to one signed physical duplicate,
one disjoint cubic mask, nine head classes, and eight literal clean
Lobatto classes. This note rules out **every visible reflected cubic**
in that remaining cell. For the invisible cubic, it proves that
stages 15–17 are three distinct proper clean rows, 18 is the later
physical copy and the first true reverse weighted nonzero clock,
and 19 is the literal terminal. The remaining invisible cell is
not excluded, and the real stage interval stays 19–21.

## 1. A genuine grade-ten product forbids a visible reflected cubic

Use the signed convention of the local reduction. \(U_r=\mathbb R e\)
is the actual sum-zero line of two physical copies in one literal class,
and \(B_\infty=\operatorname{Ann}U_r\) is exactly the class-constant
space. On the forward side, \(z=1,\ h=\mu H\), and
\[
 F_6=U_f+w\mathcal P_3(c),\qquad v=wL(c)\in F_4,\qquad
 v^2=wP(c),\qquad L^2G+SP=tK,\quad t\ne0 .
\]
Here \(G=xD,\ D=L_7'/56\); \(K\) is the monic hull of nine
distinct head clocks, \(L=1\) or \(x-\theta\), and \(\deg P\le5\).
All genuine head values are nonzero for \(w\).
The actual original \(qw\) pools on those clocks are
\(\eta/K'\) with \(\eta\ne0\), not asserted ordinary weights.

If the genuine reflected cubic \(d\) is visible, its exact lower
cap gives \(d=e_0+\delta q\), \(e_0\in U_r,\ \delta\ne0\).
For every polynomial \(R\) of degree at most three the actual
product \(v\odot wR(c)\) costs grade \(4+6=10\).
It is literally class-constant, so \(e_0\) annihilates it.
It is also annihilated by \(d\in\operatorname{Ann}E_{10}\).
Thus \(q\) annihilates it, and the genuine sharp \(qw\) moments
give
\[
              \sum_{K(\xi)=0}\frac{v(\xi)R(\xi)}{K'(\xi)}=0 .
\]
Writing \(V\) for the interpolation polynomial of the nine
head values \(v(\xi)\), \(\deg V\le8\), this forces
\(\deg V\le4\): if its degree were \(j\ge5\), choose
\(R=x^{8-j}\), whose highest divided difference is nonzero.

This is impossible in all three genuine pole cases:

* If \(L=1\), \(v=P\) at every actual head; the nonzero degree-nine
  terminal remainder forces \(\deg P=5\) and \(\deg S=4\).
* If \(L=x-\theta\) and the pole is inactive, \(P(\theta)\ne0\),
  and \(v=P/L\) at all nine heads. Then \(P-LV\) of degree
  at most five has nine roots, identically zero, contradiction
  at \(\theta\).
* If the pole is active, \(P=LQ\) with \(Q(\theta)\ne0\).
  At all eight other heads \(v=Q\) with \(\deg Q\le4\),
  forcing \(V=Q\). But \(v(\theta)=0\) physically, a contradiction.

We conclude that the actual \(d\ne0\) spans \(U_r=M_3\).
In particular \(E_{10}=B_\infty\) is **truly** the class space
on the original tableau.

If \(f_5=4\), there is one further paid match.
The exact backward cap is \(F_5=U_f+w\mathcal P_2\); write
\(M_4=U_r+\mathbb R(q B)\) with \(0\ne B\in\mathcal P_1\).
Using the genuine products \(v\odot wR\) of grade nine for
\(\deg R\le2\) forces interpolation of \(B(\xi)v(\xi)\)
on the nine heads to have degree at most five.
For \(L=1\) this means \(B\) is constant, as \(P\) is quintic.
For affine inactive \(L\), the polynomial \(BP-LV_5\) for the
degree-at-most-five fit has degree at most six and all nine
roots, so \(L\mid B\) by \(P(\theta)\ne0\). For affine active
\(L\), the fit equals \(BQ\) on eight off-pole heads and hence
everywhere; the missing pole sample forces \(B(\theta)=0\).
In every saturated case \(M_4=U_r+\mathbb R(q L)\).
No such alignment is assumed in the unsaturated case.

## 2. No retained head before the third proper clean

Work in actual reverse physical chronology with \(y=1-c\).
Use causal class sums \(\pi\) with insertion at last reverse
representatives (equivalently first forward representatives),
and \(N'=\pi N E,\ \beta=\pi b,\ W=\pi q\).
Since \(d\) is precisely the pair difference, this projection
is also the earliest pivot cancellation of the
[general invisible one-axis proof](../dirk14-one-axis-invisible-early-root-exclusion/README.md).
There \(H_r=\pi N d=W L_r(y)\) with \(\deg L_r\le1\) is nonzero.
The terminal and the cubic mask are signed silent; every
head class has \(\beta=0,\ W\ne0\).
The only ordinary weighted classes are the eight fixed cleans.
The origin \(y=0\) is the literal first row; the \(y=1\) origin
class is retained at the literal last reverse row.

Write \(a,b,e\) for the first three distinct proper retained
weighted clocks. All are distinct fixed roots of \(D\) in the
reflected variable (the grid is reflection-symmetric).
There is no order assumption on their numerical values.
Every projected scalar read of degree at most three has error
in the single line \(\mathbb R H_r\): the true errors lie in
\(M_4\), \(\pi M_4=\mathbb R H_r\) since \(U_r=M_3\) and
\(\dim M_4=2\), and the insertion correction adds only
a multiple of \(\pi Nd\).
Use the cubic \(p=y(y-a)(y-b)\). Its projected error
equals a **nonzero** multiple of \(H_r\), because through
the actual first proper row at \(a\) its input is zero and
\(Jp(a)=a^3(2b-a)/12\ne0\). The no-half-knot fact
\(2b-a\ne0\) is independently replayed at two split places.
Thus at **every unweighted row before \(e\)** the literal
prefix \(\beta p\) is zero and \(H_r\) must vanish.

Suppose such a row has \(W\ne0\), i.e. a genuine retained head.
Its clock \(\rho\) is therefore the root of genuinely affine
\(L_r\). On this row the output of \(N'\) on every scalar
input \(\beta p\) of degree at most three is zero: both
the scalar primitive term and the single \(H_r\) line vanish.
Up through that physical row the only possible weighted
coordinates are the literal clean \(0,a,b\) (or a subset),
each with nonzero base and at a distinct clock. Their actual
evaluations of \(1,y,y^2\) span every value there by Vandermonde.
Consequently **all taps to those weighted coordinates are
zero at the head**, not just one linear combination.

Apply the two-source causal repair of the cited invisible
one-axis proof, written \(N_0=N'+H_r\ell\). Its exact first
two scalar primitives and normalized cubic
\(D_0=\gamma u(a-u)H_r\ne0\) are genuine projected columns.
The repair changes no output at the hypothesized head row
where \(H_r=0\). Every higher scalar input \(\beta y^j\) now
also has zero output there, because the taps to all earlier
weighted coordinates vanish. Moreover \(D_0y^m\) is zero
at all earlier **unweighted** coordinates by the cubic probe,
and the same actual weighted taps vanish. Its actual
\(N_0\)-image is zero there for \(m=0,1,2\).
Thus the scalar error polynomials (degrees at most \(j-2\)
for \(j=3,4,5\)) and the headed output polynomials (degrees
at most \(m+2\)) all vanish at \(\rho\) by \(W\ne0\).
These are precisely the budgets of the actual projection and
repair in the cited proof, with the last advance in
terminal-zero \(M_7^0\). Dividing those polynomials by \(L_r\)
pays the normal signed cubic nine-read bank with head \(D_0\);
the paid scalar moments and its two zero headed moments are
unchanged. The
[general nine-read impossibility](../dirk13-real-forward-grade-six-four-impossible/README.md)
contradicts the existence of that head.
Therefore **no retained head class is before the third proper
retained clean**, including a head sharing its clock with
either earlier clean. This proof does not assume \(f_5=4\).

## 3. Original physical suffix and a forced nonzero last tap

In original reversed physical order the earliest row with
\(b_i y_i\ne0\) has literal diagonal \(y_i/2\) and
\(d_i=b_i y_i^3/6\ne0\) by \(D_2=0\) and the definition of \(d\).
Every earlier \(d\) entry is zero by chronology.
Since \(d\) is the unique pair difference, that row is the
later forward copy \(j\), and \(b_j\ne0\).
It is not terminal and its reflected clock \(u=y_j\ne0\).
In forward chronology all nonduplicated proper clean classes
occur before \(j\), because otherwise they would have been
earlier true reverse weighted proper rows. The earlier physical
member of any doubled clean class occurs before its copy \(j\)
by definition. Every other nonterminal head class uses its
literal representative and cannot be after \(j\) by §2:
such a head would precede the first retained proper clean in
reverse, which is later than the discarded earliest weighted
proper row. If the mask is not the duplicated class, its single
row is the first actual nonzero forward clock, by the genuine
\(h=c^3/6\) value at that first row, so it too is before \(j\).
An unduplicated clean origin is the literal first forward row.
The only clean clock-1 row is the literal terminal, from its
paid representation. These account for all types, even when
different classes share a clock. Thus \(j=18\).

After removing \(j\), §2 puts the last three physical proper
clean representatives immediately before the terminal:
there is no surviving later head, the mask is already earlier,
and the unique retained origin is the literal first forward
row. Thus the true five-row suffix is
\[
             (\text{proper clean }15,\ \text{proper clean }16,\
              \text{proper clean }17,\ j=18,\ \text{terminal }19).
\]
Stage 17 is not the earlier member of the duplicate:
otherwise it would be a proper clean at \(y=a=u\), contrary
to the proved \(a\ne u\) from the erased quadratic in the
two-source repair. So \(d_{17}=0\), \(b_{17}>0\);
the earlier duplicate index \(i<17\). Here \(a=1-c_{17}\).

Using the literal rows 19 and 18 in \(D_1=D_2=0\) gives
\[
  A_{18,18}=u/2,\qquad b_{19} A_{19,18}=b_{18} u/2,\qquad
  d_{18}=b_{18}u^3/6.
\]
At actual stage 17 the exact reflected linear and quadratic
inputs use only the weighted clocks \(0,u,a\); for the
quadratic input \(d_{17}=0\). Subtract \(u\) times the linear
read from the quadratic one and then use the linear read:
\[
 A_{17,17}=\frac{a(2a-3u)}{6(a-u)},\qquad
 A_{18,17}=\frac{b_{17}a^3}{6b_{18}u(a-u)}\ne0 .
\]
This is an actual physical tap, not a projected diagonal. In
particular the real row difference \(A_{18,*}-A_{i,*}\) restricted
to class-constant inputs has nonzero coefficient at the
unduplicated stage 17 and zero coefficient at stage 19.
The remaining placement of the earlier duplicate and the
invisible tableau itself are not excluded.

## Verification

    python3 -B verify_inputs.py --repo /path/to/RKResearch
    python3 -B replay.py
    lean -j1 InvisibleLiteralSuffix.lean
    sha256sum -c SHA256SUMS

The stock module checks fixed residue guards, cleared primitive
and scalar tap identities, and grade budgets. The true product,
causal division, and binding to the physical tableau are
mathematical.
