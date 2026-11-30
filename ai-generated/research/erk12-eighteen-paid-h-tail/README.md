# The five-site physical Newton tail does not require five nonzero output weights

**Result.** The paid ERK12 last-five Newton obstruction applies
to the actual \(h\)-active suffix even when some of its sites have
zero output weight. It uses ordinary grade-six moments, the genuine
row room \(hP_3\), exact primitive rows through backward grade five,
and the paid penultimate theorem, not ordinary rooted order of a
transposed or shortened tableau. It also transfers to a strict
same-clock linear quotient by an actual grade-five pure killed by
\(A\) and \(b\). The quotient need not itself be an RK tableau.

Use grade = rooted size minus one. Let the terminal physical stage
be \(s\), with \(b_s\ne0,\ c_s=1,\ h_s=0\).
Write \(Y=I-C,\ \beta=bA=bY,\ h=2bYA-bY^2\).
Assume \(\beta_{s-1}\ne0\), the actual numerical \(E_6\)
is the annihilator of \(hP_3\), and the genuine backward
spaces are \(L_j=hP_{j-2}\) for \(2\le j\le5\).
Here \(P_j\) denotes scalar polynomials through degree \(j\).
All scalar and commutator tests below are at ordinary order
twelve. We use the
[budget-five penultimate and geometric tests](../../lower-bounds/paid-beta/08-ORDER-ELEVEN-THRESHOLD.md#the-penultimate-tap-already-vanishes-at-budget-five)
on actual grade-six vectors supported from physical \(s-5\).
Then the five exterior rows \(s-5,\ldots,s-1\) cannot all
have nonzero \(h\) and distinct numerical clocks. No
nonzero \(b\) premise on four of these rows is used.

## 1. Unnormalized physical reverse pivots

Reverse the physical order and let \(N\) be the actual
transpose in that order. Write \(y=1-c\) and use the same
symbols \(b,h\) for their columns in this order. All identities
used are the following genuine adjoint rows on **every actual
coordinate**:
\[
 \begin{aligned}
 N(b y^j)&=b\,y^{j+1}/(j+1)+hP_{j-1}(y)
                                   &&(1\le j\le4),\\
 N(h y^k)&=hL_{k+1}(y) &&(0\le k\le2),
 \end{aligned}                                                    \tag{1}
\]
where each displayed scalar coefficient has degree at most its
subscript and \(P_0=1/2\). In this display \(L_j\) means an
individual polynomial, not the row space. The leading coefficients
of \(L_1,L_2,L_3\) are nonzero if the first four reverse exterior
rows are \(h\)-active and distinct. We prove this even if some
of those physical rows have zero weight.

The literal reverse terminal donor (old stage \(s\)) has
\(y=h=0\). The first exterior clock \(t=Y_{s-1}\) is nonzero,
its weight is nonzero, and \(h=-bt^2\) there. Denote the next
clock by \(a\).

**Linear pivot.** If \(Nh=0\), the tap to the second exterior
from the first is zero. The second then has \(h=-by^2\) by
(1), so it is living and \(a\ne0\). Also \(P_1(y)=y/3\) from
these first two distinct nonzero clocks. Put \(G=h+by^2\).
Then \(NG=yG/3\). The true next identity is
\(N(yG)=y^2G/4+hD_2(y)\), with \(\deg D_2\le2\).
At the first two exterior rows the correction has the two
roots \(t,a\). If a zero-clock row with \(G\ne0\) occurs, take
the first one; before it \(G\) is zero by strictness, and
there \(h=G\ne0\). This forces \(D_2(0)=0\). If none occurs,
\(G=0\) already. In either case strictness gives \(yG=0\)
everywhere, contradicting the actual \(hY1=0\) and
\(bY^3 1=1/4\). Thus \(L_1\) is a nonzero affine multiple
of \(Y-t\).

**Quadratic pivot.** If \(N[h(y-t)]=0\), the third exterior
row has no tap from the second. The first three rows on these
tests see only the first donor. Therefore, on each of the
first three rows,
\[
 h(L_1+t/2)=-bt y^2/2,\qquad
 b y^2(y/3-t/2)+h(P_1-t/2)=0 .
\]
Divide by \(h\), not \(b\), at these three rows. Eliminating
\(by^2/h\) gives three distinct roots of
\[
 (L_1+t/2)(Y/3-t/2)-\tfrac t2(P_1-t/2).
\]
Its degree is two by the linear pivot, contradiction.
The zero-clock case is included without dividing by \(y\).
Thus \(L_2-tL_1\) is a nonzero multiple of
\((Y-t)(Y-a)\).

**Cubic pivot.** Suppose \(N[h(y-t)(y-a)]=0\).
The fourth row then has no tap from the third, so the
tests at the first four exterior rows see just the two
clock donors \(t,a\). There are three cases.

* If \(a=0\), their second-row calibration gives
  \(L_1=(Y-t)/2,\ P_1=t/2-Y/6\), and
  \(L_2=(Y-t)(t/2+\gamma Y)\), \(\gamma\ne0\).
  At the two fresh nonzero clocks in rows three and
  four, the \(a=0\) donor contributes nothing to
  \(N(by),N(by^2),N(hy)\). The first gives
  \(N(by^2)=tN(by)\) and \(N(hy)=-t^2N(by)\).
  Substitution in (1) gives first \(h=by(2y-3t)\),
  so both new rows are living, and then
  \(0=b y^2(y-t)[t+\gamma(2y-3t)]\).
  A nonzero affine factor cannot have both fresh roots.
* If \(a\ne0\) and the second row is raw, the first
  is again the only donor for all \(by^j\). On the
  four actual rows the scalar identities give
  \[
   h(P_1-t/2)=b y^2(t/2-y/3),\qquad
   h(P_2-t^2/2)=b y^2(t^2/2-y^2/4).
  \]
  Eliminate \(by^2/h\). The resulting polynomial of
  degree at most three vanishes at four distinct
  clocks, so is identically zero. At \(Y=3t/2\) the
  second scalar factor is \(-t^2/16\ne0\). Hence
  \(P_1(3t/2)=t/2\). The first and second reads are
  \(P_1(t)=t/3,\ P_1(a)=t/2\), so \(a=3t/2\) and
  \(P_1-t/2=-(t/2-Y/3)\). The third and fourth rows
  have \(by^2=-h\) and no tap from the first donor,
  since their \(N(by)\) is zero. Thus \(L_2-aL_1\)
  vanishes at both those clocks and at \(t\), so is
  identically zero. But at the second row we also
  have \(L_1(a)=-t/2\ne0\) and
  \(L_2(a)=t L_1(a)\), contradiction.
* Otherwise the first two donors are living with
  distinct nonzero clocks. Scale \(t=1\) using
  \(N/t,y/t,h/t^2\) and preserve (1). Write \(d=h/b\)
  at the second scaled clock \(a\). Interpolate
  \(h\) at the two donors by \(b(sy+qy^2)\) and
  \(yh\) by \(b(s'y+q'y^2)\). Then
  \(s+q=s'+q'=-1\),
  \[
      q=(d+a)/(a(a-1)),\qquad q'=(d+1)/(a-1).
  \]
  From the two-donor property at all first four
  exterior rows,
  \[
      h V_1=b y^2(s/2+q y/3),\qquad
      h V_2=b y^2(s'/2+q'y/3)
  \]
  for \(V_1=L_1-s/2-qP_1,\ V_2=L_2-s'/2-q'P_1\).
  Eliminate \(by^2/h\) at these four rows, even when
  a queried row has weight zero. The degree-three
  polynomial
  \((s/2+qY/3)V_2-(s'/2+q'Y/3)V_1\) is zero; its
  cubic coefficient forces \(q=0\) since \(V_2\)
  has nonzero quadratic coefficient. Then \(d=-a\)
  and the linear \(V_1\) is \(Y/2\) from the first
  two reads. Thus \(h=-by\) on the at least three
  first nonzero clocks. For \(G=h+by\), the true
  difference \(N(yG)-y^2G/3\) is \(h\) times a
  degree-two polynomial. It vanishes at those three
  clocks by strictness, hence identically. Strictness
  now makes \(yG=0\) everywhere, contradicting
  \(hY1=0\) after scaling back.

Thus \(L_3\) has nonzero cubic leading coefficient, by its
cubic difference at \(t,a\) and the third exterior clock.
These arguments used no inverse on a zero weight.

## 2. The true Newton path

Take the five distinct exterior clocks \(y_0,\ldots,y_4\)
in original physical order, and put \(t=y_4\).
With \(\nu(Y)=\prod_{i=0}^4(Y-y_i)\) and
\(D_j(Y)=\prod_{i<j}(Y-y_i)\), let \(v_j\) have exterior
reads \(D_j(y_i)/(h_i\nu'(y_i))\) and zero elsewhere.
Only the nonzero \(h_i\) are inverted. In particular
\(v_0\in E_6\) by the four actual \(hP_3\) tests.
On the exterior, every advance from \(v_0\) lies
on the next Newton line by strictness and the genuine
\(hP_{3-j}\) annihilators on \(E_{6+j}\). The terminal
component of an advance never contributes to another
advance or to \(\beta=bY\). Thus, for the successive
exterior transitions, write
\[
                A v_j=\alpha_j v_{j+1}+\omega_j e_s .
\]
If any \(\alpha_j=0\) one works with the true lifts
obtained so far, until that first zero. For \(j=1,2,3\)
the leading read against \(hY^{3-j}\) identifies
\(\alpha_j\) with the nonzero coefficient of degree
\(4-j\) in \(hY^{3-j}A/h\). This is ordinary
barycentric coefficient extraction on the actual five
nodes. It uses the immediately previous true advance,
so after \(\alpha_0\ne0\) it applies successively.

Indeed if \(\alpha_0=0\), \(Av_0\) is terminal
supported, so the four actual \(\beta Y^j v_0\)
moments, \(1\le j\le4\), are zero by the grade-six
adjoint tests. If one exterior clock is zero, the
four remaining distinct nonzero clocks then give
Vandermonde, contradicting \(\beta_{s-1}\ne0\).
If none is zero, they force \(y_i\beta_i/h_i\)
constant on the five by the one-dimensional
barycentric kernel, and its value at \(t\) is \(-1\).
In particular \(h=-b y^2\) at the first two actual
reverse exterior rows. The second \(N(by)\) is zero,
so its tap from the first is zero, forcing \(Nh=0\)
there. This adds a second root of the nonzero
affine \(L_1\), contradiction.

Now the actual top five-fold tap is nonzero on
\(v_0\). The paid penultimate and geometric
tests at the exact physical six-row suffix give
\(b A^4v_0=b A^3v_0=0\). These are the first
and second highest-coefficient divided differences
of \(\beta_i/h_i\) on the last two and three
exterior rows, since the Newton factors are
nonzero. Consequently \(\beta_i/h_i=-1/t\)
on the first three reverse exterior rows.
They are therefore living, with nonzero \(y\),
and \(h=-tby\) there. Compare \(Nh=-tN(by)\)
and \(N(yh)=-tN(by^2)\) at those three actual
rows. They determine
\(L_1=(Y-t)/2,\ L_2=Y^2/3-tP_1\).
Consequently \(N[y(h+tby)]=y^2(h+tby)/3\)
on **all** physical rows by (1). Strictness
annihilates \(y(h+tby)\), so
\(hY1=-t\,bY^21=-t/3\ne0\), contradiction.
This proves the distinct-tail obstruction.

## 3. What exactly passes to a late same-clock quotient

Suppose two raw rows \(i<j\) have one numerical clock and
nonzero \(h_i,h_j\), and their actual pure contrast
\(v=e_i/h_i-e_j/h_j\in F_5\) satisfies \(Av=0\).
Project by retaining all other coordinates and replacing their
two coordinates by the single read \(h_i z_i+h_j z_j\) at
old physical position \(j\), dropping position \(i\).
The projection has kernel \(\mathbb R v\) and intertwines
\(C\), and \(A,b\) descend since \(Av=0,\ bv=0\).
The descended operator is strict in this new physical order:
\(Ae_i/h_i=Ae_j/h_j\) implies that old \(i\) has no outgoing
tap through old \(j\); therefore no earlier receiver ever
uses the merged read, and the merged row has no self tap.
There is no need to divide by \(h_i+h_j\), which may be zero.
The new \(h\) is the descended true row, with value one at
the merged coordinate in this gauge, and its clock is the
same old numerical clock.

This is a linear quotient of the **paid word and pure
commutator data**, not a claim of ordinary order twelve
on seventeen stages. Use the actual projected \(E_g,F_g\)
at each grade. All adjoint (1) identities, all \(hP_j\)
annihilations, the paid word identity (1) in the
[penultimate proof](../clock-localized-tail/PENULTIMATE-PAID-TAP.md#the-paid-word-equations),
and the purity/paid tests on \(D=CA-AC-A^2\) descend:
they are tested on any true lift, and every projection
intertwines exactly \(A,Y\) and \(b\). In the quotient,
the constant test column is specifically \(\pi\mathbf1\),
whose merged coordinate is \(h_i+h_j\), possibly zero.
Use this transported column, not a new all-ones column,
for \(hY1=0\) and the ordinary \(bY^j1=1/(j+1)\)
moments in the pivot and final contradictions. The
identities obtained by strict propagation are full
coordinate equalities, so pairing them with
\(\pi\mathbf1\) recovers precisely those transported
moments. These are the only inputs to both paid suffix
arguments. In particular the
exact \(\pi E_6\) is the annihilator of the descended
\(hP_3\) by rank, since the projected kernel has rank
one in \(E_6\). The terminal and penultimate original
living slots are kept when \(j<s-1\); their actual
\(b,\beta,h,Y\) values are unchanged. Thus both the
top/penultimate obstruction and the distinct Newton test
apply in the quotient. A column supported in the
quotient suffix can be lifted to the old suffix
containing both removed raw actors, by setting its
coordinate at \(i\) to zero and giving old \(j\) the
appropriately scaled pooled read. The actual moments
and the ordinary grade-six pure test are preserved.

RawTailBudget.lean checks the indicated protected
arithmetic. The whole transfer is a written operator
argument; no full rooted theorem for a quotient is asserted.
