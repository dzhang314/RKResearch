# An early rational accessory cannot sustain the ERK12 two-head one-escape chart

**Result.** Work at strict real width nineteen and ordinary rooted order
twelve. Suppose that actual \(f_5=5,f_6=6,r=2,f_4=4\), and
\(\ell=bA-b(I-C)\) has at least seven active numerical labels.
Let \(W=\operatorname{Ann}(E_6)\). In the noncyclic one-escape
case \(W=\sigma P_5,\ \ell=(C-\eta I)\sigma\), there is no
tableau if the actual normalized accessory \(\sigma\) belongs
to \(L_3\). This includes an accessory first entering at
grade two or three, and does not assume anything about the
number or weights of the original pole peers. First surplus
at grade four and the localized one-escape form are separate.
The real stage interval stays **19–21**.

Grades are rooted sizes minus one. Write \(P_j\) for real
polynomials of degree at most \(j\), \(J\) for the primitive
from zero, \(C\) for the actual abscissa diagonal and \(b\) for
the original ordinary weights. Use the
[true grade-four head and rational fit](../erk12-nineteen-minimal-sixth-r2-one-escape-quiet-tail/README.md#2-true-off-exception-fits-and-the-rational-exclusion):
\[
       F_4=U+\mathbb R h,\qquad
       F_5=U+hP_1,\qquad F_6=U+hP_2,\qquad
       \dim U=3,\quad CU\subset U .
\]
The actual \(E_j\) for \(j=4,5,6\) are \(P_j(c)+F_j\).
The one-pole normal form and its genuine-grade assertion are
[proved here](../erk12-nineteen-minimal-sixth-noncyclic-one-escape/README.md#1-the-accessory-normal-form-and-true-grade-guard).
In particular they identify the normalized \(\sigma\) used
here when an accessory first enters in \(L_2\) or \(L_3\).

## 1. The true grade-eight square removes the pole from the head fit

Off the pole, \(U\) is zero on every \(\ell\)-active physical
site, and
\[
                   h_i=\frac{P(c_i)}{c_i-\eta},\qquad
                    0\ne P\in P_5 .
\]
The cited fit establishes this by the actual products
\(\ell\odot U,\ell\odot h\in W\); no equal-weight or
unequal-clock hypothesis for the original tableau is needed.
Two offpole \(\ell\)-active peers at a common clock would
have identical local \(E_6\) reads, producing a prohibited
localized row of \(W\). Thus all individual \(\ell\)-active
clocks are distinct. The true \(\ell P_{10}{\boldsymbol1}=0\)
moments require at least twelve of them. Also
\(\sigma P_{11}{\boldsymbol1}=0\): subtract a polynomial's
value at \(\eta\), divide by \(X-\eta\), and use
\(\sigma{\boldsymbol1}=0\) and the true \(\ell\) moments.
At least one \(\sigma\) clock pool is nonzero, since each
offpole \(\sigma\)-active site has no active peer at its
clock. Vandermonde then gives at least thirteen distinct
\(\sigma\)-active labels, even before deciding whether its
pole reads are individually nonzero.

The early accessory is essential: it gives exactly
\[
          L_3=\sigma P_3,\qquad L_4=\sigma P_4 .
\]
For the lower inclusions, use \(\sigma\) and the
genuine \(\ell P_2,\ell P_3\) marks. For the upper
inclusions, for \(j=3,4\) any \(q\in L_j\) and its
true \(qC^{5-j}\) belong to \(L_5\subset W\).
Polynomial comparison on the at least thirteen
distinct labels forces \(\deg(q/\sigma)\le j\);
the quotient here means the coefficient polynomial
in \(W=\sigma P_5\), not division at quiet entries.

In particular the following are actual numerical equalities:
\[
 \begin{aligned}
 E_7&=E_6+CE_6=P_7(c)+U+hP_3(c),\\
 E_8&=E_6+CE_6+C^2E_6=P_8(c)+U+hP_4(c).
 \end{aligned}
\]
For the first sum its exact annihilator is
\(\{q:q,qC\in W\}=\sigma P_4\); for the second it is
\(\{q:q,qC,qC^2\in W\}=\sigma P_3\), by the same
polynomial comparison. The displayed sums are genuine
at the indicated grades, and the genuine \(L_4,L_3\)
supply the opposite inclusions. No scalar-model
uniqueness at grade seven or eight is used.

The true product \(h^2\) has grade at most eight.
In its expression \(h^2=p_8(c)+u+hQ_4(c)\) using the
second room, the scalar summand \(p_8\) may be nonzero.
Nevertheless on all twelve or more distinct offpole
active clocks, multiplication by \((c_i-\eta)^2\)
gives the polynomial equality
\[
        P^2=(X-\eta)^2p_8+(X-\eta)P Q_4 .
\]
Both sides have degree at most ten, so it is an identity.
At \(X=\eta\) it says \(P(\eta)=0\). Set
\(G=P/(X-\eta)\in P_4\), nonzero. This proves \(h_i=G(c_i)\)
at all offpole \(\sigma\)-active sites.

Now \(\sigma\odot(h-G(c))\) and each \(\sigma\odot u\),
\(u\in U\), are supported on the physical pole fibre.
They annihilate actual \(E_4\) by grade \(3+4+4\le11\).
The local restrictions of \(E_4\) and \(E_6\) coincide
on each single clock: their scalar part is the constant,
and \(U+hP_2\) restricts there to the same space as
\(U+\mathbb R h\). Thus those rows belong to \(W\), which
has no nonzero single-clock row. It follows that at
every \(\sigma\)-active site, including every potential
pole peer, \(U\) vanishes and \(h_i=G(c_i)\). Again any
two active peers at one clock would now have identical
local \(E_6\) reads, impossible. There are at least
thirteen **individually distinct** active physical sites.

## 2. The actual quiet model has only two or three live labels

The true \(b\odot u\) for each local component \(u\)
of invariant \(U\) is in \(W\) and localized, so it
is zero. Thus \(U\) needs at least three distinct
\(\sigma\)-quiet, \(b\)-zero physical coordinates.
Also \(b\odot h\in W\) makes \(h\) zero on each quiet
living site. At every quiet \(b\)-zero site other than
physical origin, the literal axis is in \(E_6\),
is anchored, and has all zero ordinary \(P_5\) reads.
Its scalar model is zero (or use the grade-six
anchored separation), hence it is a localized member
of \(F_6\), and so is in \(U\).
We may therefore clear \(g=G(c)-h\) on all those
quiet raw axes using actual grade-four \(U\).
The resulting \(g\) still has model \(G\).
It is zero on every active site, has value \(G(c_i)\)
at quiet living sites, and retains the actual origin
value \(G(0)\) if that origin is quiet.

Let \(q\) be the number of distinct quiet living labels
where \(G\ne0\), and \(Q\) the monic product of their
linear factors. There are at most three, by thirteen
active sites and three quiet raw support coordinates
of \(U\). The true scalar tests of \(g\) against
\(P_7(c)\) show \(GQ\perp P_{7-q}\) for \(dX\).
If \(q\le1\), the permitted test \(GQ^2\) gives zero
versus \(\int_0^1 G^2 Q^2>0\), impossible.

If \(q=2\), the nonzero \(GQ\) has degree at most six
and is orthogonal to \(P_5\), so is a multiple of
fixed shifted Legendre \(L_6\). In particular \(G\)
has degree four, there are two distinct nonzero living
mismatches and \(G(0)\ne0\), since \(L_6(0)=1\) and all
six roots are simple. Physical origin must be quiet,
since \(h_1=0\) at a genuine pure. It must be raw,
not a third quiet living label, and is distinct from
the raw support of anchored \(U\). The count therefore
saturates \(13+3+1+2=19\), and each mismatch is a single
physical coordinate. At the *first* such mismatch
\(x\), \(Cg\) is zero on all strict predecessors:
it kills the physical origin and no other \(g\)
support is earlier. Its grade-six advance is exact
at that quiet living stage, since \(F_6\) is zero
there. Hence \(J[XG](x)=0\).
The two ordered omitted roots \(x,y\) of \(L_6\)
leave the other four roots defining \(G\), up to scale.
The split-prime nonvanishing in §4 excludes this.

If \(q=3\), the count saturates \(13+3+3=19\). The
three quiet living mismatch stages really are single
physical sites. All other quiet coordinates are raw
axes of \(U\), none of which is physical origin.
If \(G(0)\ne0\), the origin is quiet, hence is one
of the three living mismatch stages. If \(G(0)=0\)
the origin, living or not, contributes no nonzero read
to \(g\). Thus in either case the known nonzero
\(F=GQ\) is anchored, with
\[
        F/X\perp P_4\quad(X\,dX),\qquad
        F/X\in P_6.
\]
It is a multiple of the fixed shifted Jacobi \(J_5\),
or of \(J_6+\tau J_5\), with weight \(X\,dX\).
In either case \(\deg G\ge3\), since otherwise the
nonzero \(F/X\) would pair positively with itself
in \(P_4\). On the active rows, \(F(c)=hQ(c)\);
on each quiet living row this is also true since
\(Q(c_i)=0=h_i\). On the remaining quiet raw axes
a correction inside \(U\) yields the actual
\(F(c)\in U+hP_3(c)\).

If \(G(0)=0\), \(g\) itself is zero on all strict
predecessors of the first mismatch \(x\ne0\), and its
true advances \(Ag,A(Cg)\) through grades five and
six are exact at \(x\). Thus \(J[G](x)=J[XG](x)=0\).
Here \(G/X\) is a degree-at-most-three factor of
\(F/X\), with \(x\) an omitted root, so the
[fixed/pencil two-primitive gate](../erk12-eighteen-tight-reverse-all-live/README.md#two-paid-primitives-of-an-actual-factor-of-the-origin-model)
excludes this case.

## 3. The actual grade-seven read when the origin is living

It remains that \(q=3,\ G(0)\ne0\). The three quiet
living stages are physical origin, and two stages of
distinct nonzero clocks \(x,y\) in that **physical**
order, not necessarily ordered numerically.
Write \(R_j(z)=J[X^jG](z)\). At \(x\) strictness and
the true grade-six advance of \(Cg\) give \(R_1(x)=0\).
At \(y\) that advance has the single nonzero donor
\(x\), so \(A_{y,x}\,xG(x)=R_1(y)\), where \(A_{y,x}\)
denotes the actual corresponding physical tap.
The genuine grade-seven pure
\[
                         f=A(C^2g)-R_2(c)
\]
therefore reads
\[
             f_x=-R_2(x),\qquad f_y=xR_1(y)-R_2(y).
\]
It has *not* been set to zero at either stage.

By the exact \(E_7\) room, express
\(f=p(c)+u+hV(c)\), \(p\in P_7,V\in P_3,u\in U\).
The \(u,hV\) are genuine pures at this grade.
Anchoring and ordinary \(P_4\) tests of \(f\)
give \(p(0)=0,\ p/X\perp P_4\) for \(X\,dX\).
On \(x,y\), where \(U,h\) are zero, \(f=p(c)\).
If \(F/X\) is fixed \(J_5\), the same fixed
ordered-root test as above excludes \(R_1(x)=0\)
with \(G\) of degree three. Otherwise
\(F/X=G(X)(X-x)(X-y)\) is a genuine \(J_6\)
pencil. Since adjacent \(J_5,J_6\) are coprime,
\(J_5(x),J_5(y)\ne0\). Evaluating \(p\) at \(x,y\),
the \(F\) part of the two-dimensional anchored model
vanishes at both; the two remaining reads are in
the ratio \(xJ_5(x):yJ_5(y)\). Thus the second
necessary gate is
\[
       xJ_5(x)\bigl(xR_1(y)-R_2(y)\bigr)
                         +yJ_5(y)R_2(x)=0 .
\]
This conclusion uses the actual grade-seven pure
\(f\) and its true moment grade \(7+4=11\),
not a formal extension of grade-six exactness.

## 4. Exact arithmetic and scope

The two fixed polynomials split at the following
primes with full degree and simple, nonzero roots:
* shifted Legendre \(L_6\) modulo 193:
  \(37,47,51,143,147,157\). The product of the 30
  ordered \(J[XG](x)\) residues is \(172\).
* shifted Jacobi \(J_5\) modulo 2267:
  \(412,790,1234,1300,1419\). The product of the 20
  ordered residues is \(809\).

In both tests \(G\) is the monic product of the
roots other than \(x,y\). At any place over the
displayed prime, the roots are integral after
inverting the lead; their reductions are
distinct because the reduced polynomial is
square-free. The integral denominators are
units at both primes. This exhausts all
ordered characteristic-zero choices, not just
one chosen embedding.

For the variable pencil use the exact polynomial
\[
  K_x(T)=\frac{J_5(x)J_6(T)-J_6(x)J_5(T)}{T-x}.
\]
Since \(x\ne y\), \(D=K_x(y)=0\). In the replay
take \(G(T)\) as the polynomial quotient of \(K_x(T)\)
by \(T-y\); at \(D=0\) it is exactly the required
quartic up to a nonzero scale, with lead
\(\operatorname{lc}(J_6)J_5(x)\ne0\).
After removing only powers of the nonzero \(x,y\)
from the two primitive gates, take the primitive
integer polynomials
\[
 A=\operatorname{prim}(R_1(x)/x^2),\qquad
 B=\operatorname{prim}\bigl([xJ_5(x)(xR_1(y)-R_2(y))
                       +yJ_5(y)R_2(x)]/(xy)\bigr).
\]
The bidegrees of \(D,A,B\) are \((5,5),(9,4),(11,9)\).
The exact resultants with \(D\) in \(y\) have
degrees \(65,100\) in \(x\); their gcd over
\(\mathbb Q\) is proportional to \(J_5(x)^5\).
Equivalently, divide them exactly by \(J_5^5,J_5^9\)
and take primitive parts of degrees \(40,55\).
Modulo 13 their degrees are preserved, leading
coefficients \(5,6\), and resultant \(11\).
There is no common solution with \(J_5(x)\ne0\).
A possibly dropped \(y\)-degree at an individual
\(x\) cannot defeat the necessary direction of
elimination: a common finite \(y\) root still
annihilates the specialized Sylvester determinant.
Neither \(x=1\) nor \(y=1\) was divided out.

Run `python3 replay.py` for the characteristic-zero
resultants and the split-prime checks.
[EarlyRationalAccessory.lean](EarlyRationalAccessory.lean)
checks the modular fixed inventories and the
mod-13 quotient Bézout identity on stock Lean.
The exact graded tableau and polynomial comparison
arguments are written, not a native width-nineteen
order theorem.
