# The 27- and 28-stage lower bounds at explicit orders seventeen and eighteen

Over every nonzero commutative unital coefficient ring, a strict
explicit Runge–Kutta method of denominator-cleared order at least
seventeen needs at least 27 stages, and one of order at least eighteen
needs at least 28. This strengthens the previous all-ring entries 26
and 27, respectively. The characteristic-zero and ordered-field entries
are unchanged. This is a mathematical proof with a native ERK8
dependency, not an end-to-end Lean theorem for either new ring bound.

More generally, let \(K\) be a field, \(m\ge0\), \(r\in\{17,18\}\)
and \((m+r)!\ne0\). Let \(\beta\) be an actual exact weighted
row through rooted size \(r\) for
\[
             \ell_m(P)=\frac1{m!}\int_0^1(1-X)^mP(X)\,dX .
\]
The last genuine nonzero entry of \(\beta\) has physical index at
least 27 for \(r=17\) and at least 28 for \(r=18\).
Integrals refer to formal polynomial primitives on the paid degrees.
This part does not require any original ordinary output.

## 1. The odd cutoff and the two separated applications

Trim the strictly explicit tableau after the last nonzero
\(\beta\)-entry, and denote its physical width by \(s\). Strictness
preserves every rooted read. Put \(C=\operatorname{diag}(A\mathbf1)\)
and \(Y=I-C\), with actual rooted numerical and pure spaces
\(E_j,F_j\) in grade \(j\) (size minus one). Assume first \(r=17\).
Shifted moments and the literal origin separate the model through
grade eight. In detail, a numerical zero with model \(P\) has
\(P(0)=0\), so \(P=XQ,\ \deg Q\le7\). The eight
clock tests against \(1,X,\ldots,X^7\) kill it by the
paid beta Gram of weight \(X(1-X)^m\). The highest factorial
index is \(m+16\). Consequently
\[
      \dim E_8=9+\dim F_8\ge18
\]
by the
[separated grade-eight theorem](../erk-written-separated-grade-eight-paid-first-provider/README.md).
That theorem requires only ordinary separated stage data and payment
of \(16!\). It is not a global ordinary-order assumption on \(A\).

Set \(\epsilon=[(m+1)\beta A-\beta Y\ne0]\) and
\(\eta=[c_s=1]\). Strict lastness and \(\beta_s\ne0\)
give \(\epsilon+\eta\ge1\). If \(\eta=1\), the literal \(e_s\)
is not in \(E_8\). Indeed its putative model \(P=XQ\) gives
\(\ell_m(X^aP)=\beta_s\) for \(a=0,\ldots,8\), by the paid
clock moments. Subtract consecutive equations to obtain the
eight tests with weight \(X(1-X)^{m+1}\) on \(Q\).
The beta Gram is invertible using factorials through \(m+17\).
It would give \(P=0\), contrary to \(\beta_s\ne0\).
Thus the augmented anchor \(H_8=E_8+K e_s\) when \(\eta=1\),
and \(H_8=E_8\) otherwise, has dimension \(\dim E_8+\eta\).
The augmentation requires \(s>1\), which already follows
from \(\dim E_8\ge18\).

The paid reverse flag at index seven annihilates \(H_8\) and
has dimension at least \(7+\epsilon\); this is the actual
two-seed flag in the
[zero-spare detector cutoff](../../lower-bounds/paid-beta/separated-pure/ZERO-OR-ONE-SPARE-DETECTOR-CUTOFF.md).
Its order payment is \(8+7+2=17\).
For an augmented terminal, \(A e_s=Y e_s=0\), so the same
annihilation includes \(e_s\). Therefore
\[
    s\ge \dim E_8+\eta+7+\epsilon\ge 26.
\]
If \(s=26\), each inequality is tight: \(\dim F_8=9\)
and \(\epsilon+\eta=1\).

Apply the published zero-spare cutoff with anchor \(g=8\).
The actual word budget is \(L=r-1-g=8\), prefix length
\(k=s-L-1=17\), and spare
\(s-\dim H_8-(L-1+\epsilon)=0\).
Here \(r-2=15\ge5\) and \(L\ge6\), so the optional
budget-five extension is not needed. The cutoff needs the
separate strict size bound on every reweighted row. The
common old weighted bound is
\[
  N_*=\lceil3(r-2)/2\rceil-2=21,\qquad k+1=18<N_* .
\]
It is valid for both weighted sizes 16 and 15 at their relevant
shifts, by the paid grade-five argument's preliminary count.
Thus all eight positive taps \(\beta A^a\), \(1\le a\le8\),
factor on \(E_8\) through the first 17 physical rows.

We now use separation on this *new* prefix, not an invariance
or a previously fitted pure rank from the full tableau. Exactness
makes the eight factor rows act on true profiles by
\(\ell_{m+1},\ldots,\ell_{m+8}\). If a prefix root-polynomial
combination had numerical value zero and polynomial \(P=XQ\),
all eight moments would vanish. The constant term of \(P\) is
again zero at the same retained physical origin. These moments
test \(Q\) against the basis \(1,(1-X),\ldots,(1-X)^7\) for
the weight \(X(1-X)^{m+1}\). The beta Gram again costs only
\((m+17)!\), so \(Q=0\). Hence the actual prefix separates
through grade eight. The separated theorem now applies a second
time, requiring a numerical dimension at least \(9+9=18\) in the
17 retained coordinates. This contradicts \(s=26\).

This is the specialization \(d=8,h=1\) of the published
[separated-surplus transfer](../../lower-bounds/paid-beta/separated-pure/SURPLUS-TRANSFER-AND-SPIKE-OUTPUT-CUT.md).
The argument above displays the actual rank and literal cut guards,
so no one-spare or later threshold branch has been substituted.

## 2. The actual even tap

For \(r=18\), the row \(\beta A\) is exact for \(\ell_{m+1}\)
through rooted size 17 by true unary extension:
\(\ell_m(JP)=\ell_{m+1}(P)\). The needed payment is
\(((m+1)+17)!=(m+18)!\). The row is nonzero, as its constant
read is \(1/(m+2)!\). Its last nonzero coefficient is strictly
before the original last nonzero coefficient of \(\beta\),
by the original strict triangular entries. The odd result forces
at least 27 rows through that earlier tap, and therefore at
least 28 through \(\beta\). This argument proves the weighted
case as well as the ordinary one.

## 3. The original denominator-cleared ring equations

Let \(R\) be a nonzero commutative unital ring. In the cleared
ordinary order-\(r\) equations, the size-\(r\) tall tree gives
\(r!\,\beta A^{r-1}\mathbf1=1\). Hence \(r!\) is a unit in
\(R\). Choose any maximal ideal \(\mathfrak m\) and reduce
coefficients to the field \(R/\mathfrak m\) by the unital
quotient map. Strictness and every cleared tree equation are
polynomial identities and survive this map, with the same
physical width. The factorial remains a unit, so the field
has characteristic zero or characteristic greater than \(r\).
Each tree factorial of size at most \(r\) divides \(r!\);
equivalently its own cleared equation already makes it a unit.
Thus these are precisely the ordinary integrated root-profile
identities for \(\ell_0\) over that field. The field bounds already
proved apply to the reduced tableau and hence to the original
width. Zero divisors, nilpotents, and output weights which become
zero in the residue field do not create additional assumptions.

Both new ordinary bounds remain valid without orderability.
No upper bound or real-domain stage minimum is changed.
