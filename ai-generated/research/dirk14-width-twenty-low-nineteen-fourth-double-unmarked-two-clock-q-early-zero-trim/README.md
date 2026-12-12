# A genuine early reflected zero excludes the two-clock terminal line

**Exact scope.** Let an original real ordinary lower
triangular twenty-stage Runge–Kutta tableau of order
fourteen have the genuine rank tuple
\[
 (e_6,e_7,e_8,e_9,e_{10},e_{11},e_{12})=(12,14,15,16,18,19,20),
\]
\(f_5=4\), literal terminal clock \(c_s=1\) with
\(e_s\notin E_7\), and three-dimensional maximal
clock-invariant \(U\subset M_4\). Grade is rooted
size minus one, \(M_j=\operatorname{Ann}E_{13-j}\),
\(K=M_3\). Suppose the actual \(M_2\) generator
\(q\) uses exactly two numerical clocks. One is
the literal terminal clock; in reflected indexing
write the two clocks as \(0,\delta\), \(\delta\ne0\).

We show that the actual origin-local component
\(q_0\) of \(q\) is supported on exactly two raw
rows, agreeing through grade ten.
Normalize the original \(D_2=0\) by the legal
terminal-one correction below. Use the shifted
weight \(v-\lambda q_0\), where
\(\lambda=v_s/(q_0)_s\), and let \(r=Nq_0\)
in reflected indexing.
A nonzero shifted weighted zero at or before
the first nonzero \(r\)-row is impossible:
a causal repair would make a true
nineteen-stage order-fourteen tableau.
In every surviving case \(r\) starts at
the first physical proper raw weighted row,
of clock \(\delta\), and its precise ratio
to the original cubic defect there is
specified below. This is not an exclusion
of the remaining no-origin case, a
one-/three-clock \(q\), fifth rank three,
or the whole rank tuple.

## 1. True two-clock decomposition and the literal pair

In reflected chronology use \(Y=I-C\),
\(N\) the reversed transpose, \(v\) the
reversed weights. The
[marked fourth-double companion, §§1,4](../dirk14-width-twenty-low-nineteen-fourth-double-terminal-one-marked-fifth-four-complete/README.md)
proves that in this unmarked fifth-four
chart both \(K\) and \(M_2\) have nonzero
literal terminal evaluation. Its argument
uses the actual lower-grade products and
full \(E_{12}\), not a projected mark.
In particular \(q_s\ne0\).
Also \(v_s\ne0\) by immediate trim if
otherwise, and \(D_1=0\) by full \(E_{12}\).
Thus the actual last column is zero.
Use exactly the same legal \(D_2=0\)
normalization as in that companion,
preserving full order and all data
through grade twelve, including the
clock support of \(q\).
After the normalization \(q\) denotes
the genuine generator of \(M_2\),
**not** the now-zero defect \(D_2\).

Write \(q=q_0+q_\delta\) by actual
clock restriction. Since
\(Yq=\delta q_\delta\in K\), the
two independent local pieces span
\(K\). In particular \(K\) is invariant.
The actual nonzero \(d=D_3\) is
terminal-zero and hence proportional
to \(q_\delta\).
The [buried-weight result](../dirk14-width-twenty-low-nineteen-fourth-double-rank-three-buried-weight/README.md)
gives the exact reverse bands and
the proper support of the remaining
\(U/K\) clock: if that line were at
zero, \(L(Q(vx(x-a)(x-b)))\) would
vanish, contrary to the actual cut.
Here \(a,b\) are the first distinct
proper retained scalar witnesses,
\(Q\) the causal omitted projection
and \(L\) the quotient head slope.
In particular the origin-local
part of \(U\) is just
\(\mathbb Rq_0\); the extra proper
clock may coincide with \(\delta\).

At fifth rank four the original
clock advances give
\(E_5|_0=E_6|_0=\cdots=E_9|_0\) on
the whole zero fibre (equivalently
forward clock one), as in the
[terminal-core fold, §1](../dirk14-width-twenty-low-nineteen-fourth-double-terminal-core-fold/README.md#1-the-original-clock-trace-and-the-automatic-cubic-condition).
If \(f\in E_5\), the local covector
\(q_0\odot f\) kills \(E_5\) because
\(q_0\in K=\operatorname{Ann}E_{10}\)
and the true grade is \(5+5\).
By equality of the local traces,
it annihilates \(E_9\), hence is
in the local part \(\mathbb Rq_0\)
of \(M_4\). Therefore every actual
\(E_5\), and then \(E_9\), profile
is constant on the support of \(q_0\).
If there were \(m\) raws on that
support, their \(m-1\) independent
within-support differences would
be local in \(M_4\), of dimension
one there. Since \(q_0\) is nonzero
and kills the unit, \(m=2\).
The two actual rows agree even
through \(E_{10}\), because
\(q_0\) itself kills \(E_{10}\).
Their relative ordinary weights
are not assumed equal or of
any particular sign.

The true \(r=Nq_0\) lies in \(M_4\)
and is terminal-zero. In fact
\(r\notin K\): otherwise \(q_0\)
would kill grade-eleven unary
profiles since their inputs are
in \(E_{10}\). It already kills
grade-eleven nonunary profiles
because each of their positive
factors has grade at most ten
and agrees on the true pair.
That would place \(q_0\) in
\(M_2=\mathbb Rq\), impossible
since \(q_\delta\ne0\).
Thus an earliest \(r\)-row exists.

## 2. The actual trim if a zero-clock donor is early enough

Use forward indexing for the
physical edit. The same \(r\)
now denotes \(A^{\mathsf T}q_0\);
it vanishes at the terminal.
Let \(\widehat b=b-\lambda q_0\),
\(\lambda=b_s/(q_0)_s\ne0\).
Its last weight is zero. Because
\(Yq_0=0\), the actual shifted
primitive defects are
\[
     \widehat D_1=-\lambda r,\qquad
     \widehat D_2=0,\qquad
     \widehat D_3=d .
\tag{1}
\]
These identities use the normalized
original array and are not claims
of shifted rooted order. Restrict
to the leading principal nineteen
rows \(A_0,C_0\), and the retained
\(\widehat b,r\); the first two
identities persist because the
omitted shifted weight was zero.

Let \(t\) be the rightmost forward
index with \(r_t\ne0\).
An early weighted reverse zero
is precisely an original retained
row \(i\ge t\) with \(c_i=1\)
and \(\widehat b_i\ne0\).
Choose \(u=(\lambda/\widehat b_i)e_i\).
Thus \(\widehat b^{\mathsf T}u=\lambda\)
and \(Yu=0\). Set
\(\widetilde A=A_0+u r^{\mathsf T}\).
This is lower triangular since
the source ends at \(t\) and
the donor is at \(i\ge t\).
The actual clocks are unchanged
since \(r\) kills the unit. Its
true first two defects are zero:
the first by the \(b\)-moment of
\(u\), the second by its \(Yb\)
moment and (1).

Write \(Q(\Phi)=q_0^{\mathsf T}\Phi\)
for any original stage vector, and
\(P\Phi\) for its retained part.
A change of weights alone would
lose exactly \(\lambda Q(\Phi)\).
The following checks restore it
on **every** tree, not just the
scalar moment subsystem.

* **Through grade ten.** The old
  retained vectors are unchanged,
  since the source \(r\) kills
  \(E_9\). Their lost output is
  zero by \(q_0\in K\).
* **Grade eleven.** The new retained
  vector is exactly
  \(P\Phi+uQ(\Phi)\).
  For a unary root, its grade-ten
  input is unchanged and
  \(q_0^{\mathsf T}A=r^{\mathsf T}\)
  gives that error. For a
  nonunary root no factor has
  changed and the actual pair
  agrees, so \(Q(\Phi)=0\).
  The ordinary output is restored
  by \(\widehat b^{\mathsf T}u=\lambda\).
* **Grade twelve.** In the unary
  case, with input \(\Psi\) of
  grade eleven, the error is
  \(uQ(\Phi)+\widetilde A u\,Q(\Psi)\).
  For a product containing a
  grade-eleven factor the other
  positive grade can only be
  \(c\), so its error is
  \(C u Q(\Psi)=uQ(C\Psi)\);
  all other products are unchanged
  and killed by \(Q\).
  Thus in either case the
  ordinary and clock-weighted
  outputs of the grade-twelve
  vector have errors both equal
  to \(\lambda Q(\Phi)\).
  In fact \(Cu=u\), and the two
  exact adjoints give
  \[
     \widehat b^{\mathsf T}\widetilde A u
       =\widehat b^{\mathsf T}Y u=0,\qquad
     \widehat b^{\mathsf T}C\widetilde A u
       =\widehat b^{\mathsf T}Y u
          -\tfrac12\widehat b^{\mathsf T}Y^2u=0 .
  \]
  These are exactly the two
  lost reads since \(Q(C\Phi)=Q(\Phi)\).
* **Grade thirteen.** For a
  product containing a grade-twelve
  factor use the grade-twelve
  clock-weighted repair just
  paid. If its largest factor
  has grade eleven, the remaining
  positive grade is at most two,
  hence a scalar polynomial in
  \(c\) by the genuine \(C(2)\).
  The error \(uQ(\Psi)\) of that
  high factor is weighted at
  \(c=1\), exactly as is the
  removed output \(q_0\) on
  the actual pair. If all factors
  have grades at most ten,
  the retained product is
  unchanged and \(Q\) kills it.
  For a unary root on \(\Phi\)
  of grade twelve, the ordinary
  shift from the changed operator
  is \(\lambda r^{\mathsf T}P\Phi\).
  Any additional change from
  the changed grade-twelve input
  pairs against
  \(\widehat b^{\mathsf T}\widetilde A
       =\widehat b^{\mathsf T}Y\).
  Its error is zero by subtracting
  the two grade-twelve output
  matches. Therefore the total
  is exactly \(\lambda Q(A\Phi)\).

This yields real lower triangular
width nineteen and ordinary order
at least fourteen, contrary to the
[unrestricted width-nineteen proof](../dirk14-width-nineteen-original-complete-audit/README.md).
The donor subcase is therefore
impossible, regardless of the
signs of either raw weight in the
pair or the weights of any other
rows.

## 3. The remaining literal weighted-prefix restriction

Return to reflected indexing.
There is no nonzero shifted
weighted zero through the first
actual \(r\)-row. The first
nonzero shifted proper weight
is the first original proper
one (only clock zero was shifted).
By (1), its true \(D_2\) read
is exact and gives diagonal
\(\delta/2\), since all earlier
proper weighted inputs vanish;
the clock must be \(\delta\)
because \(d=\widehat D_3\)
is nonzero there and supported
on \(\delta\).

Call that actual proper row
\(\tau\). If \(r\) began
strictly before \(\tau\),
the whole shifted input
through its first nonzero
row would be zero and
\(\widehat D_1=-\lambda r\)
would fail. If it began
strictly after \(\tau\),
then no shifted weighted
zero would occur through
\(\tau\), and the two
defects at that row
would force both diagonal
\(\delta\) and \(\delta/2\).
Thus \(r\) starts exactly
at \(\tau\). Its paid
values there are
\[
             r_\tau=\frac{\delta\,\widehat v_\tau}{2\lambda},
       \qquad d_\tau=\frac{\delta^3\,\widehat v_\tau}{6},
       \qquad \frac{r_\tau}{d_\tau}=\frac{3}{\lambda\delta^2}.
\]
The entire preceding
shifted weighted prefix
is zero. This is a necessary
condition on the genuine
remaining tableau, not a
contradiction for all later
zero placements.

This source-only proof
requires no new arithmetic
or Lean run.
