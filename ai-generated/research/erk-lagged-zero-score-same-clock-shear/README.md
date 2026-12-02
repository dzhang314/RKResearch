# A zero-score same-clock shear with a one-advance refund

**Lemma.** Let \(A,b\) be any strict explicit real Runge–Kutta
tableau, \(c=A\mathbf1\), and use true rooted grade
(size minus one). Suppose \(i<j\) are equal-clock rows which
agree on all Butcher weight vectors through grade \(k\).
Assume the **actual** row/column pairings
\[
                         b_j=0,\qquad bA e_j=0 .
\]
Replace row \(j\) of the identity by \(\alpha e_i^{\mathsf T}
+\beta e_j^{\mathsf T}\), where \(\alpha+\beta=1\) and
\(\beta\ne0\), obtaining \(S\). Set
\[
                       A'=SAS^{-1},\qquad b'=bS^{-1}.
\]
The resulting tableau is strict with the same clocks. It has
the same **elementary weights** through order \(2k+4\), without
requiring quadratic interpolation of the two altered low-grade
reads. More precisely, the Butcher weight vectors are exactly
transported by \(S\) through grade \(2k+1\); the errors at
grades \(2k+2\) and \(2k+3\) lie respectively in
\(\mathbb R e_j\) and \(\operatorname{span}(e_j,A'e_j)\).
No vector equality at those last two grades is asserted.

For an originally aligned \(bA=b(I-C)\), the second
vanishing follows from \(b_j=0\), and alignment is preserved.
No nonzero clock premise is needed. This is a written general
profile identity; it is independent of any RK12 structure.

## 1. Strictness and the exact row-only product error

\(S\) is invertible lower triangular with \(S\mathbf1=\mathbf1\);
\(S^{-1}e_j=\beta^{-1}e_j\). The two equal clocks make
\(SC=CS\), where \(C=\operatorname{diag}(c)\). Conjugation
preserves strict lower triangularity, and
\(A'\mathbf1=S c=c\). The \(b_j=0\) condition gives \(b'=b\).
Also
\[
             b'A'e_j=bA S^{-1}e_j=\beta^{-1}bA e_j=0.
\]
For arbitrary numerical columns \(u,v\), their coordinatewise
product satisfies the exact identity
\[
 (Su)\odot(Sv)-S(u\odot v)
              =-\alpha\beta(u_i-u_j)(v_i-v_j)e_j .
\]
The unchanged rows have zero discrepancy, and at \(j\) the
formula follows by multiplying the two affine reads.
In particular there is no product discrepancy if either old
factor has equal \(i,j\) reads. Unary extension has the exact
linear conjugacy \(A'Su=SAu\), with no grade restriction.

## 2. The true rooted induction

For a rooted tree \(t\), denote its Butcher weight vector by
\(\Phi(t)\), and its altered vector by \(\Phi'(t)\). A leaf
has value \(\mathbf1\); unary extension \([t]\) applies \(A\);
rooted sum \(t\#u\) multiplies coordinates and adds grades.
These operations generate all rooted trees: for a root of
outdegree at least two, split its set of branch occurrences
into two nonempty lists. A grade-zero factor is just
\(\mathbf1\) and may be left out.

Induct on the grade for
\(\epsilon(t)=\Phi'(t)-S\Phi(t)\). Put \(d_*=2k+2\).

* Below \(d_*\), in a nontrivial product one factor has grade
  at most \(k\), so its old reads at \(i,j\) agree. Both
  error vectors of the factors are zero by induction.
  There is no new product error by §1, nor any extension
  error, because its actual child also has lower grade.
* At grade \(d_*\), an extension has an exact child. In a
  nontrivial product both factors have grade at most \(d_*-1\)
  and are exact; its only possible discrepancy is the
  displayed multiple of \(e_j\).
* At grade \(d_*+1\), an extension of a grade-\(d_*\) child
  introduces at most a multiple of \(A'e_j\). In a
  nontrivial product each factor has grade at most \(d_*\),
  so all existing errors are supported at \(j\); multiplying
  by the other numerical factor or combining them still
  gives only \(e_j\). The fresh product discrepancy also
  lies on \(e_j\). A product with a grade-zero factor is
  precisely the same profile and introduces no new error.

This proves the stated full grade ranges and does not silently use
an affine product rule for two possibly distinct grade-\((k+1)\)
factors. The actual \(b'\) kills both possible error directions.
Since \(b'S=b\), every elementary weight \(b'\Phi'(t)\)
through grade \(d_*+1\) equals \(b\Phi(t)\). In particular if
the old tableau has order at least \(2k+4\), the new one also
has that order. For aligned old \(bA=b(I-C)\), commuting \(S\)
with \(C\) gives \(b'A'=b'(I-C)\) exactly.
