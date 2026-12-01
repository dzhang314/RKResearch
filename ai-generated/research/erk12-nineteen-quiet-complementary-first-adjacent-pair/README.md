# The quiet complementary third honest stage is at least physical fourteen

**Result.** In the real fixed literal quiet complementary
rank-seventeen chart of the
[earliest rough-tap packet](../erk12-nineteen-quiet-complementary-earliest-rough-tap/README.md),
the remaining physical triple \((10,12,13)\) is impossible.
Consequently the third positive honest stage is at least
physical **14**. The argument does not assume \(AP\) is
honestly supported or that a specified late raw tap is zero.
It does not exclude the other width-nineteen chronologies.

Use the original normalized actual tableau, with \(P\) the
true grade-six honest \(p\)-indicator, positive honest
fixed clocks \(p,a,b_*,c_*,d_*\) in physical order and
indices \(10,12,13,16,17\) in this test.
The actual rough positions after first honest \(p\) are
exactly physical11,14,15. Write \(\rho=c_{11}\)
and \(B_+\) for the monic hull of the distinct actual
14,15 rough clocks. They are all true head labels with
nonzero \(s\)-read, and are numerically distinct from
the four fixed honest labels other than \(p\), as in
the [packed-donors packet](../erk12-nineteen-quiet-complementary-packed-donors/README.md).
This includes the proof that the only possible affine
missed rough fixed root already precedes \(p\).
The rough clocks are not reduced in the fixed arithmetic.

Use \(G_p=D/(X-p)\), and the fixed cubics \(C_a,C_b\)
with their actual comparison values \(C_{p,r}(z)\) from
that packet. Both cubics have degree three and are
coprime by its exact replay. Set
\[
  \mu=(b_*-p)/(a-p),\qquad
  D_2=C_b-\mu C_a,\qquad H=(X-b_*)(X-c_*)(X-d_*).
\]
Here \(D_2\) is nonzero of degree at most two because
the leading coefficients of the two fixed cubics have
ratio \(\mu\). The genuine comparison cubics \(P_{p,a}\),
\(P_{p,b_*}\) have the same coefficient relation at
degree three by the paid reverse leader law:
\([X^3]P_{p,b_*}=\mu[X^3]P_{p,a}\).
This law uses only the genuine reverse \(m=0,\ldots,3\)
marks, not a primal head degree guess.

## 1. Actual rough numerator and difference of the compared rows

The genuine \(s\odot AP\) Cauchy row, including all
three actual rough labels after \(p\) whether or not each
residue vanishes, has the exact form
\[
                  N/[\,G_p(X)(X-\rho)B_+(X)\,],
                  \qquad \deg N\le3 .
\]
This is the same true \(AP\in E_7\) with three moments
against \(sP_2\), with zero earlier rough reads by
strictness and \(s_{18}=s_{19}=0\). Its honest descendants
give \(N(z)=s_{i_z}U_1(z)G_p'(z)(z-\rho)B_+(z)\).
Both comparison polynomials vanish on actual rough 14,15
by strictness of their literal compared rows and the
nonzero raw \(s\)-reads. Hence
\[
      Q_a=P_{p,a}/B_+,\qquad Q_b=P_{p,b_*}/B_+
\]
are polynomials of degree at most one. By the genuine
cubic leader relation, \(q=Q_b-\mu Q_a\) is a constant,
including if the original cubic leaders happen to vanish.

By matching their true later honest reads in the
Cauchy formula, the polynomial \(U=-N Q_a\), of
degree at most four, has value \((z-\rho)C_a(z)\)
at each of the four fixed \(G_p\) roots. Therefore
\[
                      U=(X-\rho)C_a+\alpha(X-a)H
\]
for a real \(\alpha\); the nonzero scale of \(G_p\)
is absorbed into \(\alpha\).
Similarly \(V=-Nq\) has degree at most three and
has values \((z-\rho)D_2(z)\) at the three realized
later honest \(b_*,c_*,d_*\), giving
\[
                      V=(X-\rho)D_2+\beta H .
\]
These identities only cancel \(B_+(z)\ne0\) at
honest labels established distinct from both raw
labels, and use scalar \(F'(z)=z(z-p)G_p'(z)\)
exactly as in the earlier comparison.

The constant \(q\) is nonzero. If it were zero,
the last three fixed values would give
\((z-\rho)D_2(z)=0\) at \(b_*,c_*,d_*\), whereas
they are distinct from \(\rho\) and a nonzero
quadratic cannot vanish at all three.
Thus \(U=(Q_a/q)V\), with \(Q_a/q=L\in P_1\).
Rearranging the two exact identities gives
\[
       (X-\rho)(C_a-LD_2)
          =\bigl(\beta L-\alpha(X-a)\bigr)H .
\]
At the **actual** \(\rho\), \(H(\rho)\ne0\)
by the earlier head separation, so the affine
polynomial in parentheses vanishes at \(\rho\).
Cancel \(X-\rho\) to conclude
\[
                            C_a=L D_2+\lambda H
\]
for a real \(\lambda\).

The coefficient columns of \(C_a,XD_2,D_2,H\)
are independent for every fixed orientation,
by the exact replay below. This contradicts
the last identity and excludes \((10,12,13)\).
Together with the other two possibilities for
\(i_{b_*}=13\) already excluded, it proves
the stated physical14 cutoff.

## 2. Finite fixed arithmetic

[replay.py](replay.py) uses the fixed rational
cardinal polynomials and construction of
\(C_a,C_b\) from the
[packed-donors replay](../erk12-nineteen-quiet-complementary-packed-donors/replay.py).
It computes the four columns in ascending degree,
with this order:
\(C_a\), \(XD_2\), \(D_2\), \(H\).
All 60 ordered assignments of distinct
\(p,a,b_*\) give nonzero \(4\times4\) determinants
at the complete split prime 181; their product
is **87**. The independent split at 479 also
gives 60 nonzero determinants, product **61**.
All evaluation/interpolation denominators are
verified units. At either prime \(D/132\) is
monic over the localization and its roots
reduce separately at any extending place,
covering every original real orientation.
No varying actual rough clock occurs in
the determinant.

The genuine grade, support, and cancellation
arguments are written; this is not a new
native lower-bound theorem or an unrestricted
width-nineteen exclusion.
