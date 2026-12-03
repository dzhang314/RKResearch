# The last true contrast requires six distinct later nonzero seed-tap pools

In the
[original divided-tail chart](../erk16-width25-seven-seeds-divided-tail-support/README.md)
of explicit width 25, ordinary order sixteen,
\(f_7=7,f_8=10\), seven reflected seed labels,
blind rank four, six true contrast labels, nine
nonzero signed \(yb\)-pools, true contrast origin
and actual quartic \(Q\), work in characteristic
zero or \(103\).
At the physically last true contrast the actual
reverse seed-tap pools \(A^{\mathsf T}d\), taken
separately by label, have at least six distinct
nonzero pools, including at least three of the
four active seed labels. Hence its physical
index is at most **18**. Moreover the original
partner \(P\) is nonzero and the eight active
physical seed rows all have nonzero actual
output weights. These are late structural
constraints, not an exclusion of the whole
original chart.

## 1. Original signed taps and the only possible three-node fallback

Write the actual pair, up to common scaling,
as \(Q=M_3(Y)(Y-\xi),\ P=\kappa M_3(Y)\),
with \(M_3\) on the three seed-only missing labels.
At each of the other four active seed labels,
\(Y-\xi\ne0\) and the actual pointwise relation is
\[
                        (y-\xi)\,yb=\kappa d .
\]
Let \(i\) be the last true contrast row, \(a=y_i\),
and for each seed label \(\alpha\) use the original
strictly later physical tap pools
\[
 D_a(\alpha)=\sum_{j>i,\ y_j=\alpha} A_{ji}d_j,
 \qquad
 B_a(\alpha)=\sum_{j>i,\ y_j=\alpha} A_{ji}y_jb_j .
\]
Only seed rows can contribute: later true
contrasts are absent, blind rows have both
factors zero, and the terminal has \(d=yb=0\).
The
[full \(E_8\) reverse port](../erk16-paid-physical-weak-ingress/README.md)
gives
\[
 \begin{split}
 \sum_\alpha D_a(\alpha)\alpha^k&=0
                                          &&(0\le k\le4),\\
 \sum_\alpha B_a(\alpha)\alpha^k
                  &=b_i I_{0,a}(Y^{k+1}) &&(0\le k\le5).
 \end{split}
\]
The first uses \(A^{\mathsf T}(dW)\) on the
\(d\)-zero receiver with \(\deg W\le4\);
the second uses the reverse primitive on
\(bY^{k+1}\), of degree at most six in
the clock. The actual \(a\ne0\) and \(b_i\ne0\).

Suppose all four active \(B_a\)-pools were
zero. The second rule would then be an
exact degree-five signed quadrature for
weight \(Y\) on \([0,a]\), supported on the
three missing labels. If at most two carried
nonzero coefficients, their monic hull
of degree at most two would have zero
moments through its degree, contradicting
the dilated \(Y\)-weighted Cauchy Gram.
Thus all three missing labels participate.
Their monic hull is orthogonal through
degree two and they are \(a\) times all
three roots of the fixed weight-\(Y\)
cubic \(C(X)=35X^3-60X^2+30X-4\).

## 2. The four beta evaluations cannot fit that fallback

The genuine monic degree-eight pool hull
after removing the contrast origin is in
the beta pencil with basis \((A,B,YB)\),
where \(A=J_6,B=J_7\) for weight \(Y(1-Y)\).
It would now have four known roots
\(a,a s_1,a s_2,a s_3\), where the \(s_i\)
are all three \(C\)-roots. Thus all four
three-by-three evaluation determinants
on those four rows would vanish.
Each has the exact factor \(a^3\), since
the re-expanded determinant needs three
different exponents of the evaluation
variable. The unnormalized degree is
at most 21.

Over the degree-two splitting field of
\(C\) at \(103\), the four divided
polynomials have degree 18, unit constant
and gcd one. The replay checks the rational
Rodrigues normalizations and the exact
geometric gcd. This excludes the fallback
directly at \(103\).

For characteristic zero, take an algebraic
solution of the rational necessary equations
if one exists, by the weak Nullstellensatz.
At a place over \(103\), the monic-normalized
\(C\)-roots are integral and their reductions
are distinct, nonzero, and not one. The
unit leading coefficients and the exact
degree bound give integrality of \(a\);
the unit constant terms after the exact
factor \(a^3\) is stripped give a nonzero
reduction. All reduced determinants then
vanish, contrary to the unit gcd. This
argument does not require integrality of
the unknown beta-pencil coefficients.

## 3. What the actual supports force

There is therefore some active label with
\(B_a(\alpha)\ne0\).
Since \((\alpha-\xi)B_a(\alpha)
=\kappa D_a(\alpha)\) on each active
label and \(\alpha-\xi\ne0\), both
\(\kappa\ne0\) and a nonzero
active \(D_a\)-pool follow. Its five
vanishing monomial moments force support
on at least six distinct seed labels by
Vandermonde. At most three of them are
missing, so at least three active labels
have nonzero signed taps. A nonzero pool
requires at least one actual strictly later
seed row with nonzero \(A_{ji}d_j\).
These six distinct seed rows and the later
terminal require seven different rows after
the last true contrast, giving index at
most 18. If all seven seed tap pools are
nonzero the same count gives at most 17.

Finally \(P=\kappa M_3\ne0\).
The four active labels have \(yb_i\ne0\)
at each of their two physical seed rows by
the same literal pointwise relation
and \(d_i\ne0\). In particular those labels
are nonzero in reflected orientation and
the individual actual \(b_i\)'s are nonzero.
This last conclusion is not a positivity
claim about their signed weights.

Run the exact standalone numerical check
with Python and python-flint:

    python3 replay.py
