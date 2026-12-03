# The true rank-one sixth fit cannot survive in the fifteen-seed double advance

Let an original strict explicit 25-stage tableau have ordinary order
sixteen over a field \(K\) with \(16!\ne0\). Use rooted grades equal
to size minus one, and let \(F_j\) be its original pure space. Suppose
\[
            (f_5,f_6,f_7,f_8)=(5,7,8,10),\qquad f_j=\dim F_j,
\]
and the original reflected quadratic seed
\(d=2A^{\mathsf T}(yb)-y^2b\), \(y=1-A\mathbf1\), has exactly
fifteen physical rows with fifteen distinct labels. Then its
**actual sixth fit cannot have rank one**. This holds in every
paid field, with no origin, contrast, blind-rank or scalar
resultant hypothesis.

## The invariant kernel, not the ambient blind carrier

The [paid fifteen-seed reduction](../erk16-width25-fifteen-seed-double-step-coverage/README.md),
Section 1, gives the actual sixth fit
\[
                    dw=dQ(y),\qquad ybw=dP(y),\qquad
                         \deg Q\le6,\quad \deg P\le5 .
\]
Its kernel \(U=F_6\cap\mathcal H\) is exactly the kernel of
restriction to the original physical seed; this uses the genuine
\(F_7\)-vanishing at every live zero-seed coordinate and purity at
the original origin and for the \(b\)-mass. Here \(\mathcal H\)
denotes the compensated nonorigin blind carrier. The projection
onto \(Q\) is injective on fit pairs. Suppose the fit has rank
one, and choose an actual nonzero \(Q\) on this line. Then
\(\dim U=7-1=6\).

Write \(C=\operatorname{diag}(A\mathbf1)\).
The one-dimensional grade-seven step is
\(F_7=F_6+CF_6\), since a clock-invariant \(F_6\) would charge
three extra directions into \(F_7\) by the paid outgoing gain.
On the fifteen original seed labels the seventh restriction
is consequently spanned by \(Q\) and \((1-Y)Q\).
These are independent at those labels: a nontrivial affine
multiple of \(Q\) is a nonzero polynomial of degree at most
seven, so cannot vanish at all fifteen distinct values.
Hence the seventh restriction has rank two, and its kernel
also has dimension \(8-2=6\). It contains \(U\), so equals \(U\).
For \(u\in U\), the actual \(Cu\in F_7\) vanishes on every
seed coordinate. Thus \(Cu\in U\). There is no need to
assert that the entire \(\mathcal H\) belongs to \(F_6\)
or \(F_7\).

Apply the
[paid native outgoing Hermite theorem](../erk-native-paid-forward-primitives-and-hermite/README.md),
\(\texttt{clock\_invariant\_outgoing\_of\_paid\_order}\),
to the **actual invariant subspace \(U\subseteq F_6\)**
at \(j=6\). Its strict-causality input is the original
strict lower-triangular \(A\), its paid units through sixteen
follow from \(16!\ne0\), and \(j+1=7\le16\).
The ambient pure spaces are the original \(F_6,F_7\):
one literal \(A\) advance from \(F_6\), and all polynomial
primitive defects of degree at most six, lie in \(F_7\).
The required grade-six polynomial separation holds:
if \(R(c)\in F_6\) for \(\deg R\le6\), its pure products
with \(c^k\), \(0\le k\le6\), have zero output and cost
at most \(6+6+1=13\). Ordinary scalar exactness makes
these the seven unweighted Cauchy moments of \(R\).
Their invertible matrix \(1/(i+k+1)\) forces \(R=0\).
Clock invariance of \(U\) was shown above, not assumed for
\(\mathcal H\) as a replacement. Also all vectors in \(U\)
vanish at every seed coordinate, so the actual fifteen
distinct seed clocks give at least fourteen different
nonzero forward clock blocks on each of which the constant
one is not a read of \(U\). These supply the failed blocks
for the underlying nodal gain (only three are needed).
Consequently
\[
                         f_7\ \ge\ \dim U+\lfloor(6+1)/2\rfloor
                             \ =\ 9 .
\]
This contradicts the original \(f_7=8\). In particular the
earlier two-contrast and repeated-last subcases are not
needed for this rank-one closure.

This is a written application of the pinned native Hermite
lemma, not a separately compiled Lean endpoint or a new
unconditional stage-count bound.
