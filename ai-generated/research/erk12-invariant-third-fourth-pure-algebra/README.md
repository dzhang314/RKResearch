# A true invariant third/fourth pure algebra cannot support real ERK12

**Result.** Let \(U\) be the largest clock-invariant
part of the actual \(F_6\) of an ordinary rooted
real order-twelve ERK tableau. If
\(F_3=F_4=U\) and \(\dim U\le5\), the tableau is
impossible. This gives an independent exit at the
protected real width-nineteen aligned full-spread
\((5,7)\), \((\dim L_4,\dim L_5)=(4,5)\) flags
with primal length \(r=4\) and \(f_3=3\).
No neutrality, adjoint length, marker pole,
or repeated-clock assumption is needed in that
application. The actual \(f_3=2\) alternative
and width nineteen as a whole are separate.

Here grade is rooted size minus one,
\(C=\operatorname{diag}(c)\), \(c=A\mathbf1\),
\(d=Ac-c^2/2\), and all localizations are on the
actual original abscissa fibres. Stage strictness
means \(A_{ij}=0\) whenever \(j\ge i\).

## 1. A genuine multiplicative pure core yields its support indicator

Since \(A F_3\subset F_4\), the assumed equality
makes \(A U\subset U\). The space is also
clock-invariant by definition, so the
coordinate projection of any \(u\in U\)
onto an entire numerical clock fibre remains
in \(U\) (spectral polynomial of \(C\)).
Let \(U^a\) denote this actual localized subspace.

For \(u,v\in U^a\), both localized vectors are
still genuine grade-three pure members since
\(F_3=U\). Their pointwise product is therefore
true pure at grade at most six. It is supported
on that same numerical clock, so its span is
clock-invariant inside \(F_6\); the maximality
of \(U\) puts the product in \(U^a\).
Different-clock products are zero.
Thus each \(U^a\) is a coordinatewise real
algebra, not assumed unital.

Let \(I_a\) be the actual support of this entire
subspace, i.e. the coordinates where some
member has a nonzero read. If it is nonempty,
take the sum of coordinatewise squares \(z\)
of any real basis of \(U^a\). By the just-proved
multiplicative closure, \(z\in U^a\); it is
positive on \(I_a\) and zero elsewhere.
Let \(z_1,\ldots,z_k\) be its distinct positive
coordinate values. The polynomial
\[
                       1-\prod_{j=1}^k(1-X/z_j)
\]
vanishes at zero and takes value one at each
\(z_j\). It is evaluated at \(z\) using only
positive powers and real linear combinations,
so no constant vector in the algebra is
presumed. It yields exactly \(\mathbf1^{I_a}\in U^a\).
For an empty fibre support the indicator is zero.

Consequently the vector equal to the original
\(c\) on the union of these supports, and zero
outside, lies in \(U\): it is
\(\sum_a a\,\mathbf1^{I_a}\).

## 2. The first nonzero outside clock is impossible

At most \(\dim U\) distinct clocks meet the support
of \(U\), because the nonzero localized \(U^a\)
are linearly independent subspaces on disjoint
coordinate sets. Original order twelve supplies
at least six distinct nonzero numerical clocks
with nonzero ordinary weights: if there were
only \(a_1,\ldots,a_m\) with \(m\le5\), the
ordinary scalar test
\(X\prod_{j=1}^m(X-a_j)^2\) of degree at most
eleven would have zero quadrature but positive
integral. Hence there is a nonzero actual
clock outside the support of \(U\).

Choose the first such physical coordinate \(i\).
Every earlier outside-core coordinate has
zero \(c\)-read by that definition. By strictness,
\((Ac)_i\) is therefore identical to its advance
on the vector \(c\) supported in \(U\)
constructed in §1. That advance lies in \(U\)
by \(AU\subset U\), and so is zero at \(i\).
But \(d\) is genuine grade-two pure and belongs
to \(F_3=U\), hence its \(i\)-read is zero as
well. Thus \(c_i^2/2=(Ac)_i=0\), contradiction.

## 3. Original \(r=4,\ f_3=3\) ingress

In the displayed protected width-nineteen
full-spread flags, the
[terminal/primal ledger](../erk12-nineteen-aligned-five-seven-terminal-alias-ranks/README.md#3-full-sixth-spread-with-genuine-fourth-rank-four)
gives \(f_4=3\), \(\dim U=7-r=3\),
\(F_6=U+wP_3(C)\), and at least six
effective primal head labels at \(r=4\).
For a genuine \(F_3\) member, its first
three clock marks remain in \(F_6\).
Any nonzero head coefficient of positive
degree would therefore first overflow to
degree four within those marks, impossible
on the six effective labels.
Thus the projection of actual \(F_3\)
modulo \(U\) has rank at most one.
If this rank were one and \(f_3=3\),
\(F_3\cap U\) would have rank two.
The escaping member and its clock advance
would add two independent rows modulo
\(U\) in \(F_4\) (their actual head
polynomials are nonzero constant and
linear). That would give \(f_4\ge4\),
contradicting the genuine rank.
Thus \(F_3\subset U\); the two dimensions
three give \(F_3=U\), and \(f_4=3\)
then gives \(F_4=U\).
Sections 1–2 apply.

This is a written causal and real algebra
proof with no numerical search or native
Lean assertion. The unrestricted real
interval remains **19–21**.
