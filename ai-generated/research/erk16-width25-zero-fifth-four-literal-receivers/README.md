# The four literal receivers exclude the width-25 zero-fifth chart

Let \(K\) be a field with \(16!\ne0\), and let a strictly explicit
width-25 tableau have ordinary rooted order sixteen. Write \(F_j\)
for its original pure space in rooted grade \(j\) (size minus one)
and \(f_j=\dim F_j\). Then it is impossible to have
\[
                   (f_5,f_6,f_7,f_8)=(5,6,8,10)
                   \quad\text{and actual fifth fit of rank zero}.
\]
This covers all original seed multiplicities and origin types:
neither ordered coefficients nor a singleton, origin, weight, or
earlier-blind hypothesis is added. It is a written exclusion for
this tuple and fit, not an unrestricted 25-stage exclusion.

## 1. One fixed blind carrier limits all four original reads

Put \(c=A\mathbf1\), \(y=1-c\), \(C=\operatorname{diag}(c)\),
and \(d=2A^{\mathsf T}(yb)-y^2b\).
The [original lower-middle census](../erk16-width25-full-eighth-lower-middle-census/README.md)
gives at least seven numerical labels on physical \(d_i\ne0\) rows.
The [zero-fifth structure](../erk16-width25-single-step-zero-fit-seven-seeds/README.md),
before its final seven-label specialization, gives the following
three simultaneous properties:
* \(\mathcal H\) is the span of eight **literal** blind axes.
  No seed row or physical origin is among these axes.
* \(U=F_7\cap\mathcal H\) has dimension seven.
* \(F_8=\mathcal H+\operatorname{span}\{w,Cw\}\), with the two
  seed reads of \(w,Cw\) independent.

Let \(\mathcal N\) be the complement of the blind positions in
the original physical stages, and \(\Pi_{\mathcal N}\) its
coordinate restriction. The third property and literal support
give \(\dim\Pi_{\mathcal N}F_8=2\). In addition \(AU\subset F_8\)
by the actual paid unary grade law. Pick any \(u\in\mathcal H
\setminus U\); then \(\mathcal H=U+Ku\), so
\[
            \Pi_{\mathcal N}(F_8+A\mathcal H)
                      \subseteq \Pi_{\mathcal N}F_8
                                     +K\Pi_{\mathcal N}(Au).  \tag{1}
\]
This is a **single common image** of dimension at most three,
prior to choosing any scalar polynomial.

The physical origin is in \(\mathcal N\) with reflected clock
one. There are at least four distinct other numerical labels
in \(\mathcal N\), because all of the at least seven distinct
seed labels occur in \(\mathcal N\). Scan \(\mathcal N\) in
strict physical order, recording a label different from \(1\)
only at its first occurrence. Let \(i_1<i_2<i_3<i_4\) be the first four
recorded original positions, and \(a_j=y_{i_j}\). These four
labels and \(1\) are pairwise distinct, but there is **no**
assumption on their numerical order. For each \(j\le4\), every
position of \(\mathcal N\) strictly before \(i_j\) has
label in \(\{1,a_1,\ldots,a_{j-1}\}\). This includes any
earlier mate of the origin, any earlier repeated seed label,
and any extra row sharing an already encountered label.
A new label on an extra row is recorded exactly like any other.

## 2. Chronological masks produce four independent primitive reads

Define
\[
                  W(Y)\coloneqq (Y-1)\prod_{j=1}^3(Y-a_j)
\]
and take \(f(Y)=W(Y)p(Y)\) for an arbitrary polynomial
\(p\) of degree at most three. For each of the four selected
rows, strictness and the preceding label property show that
every contribution of \(f(y)\) from a column in \(\mathcal N\)
to \((Af(y))_{i_j}\) is zero. Thus if \(h_f\) is the
restriction of \(f(y)\) to the eight blind positions
extended by zero on \(\mathcal N\), **the same** original
vector \(h_f\in\mathcal H\) satisfies
\[
                         (Af(y))_{i_j}=(Ah_f)_{i_j}
                                           \qquad(1\le j\le4). \tag{2}
\]
Blind positions that lie after a receiver cause no problem:
the corresponding actual entries of \(A\) are zero for that
receiver; the vector \(h_f\) is not redefined from row to row.

For these tests \(\deg f\le7\). The
[native paid primitive law](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean)
puts the vector
\[
              Af(y)-\left(\int_{y_i}^1 f(Y)\,dY\right)_i
                                      \quad\text{in } F_8 .
\]
Indeed apply it to the polynomial \(f(1-X)\) in the true
forward clock \(X\); its primitive from zero to \(c_i\) is
the displayed coefficientwise reflected primitive.
Combining (1) and (2), the four-entry column of primitive
values \(\bigl(\int_{a_j}^1 Wp\bigr)_{j=1}^4\) lies in
the restriction to \(i_1,\ldots,i_4\) of one subspace
of dimension at most three.

But this primitive map on the four-dimensional space of
polynomials of degree at most three is injective. In its
kernel, set \(P(Y)=\int_Y^1 W(Z)p(Z)\,dZ\). Then
\(\deg P\le8\), while \(P\) vanishes at the five distinct
labels \(1,a_1,a_2,a_3,a_4\). Its derivative
\(P'=-Wp\) also vanishes at \(1,a_1,a_2,a_3\).
For each of these four roots, factoring once and evaluating
the derivative gives a second factor of the same linear
polynomial. Thus \(W^2(Y)(Y-a_4)\) divides \(P(Y)\).
Its degree is nine, so \(P=0\), and \(P'=-Wp\) gives
\(p=0\). The antiderivative uses only the units \(1,\ldots,8\).
Rank four contradicts the common three-dimensional image.

## An ordered determinant cross-check, not used above

For an ordered field, let \(x_0<\cdots<x_4\) be the five
labels numerically sorted. Subtract consecutive primitive
values along these endpoints, with known value zero at
the anchor \(1\). This is an invertible change of the
four rows, by telescoping from the anchor. In each successive
interval choose a sign \(\epsilon_j\) to make \(\epsilon_j W\)
the product of the four linear distances to its roots.
The determinant of its rows of moments against \(1,Y,Y^2,Y^3\)
is the polynomial box integral of
\(\prod_j\epsilon_j W(X_j)\prod_{i<j}(X_j-X_i)\),
by multilinearity and the Vandermonde formula.

Set \(\Delta_j=x_j-x_{j-1}>0\) and
\(X_j=x_{j-1}+\Delta_j t_j\).
For a root \(r\le x_{j-1}\) its distance is
\((x_{j-1}-r)+\Delta_j t_j\); for \(r\ge x_j\) it is
\((r-x_j)+\Delta_j(1-t_j)\). Also
\[
       X_j-X_i=(x_{j-1}-x_i)+\Delta_j t_j+\Delta_i(1-t_i)
                                               \qquad(i<j).
\]
Every factor has nonnegative coefficients as a sum of
products in \(t_j,1-t_j\), with some positive coefficient.
Each monomial product integrates to a product of positive
beta fractions \(a!b!/(a+b+1)!\), and the box Jacobian
\(\prod_j\Delta_j\) is positive. Hence the determinant is
nonzero without an intermediate-value or Archimedean
argument. The confluent-root proof gives the same
nonvanishing also over unordered fields.

The mechanism uses only a coordinate carrier, its
one-step pure image cap, and genuine first occurrences.
Here these structural hypotheses are earned for the
stated original rank and fit only; the proof does not
import them into any other pure-rank tuple.
