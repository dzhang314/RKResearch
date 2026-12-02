# Coefficient-field restrictions of an actual fixed literal score grid

The guarded degree-\(q\) literal score grid has all the roots of
\(P_q(X)=XL_q'(X)/(q(q+1))\) inside the coefficient field, where
\(L_q\) is shifted Legendre. This is the preceding even-order marker
theorem **with a physically raw remainder**. The polynomial shape
alone, with a possibly living remainder, does not earn this root
support. No unconditional stage-count restrictions are claimed.

## Exact degree-eight splitting field for the ERK12 marker

For \(q=6\), divide out the original zero root, put \(Z=2X-1\), and
use the exact identity
\[
 8D((1+Z)/2)=Z(33Z^4-30Z^2+5).
\]
The midpoint root \(Z=0\) is rational. For a nonzero root, its squared
value is one of
\[
 a=\frac{15+2\sqrt{15}}{33},\qquad
 a'=\frac{15-2\sqrt{15}}{33},\qquad aa'=\frac5{33}.
\]
If \(K\) contains a nonzero root \(z\), it already contains
\(\delta=(33z^2-15)/2\), with \(\delta^2=15\). Choose this \(\delta\)
as the \(\sqrt{15}\) in the formula, so \(z^2=a\).
In \(F=\mathbb Q(\delta)\) the norm of \(a\) is \(5/33\),
a nonsquare in \(\mathbb Q\). Therefore \(a\) is a
nonsquare in \(F\), and \(E=F(\sqrt a)\) has degree four
over \(\mathbb Q\).

If both squared values split into roots in the coefficient field,
it also contains \(\sqrt{165}=33\sqrt a\sqrt{a'}\), with a choice
of signs. This square root is absent from \(E\). Indeed a putative
square root \(x+y\sqrt a\) in \(E\), with \(x,y\in F\), has
\(2xy=0\). If \(y=0\), a square root of \(165\) in \(F\)
would make either \(165\) or \(165/15=11\) a rational square,
by the same calculation in the basis \(1,\delta\). If \(x=0\),
then \(165/a\) is a square in \(F\); its norm is
\(165^2\,33/5\), again not a rational square.

Conversely \(E(\sqrt{165})\) supplies
\(\sqrt{a'}=\sqrt{165}/(33\sqrt a)\) and thus all the five
roots of \(D\). This extension has exactly degree eight,
so it is the splitting field of \(D\), also of \(P_6\).
It contains both \(\sqrt{15}\) and \(\sqrt{11}\).
In particular the actual ERK12 fixed literal raw-remainder
score grid cannot occur over a finite-degree characteristic-zero
coefficient field of degree not divisible by eight.
This is a restriction on this marker chart, not on all
order-twelve methods.

## A simple necessary condition at the other finite orders

If \(P_q\) splits into its \(q\) distinct roots in \(K\),
its discriminant is a nonzero square in \(K\): use the
product of the squared pairwise differences and the even
power of the leading coefficient in the discriminant.
The square-free rational representatives verified for the
normalized \(P_q\) are:

| order \(2q\) | representative in \(\mathbb Q^\times/\mathbb Q^{\times 2}\) |
|---:|---:|
|4|1|
|6|5|
|8|21|
|10|21|
|12|165|
|14|2145|
|16|1001|
|18|17017|
|20|29393|

These necessary square-class restrictions are not sufficient
for splitting. The preceding ERK12 argument is stronger than
its discriminant row. The included exact rational replay
forms each polynomial from Rodrigues, computes its Sylvester
determinant with genuine degree intact, and verifies the
displayed square classes and the ERK12 field arithmetic.
