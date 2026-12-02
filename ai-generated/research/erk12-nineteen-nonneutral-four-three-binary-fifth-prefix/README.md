# The binary fixed prefix sees the entire genuine fifth-grade space

**Result.** Retain the protected real strict width-nineteen
ordinary ERK12 escaping nonneutral four/three hypotheses of the
[binary fixed prefix](../erk12-nineteen-nonneutral-four-three-binary-fixed-prefix/README.md),
with binary later positive fixed failure \(a=c_4=c_5=2c_3\)
and earlier positive fixed failure \(e\).
Restriction of the actual \(E_5\) to the whole strict physical
prefix of the \(a\)-failure is injective; it has rank eleven
there. In particular if \(a\) fails at physical12, the true
restricted space on first11 is all of \(\mathbb R^{11}\).
This result neither assumes that there is no comparison slack
nor excludes a later failure by itself.

Use rooted grade size minus one. Write \(t=c_3,\ s=c_6,\ r=c_7\),
\(P\) the monic complementary cubic, \(Q=X(X-a)(X-e)\), \(F=PQ\),
and \(I\) the forward scalar primitive.
The [second cubic proof](../erk12-nineteen-nonneutral-four-three-binary-second-cubic/README.md)
gives distinct nonfixed nonunit \(s,r\) satisfying
\[
 C_3(X)=4t^3P(X)+P(a)X^2(a-X)=0.
\]
In particular \(t,a,s,r\) are distinct.
Let \(V=w/w_3,\ x=c/t,\ A_0=A/t,\ W=A_0((x-1)V)\), and
\(\widetilde w\) be the original \(w\) normalized to the monic
\(P\) as before. The prior true grade-five structure is
\[
 F_5=\mathbb R d+\mathbb R W+\widetilde w P_2(C).
\]
Here \(P_2\) is the scalar space of degree at most two.
The actual first rows have \(W_3=W_4=0,\ W_5=-4/3\) and
\((\widetilde w_3,\widetilde w_4,\widetilde w_5)=(-P(a)/4,P(a),0)\).
At both \(s,r\), \(\widetilde w=P(c)\).
Their \(W\)-reads equal
\[
                    W_*(x)=x^2(x-1)(3x-7)/3.
\]
For \(s\), this is \(-4(A_0)_{64}\) using the sixth-row taps.
At \(r\), the seventh-row factor in the
[binary eleventh proof, §1](../erk12-nineteen-nonneutral-four-three-binary-eleventh-exit/README.md#1-the-equality-timing-and-the-seventh-row-compensated-quartic)
and the second-cubic fit give \(A_{76}=0\) in the original
matrix. The same three compensated scalar equations now
determine the 7-taps from donors \(2,3,4,5\), with \(s/t\)
replaced by \(r/t\); \(W_7=-4(A_0)_{74}\). This proves the
same polynomial without assuming a field sign or using a
nominal copy of stage 6.

## 1. The only possible scalar model is fixed up to scale

Take a genuine \(g\in E_5\) zero on the whole strict prefix.
Let \(M\in P_5\) be its actual scalar model. Original row 1
and the actual earlier \(e\)-failure are pure through six,
so \(M=X(X-e)S_3\), \(\deg S_3\le3\).
Strictness gives \(Ag=0\) through the later failure.
At the original \(e\)-failure its discrepancy from \(IM(c)\)
is pure \(F_6\) and hence zero. At the later failure the
same discrepancy has its local reads in the pure carrier
\(U+\operatorname{span}\{w^a\}\), and cannot match a
nonzero local constant on the prefix through that failure.
Thus \(IM(e)=IM(a)=0\).
The genuine \((C-a)g\) is grade six with model \(Q S_3\),
and is still zero on the whole strict prefix.
Its genuine advance is grade seven with pure discrepancy
in \(U+wP_4(C)+\mathbb R(IF)(c)\).
The common \(IF\) coefficient at the two actual fixed
failures gives the third homogeneous equation
\[
       IF(e)I(QS_3)(a)-IF(a)I(QS_3)(e)=0.
\]
All these formulas are independent of any comparison
redundancy after 7, or a rank assumption at \(E_8\).

The replay verifies the three fixed linear forms have rank
three on \(P_3\) on all ordered fixed pairs. Thus if \(M\ne0\),
\(S_3\) must be a nonzero real multiple of the explicit
signed cofactors of this \(3\times4\) matrix.
If \(M=0\), write \(g\) using its genuine \(F_5\) basis.
The row5 read kills its \(W\)-coefficient, rows3,4,6 at
distinct clocks kill the quadratic \(w\)-coefficient,
and row2 kills the \(d\)-coefficient. Hence \(g=0\)
in this case.

## 2. The four actual low reads exclude that model

Write
\(g=M(c)-\alpha d-\beta W-\widetilde w L(C)\) with
\(\deg L\le2\). All scalar-model equalities through the
earlier prefix involve this one actual grade-five column.
At original 5, where \(\widetilde w=d=0\),
\(\beta=M(a)/W_5=-3M(a)/4\); this includes \(M(a)=0\).
At the exact physical rows \(3,4,6,7\), \(d=0\).
Therefore one quadratic \(L\) must satisfy, on these four
ordered physical clocks \(z=t,a,s,r\), the equation
\[
                       \widetilde w_i L(z)=M(z)-\beta W_i .
\]
The determinant with first three columns
\(\widetilde w_i(1,z,z^2)\) and last column
\(M(z)-\beta W_i\) must be zero.
It is tested with the exact cofactor model, which is allowed
since the determinant is homogeneous in \(M\).
The replay proves nonzero on every ordered distinct pair
\(s,r\) of roots of \(C_3\) at all original fixed orientations.
This contradiction excludes \(M\ne0\).

The arithmetic uses split primes 1373,491. Each sees five
distinct reductions of the fixed monic \(D_5/132\), and the
original cubic leader is a unit. Adjoin \(s\) by monic
\(C_3\), and \(r\) by the monic quotient \(C_3(X)/(X-s)\).
Both bases, of lengths three and two respectively, persist
in characteristic zero. The exact determinant's quadratic
norm is a unit in the cubic algebra at every fixed place.
This certifies characteristic-zero nonvanishing at every
actual ordered pair; no finite-field point scan or root-realness
assumption is used for the test.
Run `python -B replay.py` (SymPy).
The cofactor and norm products are \((355,787)\bmod1373\)
and \((150,307)\bmod491\).
The original rooted interpretation is written, not native Lean.
