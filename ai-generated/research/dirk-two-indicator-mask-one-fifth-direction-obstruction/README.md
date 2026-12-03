# Two indicator masks and one fifth direction cannot carry the first two distinct nonmask clocks

## Statement

Work over a characteristic-zero field. Let \(A\) be an
ordinary lower triangular Runge–Kutta matrix, \(c=A1\),
and suppose \(Ac=c^2/2\), with powers of \(c\) taken
componentwise. Let \(g_1,g_2\) be the literal indicator
vectors of two disjoint nonempty sets of original rows.
Each set has one constant clock, respectively \(\sigma\)
and \(\tau\). Their span is \(U\). The word “mask”
means precisely one of these indicator sets; its size
need not be one. Suppose there is a space \(W\supset U\)
of dimension three such that the genuinely paid
identities are:
\[
\begin{gathered}
 h\coloneqq Ac^2-c^3/3\in U,\qquad Ah\in U,\qquad AU\subset W,\\
 Ac^3-c^4/4\in U,\qquad Ac^4-c^5/5\in W .
\end{gathered}
\tag{1}
\]
Suppose there are two distinct nonzero clocks on
physical nonmask rows. These hypotheses are impossible.
No scalar weight signs, quotients, global order
condition or assumed ordering of numerical clock
values are used in this elementary theorem.

In standard grade notation, (1) holds when the
genuine forward defect spaces satisfy \(F_4=U\)
and \(F_5=W\), with the indicated actual indicator
supports. Merely knowing \(U\) is invariant under
clock multiplication, or that its support touches
two clocks, does not supply the indicator property.

## Proof

The aim is to show that the first two different
nonzero nonmask receivers have proportional
integrals for two fixed test polynomials. Their
primitive matrix is in fact nonsingular.

Since the first physical nonzero clock \(t\)
has no earlier nonzero clock input, \(Ac=c^2/2\)
on its row gives the actual diagonal \(t/2\).
Hence \(h\) on this row is \(t^3/6\ne0\),
so this row belongs to a mask. Name that mask
\(g_1\), and write \(h=h_1g_1+h_2g_2\) with
\(h_1\ne0\). At every nonmask row \(i\),
the actual \(Ah\in U\) yields
\[
          h_1(Ag_1)_i+h_2(Ag_2)_i=0 .
\tag{2}
\]
At the first nonzero nonmask row, of clock \(a\),
\((Ag_2)_i\ne0\): otherwise both aggregate
mask taps are zero by (2). Earlier nonmask
clocks there are zero, so its first two positive
ordinary moments would have only its diagonal
as nonzero input. The first gives diagonal
\(a/2\), while the second would give
\(a^3/2=a^3/3\), impossible.

It follows from \(AUsubset W\) and
\(\dim W/U=1\) that \(Ag_2\) spans \(W/U\).
Let \(\gamma\) be the field scalar
for which \(Ac^4-c^5/5\equiv\gamma Ag_2\)
modulo \(U\). For any \(P\) of degree at
most four and any nonmask row, (1) gives
the actual exact discrepancy
\[
       (AP(c))_i-IP(c_i)=\gamma(Ag_2)_i[x^4]P,
       \qquad IP(t)=\int_0^t P(x)\,dx ,
\tag{3}
\]
where the integral is the algebraic anchored
primitive. The scalar and linear clock terms
are exact by \(c=A1\) and \(C(2)\); the quadratic
and cubic discrepancies are in \(U\), hence
vanish on these rows. No future mask tap is
counted: triangularity determines each aggregate
\(Ag_j\) throughout.

Let \(b\) now be the first nonmask clock
distinct from \(0,a\) in the original
chronology (here \(b\) is a scalar clock,
not the RK output vector). For
\(P=x(x-a)(x-b)\) and for \(xP\), every
nonmask input of the actual row at each
selected clock is zero, including its diagonal.
This holds for all earlier repeats of \(a\)
or zero and for any interleaved mask raws.
The remaining mask contribution is precisely
\((Ag_1)_i P(\sigma)+(Ag_2)_i P(\tau)\).
By (2) and (3), each primitive read equals
\((Ag_2)_i\) times the **same** functional
\[
        P(\tau)-(h_2/h_1)P(\sigma)-\gamma[x^4]P .
\]
So the two-by-two matrix with rows
\((IP(a), I(xP)(a))\) and \((IP(b), I(xP)(b))\)
has determinant zero. Directly integrating the
two polynomials instead gives determinant
\[
                     \frac{a^3 b^3(a-b)^3}{120}\ne0 .
\]
All three nonzero clock guards are earned by
the physical choice of first and second
distinct nonzero nonmask clocks. This is
the contradiction.

The arithmetic replay verifies the exact determinant
symbolically by sparse rational expansion. Its
independent direct version uses 100 exact rational
evaluations: the polynomial residual has total degree
at most nine (hence degree at most nine in each
variable), and ten distinct points on each axis
determine it uniquely. Neither backend uses a
floating-point sign or a tableau search.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
