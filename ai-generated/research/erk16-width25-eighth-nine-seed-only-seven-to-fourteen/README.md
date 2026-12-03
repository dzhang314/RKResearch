# A seed-only eighth annihilator is impossible with seven to fourteen seed labels

Let an original strictly explicit width-25 Runge–Kutta tableau
have ordinary rooted order sixteen over a field with \(16!\ne0\).
Use true rooted grades, \(c=A\mathbf1,\ y=1-c,\ N=A^T\), and the
actual reflected seeds \(s=Nb-yb,\ d=2N(yb)-y^2b\).
Suppose \(f_8=9,\ s=0\), and that the physical nonzero
quadratic seed rows have between seven and fourteen **numerical**
labels. Suppose every member of \(E_8^\perp\) is supported on
these physical seed rows. Then the chart is impossible.
There is no hypothesis on \(\dim L_6\) or on the number and
size of enlarged fibres, and no characteristic-zero or
field-order assumption. No assertion is made at fifteen or
more numerical seed labels.

## 1. The genuine rank cap confines active within-fibre variation

The [backward rank-nine census](../erk16-width25-eighth-nine-backward-census/README.md)
gives \(b_t\ne0,\ y_t=d_t=0,\ \dim E_8^\perp=7\).
The support hypothesis gives \(e_t\in E_8\).
By the [paid literal double jump](../erk-written-even-literal-all-fields/README.md)
and paid pure growth, \(f_5=5,f_6=6,f_7=7\).
The [outgoing Hermite gains](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean)
then give the true steps \(F_6=F_5+YF_5,\ F_7=F_6+YF_6\),
where \(Y\) is multiplication by the reflected clock.
With at least seven distinct seed labels, the genuine band
\(D_6=dK[Y]_{\le5}(y)\subseteq E_8^\perp\) has rank six.
Write \(E_8^\perp=D_6+K\ell\), with \(\ell\) supported on
the seed rows by hypothesis.

In the vector space of columns restricted to the physical
seeds, let \(U\) consist of columns uniform on each numerical
fibre. Let \(S_j\) be the actual restriction of \(F_j\) there.
For \(w\in F_5\), the original row \(dw\) is in \(E_8^\perp\),
by the paid product at size \(5+8+3=16\).
Dividing pointwise on the actual nonzero \(d_i\) gives
\[
                  w|_{\rm seed} = Q(y)+\lambda v,\qquad
            \deg Q\le5,\quad v_i=\ell_i/d_i .
\]
Thus the image of \(S_5\) modulo \(U\) is at most one
line. If this image is zero, then all of \(F_7\) is
uniform on each seed fibre, by the two true clock steps.
If it is active but \(v\) varies within only one numerical
fibre, both clock marks remain uniform on the complement
of that one fibre; the same is then true of \(F_7\).

It remains to rule out an active line with nonuniform
components on two or more different fibres.
Modulo \(U\), multiplication by \(Y\) scales the component
at each fibre by its own numerical clock. The line
and its marked line are independent, since at least two
of those clocks differ. Thus \(S_6=S_5+YS_5\) projects
modulo \(U\) to a rank-two space, compared to rank one
for \(S_5\). The true \(F_6\) advance only gains one
dimension, hence \(\dim S_6-\dim S_5\le1\).
Subtracting the quotient ranks gives
\(\dim(S_6\cap U)\le\dim(S_5\cap U)\); the reverse
inequality follows from \(S_5\subset S_6\), so the
two uniform kernels are equal. The common uniform
trace is \(Y\)-invariant: for \(u\) in the first,
\(Yu\) is in the second by the actual clock advance.

An element of that common kernel has **zero**
\(\lambda v\) component modulo \(U\), so its uniform
trace is represented by a polynomial of degree at
most five. If the common kernel were nonzero,
choose a polynomial of largest degree representing
its elements. Its \(Y\)-mark must again belong, and
two polynomials of degrees at most six cannot
differ with zero values at the at least seven
actual seed labels. Thus the marked polynomial
would literally have its higher degree in the
same space, a contradiction. The uniform kernel
is zero, and \(S_5,S_6\) have ranks one and two.
The genuine kernels of restriction of \(F_5,F_6\)
therefore both have rank four. They are nested and
equal; the common kernel is clock-invariant because
a true mark of a seed-zero vector stays seed-zero.
The paid outgoing Hermite gain from that original
rank-four invariant subspace of \(F_5\) forces
\(f_6\ge4+3=7\), contradiction.

It follows that \(F_7\) is uniform on all seed
fibres except possibly one, and if \(v\) has
nonuniform components on two fibres then \(F_7\)
is uniform on all of them. This conclusion paid
neither a full monomial reverse flag nor any
field positivity.

## 2. Zero pooled extra row: at most one fibre can need an unpaid carrier

The hypothesis on the label count is used here
and in Section 3 to give zero signed \(d\)-pools:
the original scalar seed moments through degree
thirteen allow the degree-at-most-thirteen
Lagrange isolators. In particular all rows of
\(D_6\) pool to zero. Suppose first that \(\ell\)
also pools to zero within every original seed
fibre. Then every column constant on the seed
fibres and arbitrary on nonseed sites is in
\(E_8\), by pairing with its full annihilator.
All such class indicators are thus literal
\(E_8\) columns. A class here is one entire
seed fibre, or a single nonseed physical site.

Use the proof of the
[coarse-carrier exclusion](../erk16-width25-eighth-nine-seven-seed-only-small-anomalies/README.md)
with \(T\) the possible **one varying fibre**
of \(F_7\), rather than every physically enlarged
fibre. Outside \(T\) all the needed uniform
\(F_7\)-reads are now known from Section 1,
regardless of how many physical rows a fibre
contains. The actual paid product with its
literal class indicator kills the uniform
\(F_7\)-read on every class with nonzero
pooled \(b\). On the class of the origin
the uniform pure value vanishes by anchoring.

If \(T\) is nonempty, the actual \(F_7\)-part
localized there is in \(E_8\), by subtracting
the uniform-on-fibres complement, and zero
across its original pooled \(b\)-mass by
the same paid class product. It is pure in
\(F_8\) by its ordinary zero scalar probes
and anchor, using the paid anchored Cauchy
Gram. Every dead-class indicator not belonging
to the origin is pure by that same argument.
The resulting localized-plus-dead pure carrier
contains \(F_7\) and lies in \(F_8\). Project
off its dead classes and \(T\). A discarded
scalar input needs at most one additional
uniform vector (the lone \(T\)-indicator,
only if living and nonorigin).
The projected rank cap is \(9-7+1=3\) since
\(AF_7\subseteq F_8\). More explicitly, a pure
carrier of rank \(h\) pays \(9-h\) after project
and \(h-7\) additional ranks for its actual
advance. This argument works whether the
nonuniform fibre contains the original origin
or not, because the anchored scalar input is
zero at that clock when it does.

## 3. Nonzero pooled extra row: even the fifth trace is fully uniform

Now suppose the fibre-pool vector of \(\ell\) is
nonzero. It has at least two nonzero labels
because \(\ell\) annihilates the constant column.
At each such fibre, \(\ell_i/d_i\) cannot
be constant, since the corresponding \(d\)-pool
is zero. Hence Section 1 gives full uniformity
on seed fibres through \(F_7\).

For \(w\in F_7\), the actual row \(bw\) belongs
to \(E_8^\perp\) by the paid product of grades
seven and eight. Its pooled seed vector is on
the line of the \(\ell\)-pools, since all \(D_6\)
pools are zero. If \(w\in F_6\) had a nonzero
such pooled vector, its true mark \(Yw\in F_7\)
would produce a nonproportional vector on that
same line (at least two distinct clock labels).
Thus the pooled \(bF_6\)-read is zero, and the
single actual advance \(F_7=F_6+YF_6\) keeps it
zero. By uniformity all live seed classes have
zero \(F_7\)-read. Every living nonseed row also
has zero \(F_7\)-read because the annihilator
has no support there.

Take the literal uniform carrier \(\mathcal G\)
of all zero-weight coarse classes except the
actual origin class. Then \(F_7\subseteq\mathcal G\)
by the just-earned reads and pure anchoring.
The band \(D_6\) kills \(\mathcal G\) by its zero
seed pools; the extra row imposes at most one
condition. Thus \(\mathcal H=\mathcal G\cap E_8\)
has dimension at least \(\dim\mathcal G-1\).
Every column in this intersection is pure:
each class has common clock and zero pooled \(b\),
and the original anchor vanishes. Projecting off
\(\mathcal G\), the rank of \(F_8+A\mathcal G\)
is at most
\[
                    9-\dim\mathcal H+\dim\mathcal G-7\le3
\]
because \(AF_7\subseteq F_8\). This is the full
cost of the extra pooled direction; no individual
dead class indicator is presumed pure when it
does not annihilate \(\ell\).

## 4. The same literal four-receiver contradiction

In either case the retained rows have at least
four distinct nonanchor forward clocks: there
are at least eight nonzero numerical ordinary
\(b\)-pools by the paid scalar Gram, and the
first case removes at most one varying seed
class (the second only zero-pooled classes).
Choose the first four distinct retained clocks
in **physical** order. The hull of the origin
clock and the first three retained marks times
any cubic vanishes on every earlier retained
row at each selected receiver. Its discarded
input values are provided by the same exact
uniform carrier just bounded. The
[paid primitive law](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean)
at input degree at most seven puts the
difference from the scalar primitive in \(F_8\).
Thus the four primitive reads fit the
rank-three image. The
[confluent four-first-occurrence argument](../erk16-width25-zero-fifth-four-literal-receivers/README.md)
makes their rank four by the anchored simple
root and four double roots of a putative
degree-at-most-eight kernel primitive.
This is the contradiction, only using the
original paid field identities.

At fifteen or more numerical seed labels the
degree-thirteen signed isolator does **not**
give individually zero \(d\)-pools. Indeed if
all those pools were zero, each of their
nonempty fibres would require two physical
nonzero \(d\)-entries, giving at least thirty
rows, impossible at width 25. Thus the higher
label count necessarily has nonzero \(d\)-pools
and is a different residual; it is not ruled
out by assuming two rows per fibre there.
