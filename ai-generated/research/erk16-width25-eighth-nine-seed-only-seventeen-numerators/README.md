# Seventeen distinct physical seeds determine the extended signed numerators

Let an original strictly explicit 25-stage tableau have ordinary
rooted order sixteen over characteristic zero or \(103\).
Use rooted grades, \(c=A\mathbf1,\ y=1-c,\ N=A^T,\ s=Nb-yb\)
and \(d=2N(yb)-y^2b\). Assume \(f_8=9,\ s=0\),
an entirely seed-supported eighth annihilator and one of the
two extended forms
\[
                E_8^\perp=gK[Y]_{\le6}(y),\qquad d=gD(y),
\]
with \(D=1\) or \(D=Y-\xi\) for \(\xi\) unshared with
the seed labels. Assume exactly seventeen numerical seed
labels. This is a necessary coefficient and trace model,
not an exclusion of either remaining extended form.

The [extended physical reduction](../erk16-width25-eighth-nine-seed-only-extended-band-residual/README.md)
gives exactly seventeen physical seeds, so each numerical
seed label is represented by a singleton. Write
\(H(Y)=\prod_{\alpha}(Y-\alpha)\) over those labels, and
put \(\omega_i=1/H'(y_i)\) at each true seed. Then a nonzero
scalar \(\gamma\) satisfies, on the original seed rows,
\[
\begin{array}{c|c|c}
 D & g_i & d_i\\ \hline
 1 & \gamma\,\omega_i & \gamma\,\omega_i\\
 Y-\xi & \gamma(y_i-\xi)\omega_i & \gamma(y_i-\xi)^2\omega_i .
\end{array}
\]
Consequently the restriction \(E_8|_{\rm seed}\) is
exactly the degree-nine scalar polynomial trace in the
first case, and the degree-nine numerator trace divided
by \(Y-\xi\) in the second.

## 1. The genuine moments bound the numerator by degree one

In both extended forms the scalar moments of \(g\)
vanish through degree fourteen, as in the
[activated extra classification](../erk16-width25-eighth-nine-seed-only-activated-extra/README.md):
in the polynomial form use the degree-six
annihilator row paired with degree eight; in the
divided form use \((Y-\xi)g=d\) and the signed
\(d\)-moments through degree thirteen.
The Lagrange leading-coefficient identity gives
\(\sum_i\omega_i P(y_i)=0\) for \(\deg P\le15\).
Hence both \(\omega\) and \(Y\omega\) annihilate
powers through degree fourteen. The fifteen moment
conditions on the seventeen actual singleton rows
are independent, so these two independent rows
span their kernel:
\[
                               g_i=\omega_i L(y_i),
                                     \qquad \deg L\le1.
\]
The affine polynomial \(L\) is nonzero at every
actual seed since \(g_i\ne0\).

The complete original annihilator is \(gK[Y]_{\le6}(y)\)
and is seed-supported. On the seed restriction the
conditions therefore become those of \(\omega P_6\)
after multiplying a column by \(L(y)\).
The degree-nine polynomial evaluations satisfy
these conditions by the same Lagrange identity
through degree fifteen. They are independent
and the kernel has dimension ten (seventeen
coordinates minus seven independent rows).
Thus the exact seed restriction of \(E_8\)
consists of values \(P_9(y_i)/L(y_i)\) with
\(\deg P_9\le9\). No surrogate seed coordinate
was inserted for any physical row.

## 2. Apply the actual grade-five and grade-eight lifts

The genuine rank-two numerator fit has actual
\(F_5\) lifts \(w_0,w_1\) for \(Q_0,YQ_0\).
Hence \(Y^3 w_1\in F_8\) by the actual three
clock marks, with seed trace \(Y^4Q_0/D\).
This applies in both extended forms and
does not posit a higher grade lift from the
polynomial expression alone.

If \(D=1\), the extended physical result
gives \(\deg Q_0=5\). Applying the exact
seed restriction of \(E_8\) to \(Y^3w_1\)
gives \(L Y^4 Q_0=P_9\) on all seed labels.
Both sides are polynomials of degree at most
ten, so this equality holds identically.
An affine \(L\) of degree one would make
the left degree ten, contradicting the
degree-nine bound. Thus \(L=\gamma\) is
a nonzero constant.

If \(D=Y-\xi\), already \(w_0\in E_8\)
gives \(LQ_0=(Y-\xi)P_9\) on all seed labels.
This comparison again has degree at most ten,
so gives an identity. The base numerator
\(Q_0(\xi)\) is nonzero: otherwise the base
and first marked lifts would be ordinary
polynomials through degree five after
division by \(Y-\xi\). They generate the
entire \(F_5\) trace, contradicting the
[seed-only ordinary-fit exclusion](../erk16-width25-eighth-nine-seed-only-sixteen-physical/README.md).
Consequently \(L(\xi)=0\), so \(L=\gamma(Y-\xi)\)
with \(\gamma\ne0\). Multiplying by \(D\)
gives the stated true quadratic seed row.

The comparisons do not assume any of the
seventeen signed pools vanish; all the
displayed physical \(g_i,d_i\) are nonzero
on their original singleton seed labels.
The remaining effective contrast equations
in these two extended models are not closed
by this numerator restriction.
