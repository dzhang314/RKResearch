# Zero signed head pools and a nonzero affine partner: the eight-pool Gaussian exit

Assume the original strict explicit width-25 order-sixteen
paid-field chart with \(f_8=9\), two numerical first-seed
labels, and original \(E_7\)-uniformity on their full physical
fibres. Use the
[exact reconstructed width-23 tableau and weight row](../erk16-width25-eighth-nine-literal-two-first-seed-labels-complete/README.md#2-the-actual-strict-deletion-and-the-rooted-product-budget)
\(B,\beta\) and its retained cyclic row \(h\). Consider the
no-late-weight branch: no live \(\beta\)-site is strictly
after the last nonzero \(h\)-site. Let \(I=\operatorname{supp}h\)
and \(H\) be the literal coordinate space on nonorigin sites
with \(h_i=\beta_i=0\).

Assume all signed numerical \(h\)-pools vanish, the actual
fourth fit is positive, and its affine partner \(P\) is
**nonzero**. If
\[
                              |I|+\dim H\ge16 ,
\]
this chart is impossible in every field with \(16!\ne0\).
Neither \(P=0\) nor the case \(|I|+\dim H\le15\) is excluded
here. The no-late hypothesis is compatible with the proof,
but is not used to assume any numerical endpoint value.

## 1. Exactly eight ordinary pools and seven genuine exterior sites

The
[low-fit theorem](../erk16-width25-eighth-nine-two-first-seed-double-crop-low-fits/README.md)
and its full-fibre transfer give the actual polynomial
pair \(Q,P\) and \(w\in F_4\):
\[
                       h w=h Q(y),\qquad \beta w=hP(y),
                       \quad\deg P\le1 .
\]
For a numerical label \(u\), define its signed ordinary
pool \(B(u)=\sum_{i:y_i=u}\beta_i\).
Call a nonzero pool exterior if it has any actual nonzero
contributor outside \(I\), regardless of the signs of
its contributors. If a nonzero pool is not exterior,
its \(\beta\)-mass comes wholly from \(I\). Summing the
actual pointwise identity \(\beta_i Q(y_i)=h_iP(y_i)\)
on that fibre gives \(Q(u)B(u)=0\) since its signed
\(h\)-pool is zero. Hence \(Q(u)=0\). At any physical
site of \(I\) in that same fibre, the pointwise relation
then gives \(P(u)=0\) because its \(h_i\ne0\).
Thus at most one nonzero ordinary pool is not exterior,
since \(P\ne0\) is affine.

The true original scalar moments through exponent fifteen
are unchanged by the same-clock reconstruction, regardless
of ordinary rooted order on the crop. They require at
least eight nonzero ordinary pools: if a monic hull of
degree at most seven vanished on all those labels, testing
its products with consecutive scalar powers up to its own
degree gives a paid nonsingular ordinary Cauchy system.

The physical exterior positions outside \(I\) and the
literal blind axes number at most \(23-|I|-\dim H\le7\).
Every exterior nonzero pool needs a distinct live site
among those positions. It follows that there are exactly
eight nonzero ordinary numerical pools, seven exterior
and exactly one not exterior. Furthermore every physical
position outside \(I\) and the blind axes is one of those
seven live representatives with distinct exterior pool
labels. This last assertion is an equality of physical
counts, not a claim that arbitrary live sites have
nonzero pooled weights.

## 2. The Gaussian endpoint and origin contradiction

Let \(G\) be the monic degree-eight hull of the eight
nonzero ordinary pool labels. The exact scalar moments
imply
\[
                    \int_0^1 Y^jG(Y)\,dY=0\qquad(0\le j\le7).
\]
The degrees here go only through fifteen. The monic
polynomial with these eight conditions is unique by the
ordinary paid Gram on degrees through seven.
It is the monic form of shifted Legendre \(L_8\):
Rodrigues' polynomial
\[
            L_8(Y)=\frac1{8!}
                \left(\frac{d}{dY}\right)^{\!8}
                              \bigl(Y^8(Y-1)^8\bigr)
\]
has all eight zero moments by formal integration by parts.
At each step the boundary terms vanish by the endpoint
multiplicities, and the primitive denominators are through
sixteen. Its leading coefficient \(\binom{16}{8}\) is
a unit, and both endpoint values \(L_8(0),L_8(1)\) are
one by the same derivative formula. Thus neither \(0\)
nor \(1\) is a nonzero ordinary pool label. This is an
exact Gaussian hull over any paid field, with no positivity.

The true physical origin has reflected clock one and is
not a blind axis by definition. If it were off \(I\),
the exact physical count in Section 1 would make it a
live representative of an exterior **nonzero** pool at
one, impossible. Therefore \(o\in I\). Purity gives
\(w_o=0\), so \(h_oP(1)=\beta_o w_o=0\) implies
\(P(1)=0\). The one non-exterior nonzero pool already
proved necessary must then be at the sole possible root
\(1\) of the nonzero affine \(P\). That pool is forbidden
by the Gaussian hull, the required contradiction.
