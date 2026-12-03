# Four first-seed sites: the ordered blind-rank-four exit

Let the original strict explicit width-25 tableau have ordinary
order sixteen over an **ordered field**, \(f_8=9\) at rooted
grade eight, and exactly four physical nonzero first-seed
sites on two distinct numerical labels.
Use its
[exact double crop](../erk16-width25-eighth-nine-two-first-seed-double-crop/README.md)
\(B,\beta\), the same retained row \(h\), and
\[
 I=\{i:h_i\ne0\},\qquad H=\operatorname{span}\{e_i:i\ne o,\ h_i=\beta_i=0\}
\]
where \(o\) is the original physical origin.
Assume a positive fourth fit, \(\dim H\ge4\), and at least one
nonzero signed numerical \(h\)-pool. Then this chart is
impossible. The original terminal may be literal or nonliteral.
No restriction on \(f_7\) or flat advance is assumed.
The final scalar step here uses order on the coefficient
field and is not asserted for unordered characteristic zero or 103.

## 1. Saturation and both actual stopped families

The [low-fit theorem](../erk16-width25-eighth-nine-two-first-seed-double-crop-low-fits/README.md)
gives a nonzero fit \(Q,P\) of respective degrees at most four
and one. It also gives the genuine reverse primitive test for
\(V_0=\beta Q(y)-hP(y)\), at every off-\(I\) physical site:
\[
            (B^{\mathsf T}(R_0(y)V_0))_i
                   =\beta_i\int_0^{y_i} R_0(X)Q(X)\,dX
   \quad(\deg(R_0Q)\le6,\ \deg(R_0P)\le3).
\]
The ordinary signed \(h\)-moments through degree twelve
force at least fourteen nonzero numerical pools if there is
one, so \(|I|\ge14\). The true weighted contrast \(V=YV_0\)
has at least five numerical labels by the terminal-independent
reverse count of the
[literal four-site proof](../erk16-width25-eighth-nine-literal-two-first-seed-pairs-complete/README.md#2-five-actual-contrast-sites-are-forced):
up to three labels use a paid weighted Cauchy test, and
exactly four use the all-paid weak-four second stop.

The disjoint physical count on the width-23 crop now reads
\[
              23\ge |I|+\dim H+|\operatorname{supp}V|
                   \ge14+4+5=23 .
\]
Thus \(H\) has exactly four literal axes, \(I\) has fourteen
actual sites, and \(V\) has five sites with distinct **nonzero**
reflected labels. There are no other crop sites. Since \(V_0\)
already vanishes on \(I\cup\operatorname{supp}H\) and every
remaining label is nonzero, \(V_0\) has exactly the same
physical support as \(V\). In particular no possible unit-clock
atom is silently discarded when using the unweighted contrast.

Let \(v\) be the label of the physically latest support site
and \(r\) the label of the physically second latest. They are
distinct and nonzero, and both actual \(\beta\)-weights are
nonzero. At \(v\), all three unweighted multipliers
\(R_0=1,Y,Y^2\) stop. At \(r\), both
\(R_0=Y-v,Y(Y-v)\) stop, killing the only later donor.
All five actual ports stay within the two degrees \(6,3\).
Hence
\[
 \int_0^v Y^j Q(Y)\,dY=0\quad(j=0,1,2),\qquad
 \int_0^r Y^j(Y-v)Q(Y)\,dY=0\quad(j=0,1).
\]
No first forward receiver or assumption of numerical
ordering is used.

## 2. The positive quadratic after exact normalization

Put \(x=r/v\), so \(x\ne0,1\).
The rescaling \(Y=vT\) is a polynomial identity, even if the
numerical \(v\) is negative. The first three equations put
\(Q(vT)\) in the span of
\[
               L_3=20T^3-30T^2+12T-1,\qquad
               L_4=70T^4-140T^3+90T^2-20T+1.
\]
Indeed the first three moments on degrees through two have
rank three by the paid Cauchy matrix, and these two independent
polynomials annihilate them by direct integration. The two
remaining integrals at \(x\) on that basis are the rows of
\[
\begin{pmatrix}
 \frac{x(x-1)^2(8x^2-9x+2)}{2} &
 \frac{x(x-1)^2(70x^3-112x^2+51x-6)}{6}\\
 \frac{x^2(x-1)^2(20x^2-20x+3)}{6} &
 \frac{x^2(x-1)^2(2x-1)(10x^2-10x+1)}{2}
\end{pmatrix}.
\]
Its exact determinant is
\[
                    \frac{x^4(x-1)^6(10x^2-15x+6)}{9}.
\]
All divisions above are paid. Over the ordered field,
\(40(10x^2-15x+6)=(20x-15)^2+15>0\).
The determinant is nonzero, contradicting \(Q\ne0\).

Run `python3 -B replay.py` for a standard-library exact
check of the two Legendre moment rows and this determinant.
The quadratic condition itself is valid over every paid
field, but its positivity is used only over ordered fields.
