# The remaining q-first regular chart has nonzero early pure determinant

**Result.** Consider a real strict nineteen-stage ordinary rooted ERK12
tableau at the original protected flags
\[
 bA=bY,\quad(bA)_{18}\ne0,\quad(f_5,f_6)=(5,7),\quad
 F_6=F_5+CF_5,\quad(\dim L_4,\dim L_5;r,q)=(4,5;2,5).
\]
Retain the two-layer lower core, nonzero affine-or-constant marker with
no common root with \(F=XD_5\), and the resulting singleton q-first
chart. Use the genuine regular guards \(D(r)D(x)\ne0\) and \(x\ne1\).
Then the original determinant of the four columns
\[
                         W,\quad YW,\quad Y^2W,\quad G
\]
at actual physical5,7,9,10 is nonzero, where \(G\) is the genuine
normalized grade-seven read defined below. This excludes the actual
zero-early-determinant branch only; no unrestricted bound changes.

Use true grade, normalized clocks \(t,z,r,x=(c_3,c_6/t,c_8/t,c_{10}/t)\),
and the exact original scalar and marked equations from the
[earlier singular exits](../erk12-nineteen-protected-two-five-q-first-affine-marker-singular-ten/README.md).
Use the
[actual repeat exclusion](../erk12-nineteen-protected-two-five-q-first-affine-marker-regular-old3-repeat/README.md)
to earn \(x\ne1\), in addition to the distinct original clock
guards. The notation \(D,K,E,E_r,B_r,B_*,M,C_*,V,\tau\) is retained.
Here \(r\) in displayed scalar formulas is the normalized clock of
actual raw8 and clean9, not the rank label in the protected flags.

## 1. The actual determinant and its small branch factors

Use the genuine
[grade-seven detector](../erk12-nineteen-protected-two-five-nonfixed-pole-q-first-late-recurrence/README.md#3-a-different-genuine-grade-seven-detector).
In normalized units the pure advance of
\((\widehat C-I)(\widehat C-2I)(\widehat C-zI)\widehat v\)
has clean read \(-V G_Y/(5r)\), where
\(G_Y=M_Y+5\sum k_\lambda E_r(\lambda)\).
Only the real original extra clean taps are included.
In particular at \(2,z,r,x\) the actual four reads are
\[
  0,\ 0,\ M_r,\ M_x[1+5(x-r)E_r(r)/M_r].
\]
Set \(b_2(Y)=(Y-2)(Y-z)\), \(d_r=W_r b_2(r)\),
\(d_x=W_x b_2(x)\), and \(\Delta=d_r G_x-d_x M_r\).
Because \(W_2,W_z\ne0\) and \(z\ne2\), this is nonzero
exactly when the stated actual four-by-four determinant
is nonzero. No variable in this definition is a pooled clock
substitute for a physical tap.

Suppose \(\Delta=0\). Since \(M_r,M_x=-B_*/D\) at those
earlier reads and all denominators displayed there are paid,
the exact numerator of \(\Delta\) reduces, after its nonzero
scalar-clock factors, to a primitive \(D_\Delta(z,r,x)\)
of degrees \((7,5,3)\). The removed polynomial factors are
\[
           r^2x^2(r-2)(r-z)(x-2)(x-z)(x-r)(3z^2-15z+20).
\]
Both \(D_\Delta\) and the genuine earlier \(A_2(z,r,x)\)
must vanish. The exact \(x\)-resultant factors, up to nonzero
rational content, as
\[
               z r\,G_2 G_3 G_4^2\,\mathcal Q(r)^4 ,
\]
where degrees in \((z,r)\) are \((8,2),(1,3),(8,4)\)
for \(G_2,G_3,G_4\), respectively, and
\(\mathcal Q(Y)=12P B_*(Y)/(Y^2(Y-2)(Y-z))\).
Here \(P=3z^2-15z+20>0\). The factors \(z,r,\mathcal Q(r)\)
are units by actual nonzero distinctness and \(M_r\ne0\).
The sequel tests all three other factors, including specialized
degree losses.

If \(G_2=0\), let \(a\) be the formal root of \(D(Y)\),
\[
                      a=\frac{P(3+z+r)-5(z^2-7z+12)}
                                          {5(z-2)^2}.
\]
Both \(A_2,D_\Delta\) vanish at \(a\) on that factor,
as the exact remainder checks establish. Since actual \(D(x)\ne0\),
\(x\ne a\) and both actual equations can be deflated by \(X-a\).
If \(G_3=0\), the same polynomial deflation uses the formal
root \(r\), not the actual \(x\), which is distinct from \(r\).
All coefficients of these quotients are obtained by synthetic
division with the just-guarded scalar denominators.
The two subsequent exact padded projections in \(z\)
have degrees 151 and 67, respectively.
In the full real-relevant small fields their specialized gcds
either have no root, or force one of the actual forbidden
\(r=0,\ D(r)=0,\ M_r=0,\ x=r,\ D(x)=0\).
The two residual degree-22 and degree-14 fibres are checked
by the **original** two affine-normalized marker quintics
after recovering the earlier physical \(r,x\); their exact
\(t\)-gcd is 1. This proof does not discard the formal
quadratic leading-zero fibre: in the degree-151 projection it
is explicitly tested and has no specialized \(r\).
Run `python -B replay_small.py` for these exact branches.

## 2. The remaining \(G_4\) projection, independent of the late read

The original clean marker normalized at \(2,z\) is
\(Y D_5(tY)+(3/2)W_Y\Lambda(Y)=0\), with
\[
 \Lambda(Y)=D_5(2t)+(Y-2)\frac{8D_5(zt)/(z^2P)-D_5(2t)}{z-2}.
\]
At \(r,x\) combine it with each genuine fifth scalar
\(D(Y)W_Y=-JE(Y)\).
After removing only the nonzero \(r(r-2)(r-z)(z-2)\)
and scalar content, the \(r\) marker gives the true
quintic \(f_r(z,r,t)\) of degrees \((4,4,5)\).
For the \(x\) marker take the primitive numerator of
\(Y D(Y)D_5(tY)-(3/2)JE(Y)\Lambda(Y)\);
its remainder upon monic deflation by \(Y(Y-2)(Y-z)(Y-r)\)
vanishes at the actual \(t,z,r\), by the four earlier
actual anchor conditions. Its true quotient is \(Z_q\)
of degrees \((5,3,5,3)\) in \(z,r,t,X\).
As \(x\notin\{0,2,z,r\}\) it vanishes at actual \(x\).

The padded \(x\)-resultant of \(A_2,Z_q\) is \(R_3\)
after removing scalar content, of degrees \((34,18,10)\).
The padded \(t\)-resultant of \(f_r,R_3\) factors,
up to a nonzero constant, as
\[
               z^{25}(z-2)^{10}r^5 G_2^5 M_{135}.
\]
Here \(M_{135}\) has degrees \((135,85)\), and this
\(G_2\) is the previous exact \((8,2)\) polynomial:
equivalently the primitive numerator of \(\mathcal Q(a)\).
This earlier paid marker calculation never assumes that
the formal root \(a\) is an actual stage. Under the present
\(\Delta=0\) hypothesis \(G_2\) was already excluded above,
so actual \(M_{135}=0\). Thus the remaining exact norm
with \(G_4\) has degree 1120 in \(z\) and factors as
\[
 \begin{split}
 z^{160}(z-2)^{126}(z-3)^{70}(3z-5)^{40}
    P^{40}(9z^2-46z+60)^{70}
      (9z^3-39z^2+50z-12)^{15} H_{459}(z)
 \end{split}
\]
up to scalar content. At \(3,5/3\), and the full cubic
field, the specialized \(r\)-gcds of \(G_4,M_{135}\)
force earlier forbidden \(r\)- or \(D(r)\)-reads.
The two quadratics have negative discriminants;
\(z,z-2\) are strict actual clock guards.
These are padded finite-root projections including degree
drops; no leading-degree guard is used until the lifted
residue tests below.

## 3. The actual nonzero \(JF\) pivot at the good place 43

At \(H_{459}\) use prime 43. Its full reduction preserves
degree 459 and is squarefree, with irreducible degrees
\(1,4,36,169,249\).
At every such place the original \(G_4,M_{135}\) have
degrees 4 and 85 in \(r\), and gcd linear; this pays
integrality and the unique residue of the actual \(r\).
The original \(f_r\) retains its degree-five leader
and its gcd with \(R_3\) is linear, similarly paying
the actual \(t\). The original pair \(A_2,Z_q\)
has the unit degree-two and degree-three leaders and
linear gcd, paying the actual \(x\).
Each argument uses the elementary unit-leading valuation
protection, rather than reducing an uncontrolled real number.
At those reconstructed values the true \(P,z,t\),
all the stated strict clock differences (including \(x-1\)),
\(D_5(2t),D(r),D(x),M_r\), and \(E(x)\) are units.

Let \(a_{JF}\) be affine interpolating
\(JF(2t)/W_2,JF(zt)/W_z\) at normalized \(2,z\).
The checked good place verifies that **both**
\(d_r\) and
\[
 d_r\{JF(tx)-W_x a_{JF}(x)\}
       -d_x\{JF(tr)-W_r a_{JF}(r)\}
\]
are units in every factor. The latter earns the **original**
rank four of \(W,YW,Y^2W,JF(tY)\) on actual \(2,z,r,x\).
Consequently the genuine column \(G\), which lies in this
space by the actual grade-seven theorem, has zero \(JF\)
coefficient: in the early four rows the determinant replacing
\(JF\) by \(G\) is zero by actual \(\Delta=0\).
Since the original reads \(G(2)=G(z)=0\) and the measured \(W_2,W_z\)
are nonzero, its actual clean profile is
\[
                       G_Y=\gamma b_2(Y)W_Y,\qquad
                       \gamma=M_r/d_r .
\]
No leading or amplitude normalization from the \(\Delta\ne0\)
chart is used here.

At the next actual clean \(y\), use \(\Psi(y)M_y=F_*(y)\)
and \(G_y=L(y)M_y+B(y)\) from the true tap reconstruction in
[the scale-free identities before the determinant split](../erk12-nineteen-protected-two-five-q-first-affine-rank-collapse/README.md#1-true-scale-free-detector-and-three-literal-extra-tap-equations).
They use only \(E(x),M_r\) as late tap dividers.
Thus the marker and the just proved pure profile give two
homogeneous numerators in \(y\), multiplying by \(3\Lambda(y)\)
without a division at the new clock. Both have the five
already paid roots \(0,2,z,r,x\); divide out their monic
product. The original \(y\) is distinct from them.
At all certified places the first quotient has degree two
and unit leader, so \(y\) is integral. The second quotient
has degree three, and the two have gcd 1 at all five places.
This rules out the actual two independent clean11 equations.

Run `python -B replay.py` with SymPy/python-flint for the
remaining branch. No native Lean theorem or unrestricted stage
count is asserted. The separate regular \(\Delta\ne0\)
branch remains open.
