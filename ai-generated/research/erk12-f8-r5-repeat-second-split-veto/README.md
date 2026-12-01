# A real repeated second clock gives two true observations but no paid double-unary actuator

This concerns a **specific extension** of the
[resonant F8/R5 ten-scalar splice](../erk12-f8-r5-ten-scalar-eleven/README.md).
Keep its true old horizons \(r=1/3,\ m=1/2\), its five
old signed pairs, its nontransmitting \(0,1,m\) forward
folds, and seven nonendpoint, non-midpoint scalar rows
with exactly one repeated clock \(s\). The first three
**distinct** readers are \(p,s,t\); the later copy is
\(s'\) with the same clock \(s\), but a potentially
different true profile. Assume all masses assigned
to the two copies are nonzero and their pooled quadrature
is exact through degree eleven. The rank conditions
specified below are necessary for the positive ordinary
twelve problem. Nothing here is a general stage bound
or an exhaustive exclusion of repeated meshes.

There are two separate results:

* One guarded positive real mesh **does** produce truly
  unequal \(B\) responses at the two copies. On this
  fibre, an exact split-independent \(h\) compatibility
  fails for every possible different last clock. The
  displayed h-only swap response cannot repair this.
* Even on a mesh where that gate might pass, no fixed-mass
  strict tap variation in the declared rank-profile
  geometry reaches the last genuine double-unary scalar
  while preserving all three already-paid prime-six
  unary adjoints. This applies to general tap directions,
  not merely pure twin swaps. To create four later
  distinct receivers one would need the second copy
  physically third, and the exact real pivot then
  makes the two observations identical.

## True rank rows and the repeated-second mesh

Use the actual polynomial profiles and necessary
closure of the
[rank-two theorem](../erk12-f8-r5-s10-genuine-rank-drop/README.md):
\[
 \begin{gathered}
 B=Y(Y-r)(Y-m),\qquad F=Y(Y-m)(Y-m/2),\\
 q=\frac{d}{dY}\frac{Y^2(Y-p)(Y-m)^2}{5},\qquad
 d_F=\kappa(Y-m)d_B,\quad d_q=0 .
 \end{gathered}
\]
Here \(d_f\) is the actual strict scalar
primitive error on the seven \(K\)-live rows,
\(K=Y(1-Y)(2Y-1)\). The necessary rank argument
also applies with the single repeated label:
the weighted \(U_7=K\mathcal P_3\) and
\(U_8=K\mathcal P_4\) have unchanged ranks on
six distinct live labels, and there are still
seven physical coordinates. The vectors \(d_B,Yd_B\)
remain independent. If \(d_B\) were supported at a
single clock \(u\ne m\), the true mixed \(h\) condition
would give
\((u-m)C_hd_B=0\), although
\(C_hd_B=-A_2^h I_mB\ne0\) by the true positive square
and ordinary unary conditions. This contradiction
replaces the distinct-node support argument.
The mean-zero Gram argument is unchanged, with the
last literal physical weighted column still zero.
Thus the profile closure and its required first-two
quadratic are genuine in the positive repeated case;
in general a signed chart must retain \(A_2^h\ne0\)
and the same live labels.

For the exact sample, the second original row is at
\(s\), with its necessary single tap \(I_s q/q(p)\).
Take the later copy after the three distinct \(p,s,t\).
The third row on \((B,F,q)\) has two literal input taps
from \(p,s\), plus one unknown \(d_B(t)\), exactly as
in the rank-first construction. Each later row has
the three earlier *distinct* \(p,s,t\) inputs, so it
can realize its three prescribed defects by a true
Vandermonde solve. This is not a nominal same-clock
substitution.

The nine pooled scalar sites are \(0,1,m\) and the
six \(K\)-live labels \(p,s,t,r,u,v\); \(u,v\)
are the two roots of a monic \(Q_2\). With
\(M_7=(Y-p)(Y-s)(Y-t)(Y-r)(Y-m)Q_2\),
the first two \(J=Y(1-Y)\) moments solve both
coefficients of \(Q_2\). The third \(J\,Y^2\) moment
is one exact residual. For \(x=p,t\) put
\[
 H_x=\int_0^1 J(Y)M_7(Y)/(Y-x)\,dY
     =\lambda_x J(x)M'_7(x),
\]
a genuine polynomial quotient at each specified
root. The \(U_8\) pooled defect is the unique
weighted barycentric line on six distinct sites.
Since \(K=2(Y-m)J\), its true third compatibility
is \(d_B(t)H_t=d_B(p)H_p\). These **two**
rational residuals in \(p,t\), with \(s\) the upper
real root of the first-two quadratic, define the
exact sample. The orientation is near
\((p,s,t)=(.5832634803,.9174738418,.0806280683)\).

The rational preconditioner proves a contraction
on a \(10^{-55}\) closed box, with scaled
displacement \(<10^{-85}\), derivative defect
\(<10^{-29}\), and all actual masses \(>.022\)
for the chosen half split. The pooled \(B\) error
at \(s\) and its actual first \(s\)-row value are
different. At half split, this gives the literal
\(d_B(s')-d_B(s)\) strictly between
\(-.4393\) and \(-.4392\). The replay builds seven
actual strict scalar rows with the advertised
three polynomial responses; the equal-clock pair
is therefore not a formal label standing for a
single profile.

## The split-independent hard filter on this exact fibre

If the last \(K\)-live scalar is a distinct
non-twin \(\ell\), its literal \(C_h\) column
vanishes. The five true moments of \(C_h\) on
\(Y(Y-m)\mathcal P_4\) uniquely fix the **pooled**
\(C_h\) on the five remaining distinct labels.
These moments consist of the four \(B\mathcal P_3\)
moments and the actual \(A_1^h=0\).
Both the pooled \(d_B\) and \(A_2^h\) are fixed
as well, independent of how the real mass at
\(s\) splits. From the two required \(h\) equations
\[
 \begin{split}
   {\cal L}_h(B)&=C_h d_B+A_2^h I_mB=0,\\
   C_h(Y-m)d_B&=0
 \end{split}
\]
subtract \((s-m){\cal L}_h(B)\) from the second.
The two genuine twin terms vanish because
their factor \(Y-s\) is zero. The remaining
necessary scalar is exactly
\[
   \sum_{u\ne s}(u-s)C_{h,u}^{\rm pool}d_B^{\rm pool}(u)
                                      -(s-m)A_2^h I_mB=0 .
\]
It fails strictly at all three possible distinct
last labels \(r,u,v\); the residual intervals are
\((4.736,4.738)10^{-6}\), \((8.212,8.215)10^{-6}\),
and \((2.543,2.544)10^{-5}\) respectively.
This is independent of the nonzero individual
mass split and of all permitted scalar taps on
the fixed positive mesh. Other roots and other
chronologies are not claimed to be covered.
The last-position twin, which cannot provide a
new \(K\)-live outgoing actuator, is not included
in this three-label boundary check.

## Which genuine tap directions do and do not help

A raw swap from \(s\) to \(s'\) in a later
receiver changes none of its polynomial reads,
because the two donor abscissae are exactly the
same. If two later receiving taps are swapped
with a ratio keeping \(C_h\) fixed, the last
double-unary scalar can change by
\[
       (d_B(s')-d_B(s))\sum_i C_{h,i}\epsilon_i .
\]
The replay exhibits a strict raw pair with the
last receiver's tap from the penultimate donor
equal to 1, so this h-only derivative is
strictly nonzero when the two receivers are the
penultimate and the last. In the checked
positive example it is near \(-.00828024\).
This does **not** preserve the other two
prime-six adjoints, and is not a passage through
the split-independent hard filter.

In fact fix any such rank profile and actual
masses, put the later \(s'\) copy after the first
three distinct \(p,s,t\) but not last, and
consider arbitrary differences \(\Delta\Gamma\)
preserving the literal rank profile and the true
polynomial lower moments. The first four
\(K\)-live rows are fixed: the fourth has its
three actual distinct predecessor columns and
their evaluation on \(B,F,q\) has full rank.
Any change is confined to the last three
distinct receiving clocks. Set
\[
                         U=d_B+I_mB\,D_2 .
\]
Preserving all three genuine
\({\cal L}_g(B)\), \(g\in U_6=K\mathcal P_2\),
means that the weighted \(U_6\) evaluation of
\(\Delta\Gamma U\) is zero on those last three
receivers. Its actual weighted Vandermonde is
invertible. Thus \(\Delta\Gamma U=0\)
pointwise, not just after the \(h\) read.

The five true polynomial moments leave pooled
\(C_h\) fixed as above. A possible remaining
individual change is opposite between the twins.
Preserving \({\cal L}_h(B)\) kills that change,
since \(d_B(s')\ne d_B(s)\) and \(A_2^h\) is fixed.
So \(C_h\) is fixed everywhere. The final genuine
double-unary scalar is
\[
 C_h\Gamma U-I_mB\, C_h I_Y D_2
                    + A_2^h I_mB\, I_m D_2,
\]
which is constant under the entire allowed
difference, not only under pure swaps. Receiving
taps at silent folded forward sites cannot add
an effective direction: their outgoing primal
contribution is exactly canceled by the
\((I-TE)D_F\) attachment once that literal forward
coordinate is merged. This invariance is a
fixed-mesh, fixed-rank-profile conclusion:
moving parameters or changing the rank profile
is not formally excluded.

## Four later readers cannot be earned by an immediate twin

For a differing second copy physically **third**,
the actual two earlier donors are \(p,s\).
Fix normalization \(m=1\) temporarily by scaling
the clocks. To permit an independent \(d_B(s')\),
the original three-by-three system has to be
singular:
\[
 \begin{pmatrix}
 B(p)&B(s)&-1\\
 F(p)&F(s)&-\kappa(s-1)\\
 q(p)&q(s)&0
 \end{pmatrix}.
\]
Indeed the first \(s\)-row extended with a zero
second tap is already a solution for the same
clock and defect. The determinant's guarded
numerator, after removing the nonzero clock
factors, is polynomial \(R(p,s)\) in
[structural.py](structural.py). Its resultant
with the true first-two quadratic is
\[
 -54p(p-1)^3(3p-2)(45p^2-79p+36)
       (225p^4-705p^3+789p^2-372p+64).
\]
The quadratic has negative discriminant; the
quartic has exactly zero real roots by rational
Sturm check. At \(p=2/3\) the two remaining
linear equations are coprime. The other roots
are literal forbidden clocks. Thus the three-
by-three pivot is nonzero on every real
admitted branch and the immediate copy has
exactly the same actual \(B\) observation.
This rules out that way of obtaining four
distinct later receiving clocks.

Run ./replay.sh with SymPy and python-flint.
No ordinary tableau of order eleven or twelve
is claimed for this repeat.
