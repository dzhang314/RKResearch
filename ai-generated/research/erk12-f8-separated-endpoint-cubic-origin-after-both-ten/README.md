# Exact real 20-stage order ten with a genuine cubic origin after both first nonzero scalars

This is a strict real 20-stage Runge–Kutta method of
**ordinary order ten, not eleven**. The separate active
reverse origin is quadratically honest but has a live
cubic defect, and occurs **after both** first nonzero
scalars. This is a different chronology from the
[after-first veto](../erk12-f8-separated-endpoint-cubic-origin-after-first-veto).
Its actual scalar cubic span is rank two. There is no
claimed improvement to an overall stage bound.

## Original after-both gate

Use the literal separated F8 attachment and one nonzero
old Euler at local reverse clock one. Let \(s,t\) be the
two nonzero scalars before the active zero, and \(w\)
the next nonzero scalar. All active scalar quadratic
defects \(d=\mathcal LY-Y^2/2\) are zero.
At \(s\) the old tap is \(s^2/2\). At \(t\) choose
its actual old tap \(b\), paying its \(Y\) reading
with the true \(s\)-tap. On the two genuine first
scalars the cubic \(e=\mathcal LY^2-Y^3/3\) and
\(f=\mathcal Ld\) have determinant
\(s^2[t^2(3s-2t)-2s b]/24\).
Choose it nonzero. Then their two affine live
cofactors contain both \(R=1/\gamma\) and \(Y R\)
on scalars, with genuine corrections at old Euler
using \(d=-1/2\) there. No scalar \(\gamma_t\) is
forced by these two real cubic readings.

At the next actual zero, the true \(Y,Y^2,d\) on
old Euler, \(s,t\) give an invertible three-feature
solve with targets \(0,e_0,f_0\) determined by these
two cofactor lines. The projected cubic values at
zero cannot both vanish, since the two lines are
independent. Write \(\Gamma=\gamma_t/\gamma_s\)
with \(\gamma_s=1\).
The actual two fourth probes have pure parts
\[
     G(Y)=(s+t)Y^3/3-stY^2/2-Y^4/4,\qquad
     H(Y)=A Y^2/2+B Y^3/3 ,
\]
where \(B=(1/\Gamma-1)/(t-s)\) and \(A=1-Bs\).
These follow from representing the **real** \(Y^3,YR\)
columns on old Euler and \(s,t,0\), in \(Y,Y^2,d\).
After subtracting the paid affine terms from \(e,f\),
the fourth quadratic interpolants \(P_G,P_H\) are
their bare-scaled values at \(s,t,0\).
Their cross at \(w\) factors as
\[
   G(w)P_H(w)-H(w)P_G(w)
     =\frac{w^3(s-w)(t-w)(N-Dw)}
                  {24\Gamma(s-t)^2},
 \quad
 N=(\Gamma t-s)(\Gamma t^2-s^2),\quad
 D=(\Gamma t-s)^2+2\Gamma(s-t)^2 .
\]
For a noncollision \(w\), \(D=0=N\) is impossible
over the reals: the first numerator factor would
directly make \(D\ne0\), while the second gives
\(\Gamma=s^2/t^2>0\). Therefore \(w=N/D\)
and the actual \(\gamma_w\) is determined by either
live original probe. If \(G,H\) both vanish at \(w\),
the corresponding pure parts divided by \(Y^2\)
would be a quadratic and a nonconstant affine
sharing that root (a constant affine cannot vanish).
Then \(G/H\) is a nonconstant linear polynomial
on \(s,t\), so \(P_G,P_H\) cannot both also vanish
at \(w\ne0\). Thus this case does not supply an
unobserved ratio. All original probes are paid
explicitly in the witness below.

Let \(x\) be the fourth nonzero receiver. Interpolate
the earlier actual ratios \(R_s,R_t,R_w\) in a
quadratic \(p_2(Y)=a+bY+cY^2\).
On its true donors, \(YR\) is now represented by
\(Yp_2(Y)+2p_2(1)d\). At the actual \(x\), the
fourth height requirement is exactly
\[
 \gamma_x P(x)=\operatorname{interp}_{0,s,t}(\gamma P)(x),
 \qquad P(Y)=aY^2/2+bY^3/3+cY^4/4 ,
\]
because all additional terms use the already quadratic
cofactors of \(e,f,\mathcal LY^3-Y^4/4\).
The actual zero tap pays \(\mathcal LR\), without
affecting \(Y^j,d,YR\). The proposed next six-feature
donor frame is invertible if \(R_x\ne p_2(x)\):
after detecting old Euler by \(d\) and active zero by
\(R\), its four actual nonzero columns are pure degrees
one through three and \(Y R\). This is explicitly
checked, not deduced from clock count.

## Exact scalar completion by a five-root Gram solve

The pure ratio equations are homogeneous in clock
scale. Choose physical reverse early clocks
\[
       (s_{\rm phys},t_{\rm phys},w_{\rm phys},x_{\rm phys})
              =(2/3,1/3,5/39,1/10),\qquad \Gamma=3/2.
\]
The exact original equations give the bare ratios
\((1,3/2,169/70,33650/12519)\).
Both real fourth probes and the sixth donor independence
are verified over the rationals. Set the second old
Euler tap \(b=0\); its original independent cubic is
guaranteed by the displayed determinant.

Let \(E_4\) be the monic product of these four
nonzero early clocks, \(K(T)=T(T-1)\).
The five remaining nonendpoint roots are obtained from
\(W=J_5/132+\epsilon Q_4\), \(\epsilon=10^{-7}\).
Here the exact degree-four polynomial \(Q_4\) solves
the \(5\times5\) Gram system for \(K\) so that
\(\int_0^1 K Q_4 T^j\,dT=
\sum_{i=1}^4\gamma_i T_i^j/E_4'(T_i)\), \(0\le j\le4\).
The actual Gram determinant and original moments are
verified over the rationals. The \(KJ_5\) moments
through degree four are zero. Thus \(K E_4 W\)
has exact zero integral, and the four early bare
numerators are exactly \(\epsilon\gamma_i\).
The actual complete scalar rule integrates through
degree eleven.

Five disjoint rational sign brackets prove \(W\) has
five simple real roots, all strictly interior:
they are approximately \(0.0419144,0.2287765,
0.4757251,0.7228602,0.9118716\).
They are refined by exact rational bisection.
The third one supplies the physical old Euler scale
\(a\), and is the literal last nonendpoint scalar
match. The other four are used in increasing order
after the fourth nonzero receiver \(x\); the actual
\(T=0\) scalar is between the true \(t,w\) rows, and
\(T=1\) is the last reverse row. All scalar masses
are live with magnitude greater than \(10^{-7}\),
seven positive and four negative. Clock gaps
exceed \(0.028\).

## Actual strict fold and all original trees

At \(w\) use the literal \(Y,Y^2,d,R\) donor frame;
at \(x\) add \(Y^3\); the other original fourth
reads are just the exact ratio identities above.
All later use the real six-feature frame adding
\(YR\). The true separate zero receives from \(s,t\)
and a strict later receiver reads it with nonzero
tap. The 31 original clock/primitive words through
four are independently checked, including the
genuine zero quadratic, affine cubic, and quadratic
quartic cofactor spaces on actual scalar histories.

Duplicate the two real old histories with opposite
weights. After the active scalar zero, copy its
normalized reverse column into the negative old
origin column and subtract each same tap from the
earlier identical positive old origin. This changes
no true reverse profile and is strictly causal.
The old Euler negative and last scalar mate have
silent columns. These two matched signed pairs
and the primal origin give three true full-row
identities under the signed transpose and
\((I-TE)D_F\), retaining \(8+4+11-3=20\)
strict distinct physical rows. The separated primal
one still has live weight and a physically distinct
receiving row.

The original one-large-child telescope pays all
ordinary orders through ten: a bottom of size \(n\)
has factor \(X\), and with word length \(j\) the
cofactor-product degree is at most \(n-2+j-2\le6\)
when the actual word is nonzero. Intermediate
paired sources have degree at most \(4+m\) after
removing \(X\), and \(m+\ell\le3\) for word length
\(\ell\); their true cofactor degree is at most
\(\ell-2\), so these products are also paid by
the ten-site degree-eight leading sum. Signed old
pairs cancel and all nominal terms pay by the
actual exact scalar rule. This proves equality
algebraically.

Two independent literal rooted enumerations and
recursions validate all 1,205 actual order-ten
conditions outwardly. Each evaluates all 1,842
size-eleven trees and finds 700 separated nonzero
residuals. The first at
`[[][][][][[][][][][]]]` is approximately
\(-0.0001558044785351332970381\), strictly nonzero.
This is not an order-eleven or order-twelve tableau.

## Replay

`python3 -B gate.py | cmp - gate.log`

`python3 -B mesh.py | cmp - mesh.log`

`python3 -B physical.py | cmp - physical.log`

`python3 -B trees.py | cmp - trees.log`

`sha256sum -c MANIFEST.sha256`

Requires Python 3, SymPy and python-flint. Use
`RK_RESEARCH_DIR` for the pinned original rational
F8 builder when replaying out of tree.
