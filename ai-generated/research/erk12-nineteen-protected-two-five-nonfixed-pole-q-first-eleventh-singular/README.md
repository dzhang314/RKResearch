# Excluding the q-first eleventh-row pole with singular old repeated clean fit

**Result.** Retain the protected \((2,5)\) real strict
nineteen-stage ordinary rooted ERK12 active nonfixed pole.
Suppose the inlet is \(q7,u8\) and the later pole peer is
physical 11. The [q-first theorem](../erk12-nineteen-protected-two-five-nonfixed-pole-q-first-third-repeat/README.md)
already forces the pole at \(t=c_3\) and actual clean 9
at the fourth dirty clock \(u\).
Write \(z=q/t,\ r=u/t\) and
\(D(X)=S_5(X)+(3+z+r)/5\), in its original normalization.
Then \(D(r)=0\) is impossible.
Both neutral and nonneutral are covered.
The case \(D(r)\ne0\), the u-first inlet, later pole
peers, and the unrestricted real width stay open here.

Use the actual grade-six \(W\)-coefficients \(S_5,S_v,L\)
of the [q-first amplitude proof](../erk12-nineteen-protected-two-five-nonfixed-pole-ninth/README.md)
and all normalization conventions there. Thus
\(S_v=-3S_5,\ 3S_5+1-L=-X\), \(V=v_u/v_3\ne0\);
the normalized scalar labels \(1,2,z,r\) are distinct
and nonzero. Let \(x=c_{10}/t\). There is already a clean
row at \(r\); the pole is at 1 and the later peer is at
11, so actual 10 is another clean nonterminal and
\(x\ne0,1,2,z,r\). The actual \(d\)-tap is zero on
these clean rows and on the pole-peer difference;
its numerical clock is not required to be new.

## 1. The exact singular clock and the forward primitive

Set
\[
 \begin{aligned}
 K(X)&=X(X-2)(X-z),& E_r&=(X-1)K,&
 E_1&=(X-r)K,& E&=(X-r)E_r,\\
 B_r&=JE_r,& \mathcal B&=JE ,
 \end{aligned}
\]
with \(J\) integration from zero.
The actual \(AE\) read is zero both at the clean
9 with normalized clock \(r\), and at clean 10 with
normalized clock \(x\). In the latter donor prefix
the new earlier clean \(r\) is still on the same
numerical hull. The original fifth primitive gives
\(D(y)W_y=-\mathcal B(y)\) for these actual rows.
In particular \(D(r)=0\) requires \(\mathcal B(r)=0\).
As in the ninth-row proof, \(D(r)=0\) forces
\(r=(z-2)(3z-5)/(2z-5)\) and makes \(2z-5\ne0\).
Substitute into \(\mathcal B(r)\). The exact
factorization is
\[
 \frac{(z-3)(z-2)^3(3z-5)^3(z^2-6z+10)(9z^2-46z+60)}
                 {12(2z-5)^6}.
\]
The original guards exclude \(z=2\) and \(3z-5=0\)
(the latter would give \(r=0\)).
Both displayed quadratics have negative discriminant
and positive leading coefficient. Hence
\[
                              z=3,\quad r=4.
\]
In particular \(D(X)=-(X-4)/2\), \(D(1)=3/2\), and
\[
 W_x=x^2(x-4)(2x^2-8x+9)/6,\qquad
 M_x=W_x-5B_r(x)=-x^2(x-3)(x-2)(4x-9)/6 .
\]
Here all divisions at real clean 10 are valid
because \(x\ne4\); no division was made by \(D(r)\)
at the actual clean 9.

## 2. The actual fourth clean row and the advancing pole

Let
\[
 \begin{aligned}
 C_*&=z+2+\tfrac1{5(r-1)}-\tfrac{V}{5r(r-1)}
                       -\tfrac35(3+z+r),&
 M_r&=W_r-5B_r(r),\\
 N(X)&=(-E_1(X)+(V/r)E_r(X))/(r-1),&
 H&=-JE_1+(V/r)JE_r-3(r-1)JE .
 \end{aligned}
\]
The [q-first clean9 proof](../erk12-nineteen-protected-two-five-nonfixed-pole-q-first-third-repeat/README.md#1-two-genuinely-paid-equations-on-the-actual-clean-row)
gives the exact polynomial identity
\(H/(r-1)=-K^2/2-5C_*B_r\), and the true clean9
equation \(C_*M_r=K(r)^2/2\).
These are unconditional in the singular chart:
both \(C_*,M_r\ne0\).
Also \(H'/(r-1)=N-3E=-K K'-5C_*E_r\).

At the actual clean 10 let \(\kappa=A_{10,9}/t\).
As row 9 is clean, its distinct physical \(r\)-tap
has zero \(v\)-contribution despite the numerical
coincidence with old dirty \(u8\). In the two
previously calibrated grade-six clean contacts,
subtract its scalar tap at \(r\) before summing the
old dirty \(v\)-amplitudes and restore the separate
\(w\)-read \(\kappa W_r\) in \(Aw\).
The genuine \(A(C^2v)\) contact and the fifth
primitive then give
\[
                C_* M_x=K(x)^2/2+\kappa N(r) .
\]
Indeed the \(A(C^2v)\) clean formula before
the new tap correction is
\((\chi-S_v(x))W_x+JN(x)=0\), with
\(\chi=C_*+3(3+z+r)/5\). The extra clean \(r\)
subtracts precisely \(\kappa N(r)\); use
\(S_v=-3S_5\) and \(D(x)W_x=-\mathcal B(x)\).

The corresponding actual \(Aw\) equality
factors as
\[
                           0=(r-x)M_x+\kappa M_r .             \tag{1}
\]
For a coefficient check, start with the
[q-first true \(Aw\) split](../erk12-nineteen-protected-two-five-nonfixed-pole-q-first-third-repeat/README.md#2-the-independent-aw-read-forces-the-repeat).
In its scalar sums the correction to the
\(\sum W_0P_\lambda\) term is \(-\kappa W_0(r)\);
in \(Aw\) the true extra read is \(\kappa W_r\).
The \(P_r\)-term after the \(A(C^2v)\) elimination
has coefficient
\(\tfrac54\gamma E_r(r)\) with
\(\gamma=[V+r^2(r-2)]/[r(r-1)]\).
It therefore contributes \(-5\kappa\gamma E_r(r)/4\)
in addition to the earlier clean formula.
Replacing \(C_*M_x\) by the displayed true
condition adds \(5\kappa N(r)/4\).
The total extra multiplier is
\(W_r-W_0(r)-5r^2(r-2)^2(r-z)/4=M_r\),
the latter polynomial identity replayed below.
This proves (1) without assuming the tap zero.
Let \(\tau=N(r)/M_r\); combining the two true
clean equations gives
\[
                 [C_*-(x-r)\tau]M_x=K(x)^2/2.                \tag{2}
\]

At the actual later pole peer, take its incoming
row difference from the first pole row, divide
by the genuine nonzero \(\Delta W\), and let
\(\lambda,\mu\) be the actual normalized taps
into clean rows 9 and 10.
The true \(AE\) difference gives
\(\mu E(x)=D(1)\): the old hull and clean 9
are all zeros of \(E\). Its first three scalar
moment differences are zero and its fourth is
\(-1/5\). The two actual extra clean taps enter
\(A(C^2v)\) with the respective corrections
\(-\lambda N(r),-\mu N(x)\) in the same cleaned
pool as above. Substituting \(S_v=-3S_5\) and
\(D(1)=\mu E(x)\) gives
\[
          C_*=\lambda N(r)+\mu[-K(x)K'(x)-5C_* E_r(x)] .      \tag{3}
\]
These terms are all actual grade-six reads,
not another calibration of \(S_v\).

The same actual \(Aw\)-difference and the real
scalar pools give
\[
                          \lambda M_r+\mu M_x=1+5D(1)-r.
                                                                    \tag{4}
\]
Here is one explicit audit of the moment combination.
After using the \(A(C^2v)\) split as in (2), the
ungrouped correction at a clean clock \(X\) in
the \(Aw\) residual is
\(W_X-W_0(X)-5\gamma E_r(X)/4\).
The remaining scalar term is
\(S_5(1)/2-1/2-L(1)-\gamma/4\),
where \(M_3=0,\ M_4=-1/5,\ M_5=S_5(1)\)
are the actual differences.
Using \(\gamma=2z-2r-5C_*\), insert (3) into
the resulting \(5C_*/4\) term.
The \(C_*E_r\) corrections cancel; the
constant is \(r-1-5D(1)/2\), and the
new subtracted polynomial at a clean donor is
\(W_0+\tfrac52(z-r)E_r+\tfrac54 K K'\).
Adding the remaining \(5D(1)/2\) as an
\(E\)-moment replaces that polynomial by
\(W_0+\tfrac52(z+X-2r)E_r+\tfrac54K K'=5B_r+5E\).
The last equality is an exact scalar identity
verified in the replay. As \(\lambda E(r)+\mu E(x)=D(1)\),
the residual becomes \(r-1+\lambda M_r+\mu M_x-5D(1)\).
This is (4).

For \(z=3,r=4\), \(V=-56-60C_*\) by definition,
\(N(r)=2V\), and \(C_*M_r=32\);
thus \(\tau=V C_*/16\).
Also \(1+5D(1)-r=9/2\).
Eliminate \(\lambda,\mu\) in (3),(4) using
\(\mu E(x)=3/2\) and \(E(x)\ne0\). The result is
\[
   (C_*-\tfrac92\tau)E(x)
       =\tfrac32[-\tau M_x-K(x)K'(x)-5C_* E_r(x)] .            \tag{5}
\]
Equations (2),(5) are quadratics in the actual
\(C_*\). Their padded quadratic determinant
is, up to a nonzero rational factor,
\(x^6(x-4)(x-3)^4(x-2)^4\) times
\[
                G(x)=12x^7-476x^6+3663x^5-12046x^4
                         +20669x^3-20038x^2+8760x+3456 .
\]
All deleted factors are guarded by the literal
clean-clock distinctness and nonzero entrance.
A finite common \(C_*\) implies the determinant
zero even if a leading coefficient specializes away.

## 3. The two genuine scalar marker gates

Since the original pole is at the forward \(t\), and
\(W_p=-4/3,\ W_q=W_0(3)=-9/2\), the actual p/q
marker equality \(F(c)=wQ(c)\) gives
\(2D_5(3t)-9D_5(2t)=0\).
On the actual clean10 with the already earned \(W_x\),
comparison with the same p-probe gives
\[
           4D_5(tx)+x(x-1)(x-4)(2x^2-8x+9)D_5(2t)=0 .
\]
These follow by canceling only the actual nonzero
\(t,x\) and \(p\)-calibration, with \(Q(t)=0\).
No sign assumption or ordinary order of a prefix is used.
The two degree-at-most-five functions in \(t\)
therefore have zero padded \((5,5)\) determinant
at an actual root \(x\) of \(G\).

Run `python -B replay.py`. It checks the exact
singular and primitive factorizations, and all the
unit guards of the two finite tests. At 13 and 29
the degree-seven \(G\) has unit leader and its
reduction is irreducible. In these residue fields
the descending coefficients of the padded determinant
are \([2,-1,-6,-2,0,-1]\) and
\([-8,14,2,-13,4,4,4]\), respectively.
The coefficients in the two marker polynomials are
integral, and the denominator 12 for the monic \(G\)
is a unit in these places. An original real root of
\(G\) is algebraic and integral there; the original
determinant would reduce to zero in its residue
extension if zero, while each checked residue is
nonzero. The actual \(t\), \(C_*\), and any actual
tap are not reduced.

This is an exact original proof in the stated singular
eleventh-row chart only, not a native Lean theorem or
a new unrestricted stage bound.
