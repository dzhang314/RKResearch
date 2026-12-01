# Original two-row cubic inlet and the last eight-donor affine quartic exit

**Result.** In the protected real width-nineteen
[nonzero-origin affine regular quartic](../erk12-nineteen-aligned-five-seven-five-head-solitary-affine-quartic-donor-cut/README.md),
the remaining physical \(i=9\), active-5, full first-eight \(E_4\)
chart is impossible. The prior fixed-\(p\), active-four, and deficient
active-five exits then give \(10\le i\le13\) for the literal
silent honest \(\xi\), and at least one of its actual nonzero taps
is from strictly after physical 8. The world-wide width bound
is unchanged. The two-row inlet below does not require full \(E_4\),
a particular eventual honest cutoff, or a choice of active \(p\)-peer.

Use true rooted grades (size minus one), \(C=\operatorname{diag}(c)\),
and \(JQ(a)=\int_0^a Q(X)\,dX\).
The linked chart provides \(d=d_2e_2,\ v=Ad,\ m=A(Cv),\ d_2\ne0\),
and the genuine \(F_3=\langle d,v\rangle,\ F_4=\mathbb R d+vP_1(C),\
F_5=\mathbb R d+vP_2(C)+\mathbb R m\).
Put \(u=v/v_3,\ \widehat m=m/v_3,\ t=c_3\ne0,\ p=c_4=c_5=2t\),
and \(x=c_6,\ y=c_7,\ z=c_8\).
Let \(P\) be the monic quartic \(D/[132(X-\xi)]\) for
\(D=132X^5-330X^4+300X^3-120X^2+20X-1\), and \(g=P/P(t)\).
True active sites satisfy \(u=g(c),\ \widehat m=g(c)\mathcal M(c)\)
for the cubic \(\mathcal M=M/R\).
The donor census guarantees distinct \(t,p,x,y,z\) and nonzero
\(g\) at these sites, but does not initially make \(x,y\) nonzero.
If \(T(p)=0\), the active \(p\)-peer is actually raw, and these
actual fits still apply. No positive or nonzero ordinary weight
at the active peer is presumed.

## 1. A common literal cubic at physical 6 and 7

The [original primitive calibration](../erk12-nineteen-aligned-five-seven-five-head-solitary-affine-fixed-p-eight-donor/README.md#2-compensated-primitive-equations-on-the-original-rows)
uses neither \(p=\xi\) nor the order of the active peers.
There \(u_4=-4,\ u_5=\tau\ne-4\) are the actual reads,
the true \(Au=(t-C)u\) comes from actual 2/3/4,
and the removed literal raw-2 tap in each scalar power is
\(A_{a2}c_2^j=(t^2/2)c_2^{j-1}u_a\).
The genuine compensated scalar primitives (grades two through five) are
\[
 S_j(s)=s^{j+1}/(j+1)+g(s)q_j(s)+\mu_j\widehat m(s),\quad
 (q_1,q_2,q_3)=(-t^2/2,-t^3/3,t^3(X-p)/4),\quad
 (\mu_1,\mu_2,\mu_3,\mu_4)=(0,0,0,-t^3/5)
\]
with \(q_4\) quadratic and \(q_4(t)=-t^5/5,\ q_4(p)=2t^5/5\).
One pools both physical \(p\)-taps only for a scalar clock power.
The compensated stage is always literal physical 2, even at
a clock collision.

At row 6 only \(t,p\) are nonzero labels after compensation.
Using its original \(X(X-t)(X-p)\) donor annihilator gives
\[
 0=S_3(x)-3tS_2(x)+2t^2S_1(x)
      =(x-p)(x^2(x-p)+t^3g(x))/4 .
\]
The true \(x\ne p\) therefore gives \(g(x)=f(x)\) for
\(f(X)=X^2(p-X)/t^3\), and \(g(x)\ne0\) excludes \(x=0\).
By \(\widehat m=pAu+A(C-p)u\), the two-label pool would give
\(m_6(s)=-s^2+s^3/(3t)+(8t^2/3-2ts)g(s)\).
The factor \(C-p\) clears both \(p\)-peer reads.
Reducing \(X^3\) to \(7t^2X-6t^3\) on \(t,p\) and using the
true fourth moment at \(x\) yields
\[
 q_4(x)=2t^4(3t-x)/5-x^2(x-p)^2(x+4t)/(5g(x))
       =t^3(x^2-2t^2)/5 .
\]
The three literal values at \(t,p,x\) then give
\(q_4(X)=t^3(X^2-2t^2)/5\).

At row 7 the actual compensated nonzero labels are \(t,p,x\).
Interpolating \((X-p)g(X)/X\) on them adds
\((X-t)(X-p)(t-x)/t^3\) to the two-label line:
the divided difference of \(g(X)/X\) at \(t,x\) is
\((t-x)/t^3\), using \(g(t)=1,g(x)=f(x)\).
Thus
\(\widehat m(y)=m_6(y)+(t-x)(S_3(y)-3tS_2(y)+2t^2S_1(y))/t^3\),
with no division by \(y\).
Apply the genuine fourth moment to
\(X(X-t)(X-p)(X-x)\). For \(a=x/t,\ b=y/t,\ G=g(y)\), it gives
\[
 \frac{S_4(y)-(3t+x)S_3(y)+(2t^2+3tx)S_2(y)-2t^2xS_1(y)}{t^5}
       =-\frac{(a-b)(b-2)(G+b^3-2b^2)}5=0 .
\]
Since \(a\ne b,\ b\ne2\), this gives \(g(y)=f(y)\).
The actual \(g(y)\ne0\) excludes \(y=0\).
The third scalar combination at \(y\) now vanishes, and
its literal primitive sum is \(A_{7,6}x(x-t)(x-p)\).
Thus the **original** \(A_{7,6}=0\).
This uses no merging, and is valid for either physical \(p\)-peer order.

## 2. The genuine honest quadrature and row-eight cubic read

If the honest \(\xi\)-receiver were supported only on the first eight rows,
its through-six honesty would give a strict ordinary order-six prefix
with scaled output \(A_{i,\cdot}/\xi\).
The earlier seven-donor result forces \(A_{i,8}\ne0\).
In its full-\(E_4\) alternative the actual adjoint residual
\(A_{i,\cdot}A-A_{i,\cdot}(\xi I-C)\) annihilates the entire first-eight
space by the true Fubini test at grade \(4+1=5\).
The literal last column is zero, therefore \(z=\xi>0\).
The new elimination below is for original active 5; \(p=\xi\)
has already been excluded in this eight-donor setting.

Put \(B_6=X(X-p)(X-z)(X-t)(X-x)(X-y)\).
The actual \(A_{i2}=0\) because \(v_i=0\).
For the true \(A_i C^2u=0\) use scalar interpolation of \(X^2g\)
by its remainder mod \(B_6\), integrated by the literal degree-five
scalar quadrature. The nominal-minus-actual raw-4 read is
\(p^2(g(p)+4)\). Its original contact is
\(p\,v_3(g(p)+4)A_{i4}=J[XP_{\rm fit}](\xi)\), \(P_{\rm fit}=v_3g\),
so this correction is \(pJ[Xg](\xi)\); there is no origin contribution.
Hence the actual necessary equation is
\[
                         J B_6(\xi)=J[X(X-p)P](\xi).      \tag{1}
\]

At physical 8, §1 gives \((X-p)g(X)/X=-X(X-p)^2/t^3\)
on each compensated donor label \(t,p,x,y\), including the \(p\)-pool
where both sides vanish. Thus the true
\(\widehat m(z)=p(t-z)g(z)-4S_2(z)/t+4S_3(z)/t^2-S_4(z)/t^3\).
Inserting the paid \(q_4\) and moving its \(\widehat m(z)/5\)
contribution to the left gives
\[
 \mathcal M(z)=\frac{13t^2}6-\frac{5tz}4-\frac{z^2}4+
                 \frac{z^3(-20t^2+15tz-3z^2)}{12t^3g(z)}. \tag{2}
\]
Only \(t\ne0,\ g(z)\ne0\) are needed for this evaluation.

Set \(B_\star=P-P(t)f=D_3(X)(X-\rho)\),
where \(D_3=(X-t)(X-x)(X-y)\) and \(\rho\) is the remaining
root counted with multiplicity. The argument permits \(\rho=t,x,y\)
as multiplicities; \(\rho\ne p\) because \(B_\star(p)=P(p)\ne0\).
Define the quartic of degree at most four
\[
 V(X)=(p-X)(\mathcal M(X)-8t^2/3+2tX)-(t^2/3)(X-3t).
\]
By \(m_6/g\) and the literal \(g=f\) at \(t,x,y\), the polynomial
\(V\) vanishes at all these three points.
Original active 5 has
\(\mathcal M(p)=-4t^2(1+P(t)/P(p))/3\); it follows that
\[
 V(p)=t^3/3,\qquad V'(p)=t^2(4P(t)-P(p))/(3P(p)).
\]
Thus \(V/D_3\) is exactly the line determined by these two conditions,
with \(D_3(p)\ne0\). Equation (2) fixes its value at \(z=\xi\).

## 3. Two degree-preserving eliminants

Let \(U_*=t^3,\ P_t=P(t), P_p=P(p), P_z=P(z)\) and
\(\overline C=U_* B_\star/(X-t)=U_*X^3+a_2X^2+a_1X+a_0\).
The latter is polynomial over the parameter ring by exact synthetic division.
The scaled remaining root \(r=U_*\rho\) satisfies
\[
                        r^3+a_2r^2+U_*a_1r+U_*^2a_0=0.
\]
Define
\[
 D^\#(X)=(X-t)[U_*^2X^2+U_*(a_2+r)X+U_*a_1+a_2r+r^2]
                   =U_*^2 D_3(X).
\]
The first polynomial condition is (1) multiplied by \(U_*^2\):
\(E=J[X(X-p)(X-z)D^\#](\xi)-U_*^2J[X(X-p)P](\xi)=0\).
To clear the second use \(A_*=t^3P_p,\ B_*=t^2(4P_t-P_p)\) and
\[
\begin{aligned}
 d_* &= 12t^3P_z,\\
 C_* &= (p-z)[-3t^3P_z(z-t)(z-p)+z^3(-20t^2+15tz-3z^2)P_t]
                         -4t^5P_z(z-3t).
\end{aligned}
\]
This is (2)'s \(d_*V(z)\) after substitution.
The line \(V/D_3\) gives the second necessary polynomial
\[
 G=3P_p C_* D^\#(p)^2
   -d_*D^\#(z)[A_*D^\#(p)+(z-p)(B_*D^\#(p)-A_*D^{\#\prime}(p))]=0.
\]
All denominator guards are actual:
\(t,P_t,P_p,P_z,D_3(p)\ne0,\ z=\xi>0\).
There is no bilinear-solve denominator or discarded repeated-root branch.

Take multiplication determinants of \(E,G\) in the scaled cubic
algebra. Evaluation at the actual root shows each determinant
vanishes, even at a multiple root of the cubic.
The exact replay computes raw degrees **26,87**
in both \(\mathbb Q\) (midpoint) and the irreducible quartic
coefficient field of the other omitted clocks. It verifies distinct
exact divisions by \(p^{12}\) and \(p^{38}\), respectively,
leaving degrees **14,49**. This removes only the actual nonzero \(p\).
For the quartet, irreducibility is the Eisenstein reduction in the
[deficient active-five proof](../erk12-nineteen-aligned-five-seven-five-head-solitary-affine-active5-deficient-eight-donor/README.md).
Every coefficient reduces modulo 479 and both full degrees
are preserved at 240 and the four quartet residues.
The leading pairs at \(64,163,240,317,416\) are
\((287,127),(358,195),(454,337),(331,14),(23,345)\).
Each finite pair has an explicit Bézout identity.
Thus the characteristic-zero resultants are nonzero and the actual
simultaneous root is impossible.

## 4. Chronological join and replay

The donor cut gives \(9\le i\le13\).
If all original taps past physical 8 are zero, the same genuine
receiver has precisely the eight-donor through-six tests above;
strictness gives the same original profiles on those donors.
The prior [fixed-\(p\) exit](../erk12-nineteen-aligned-five-seven-five-head-solitary-affine-fixed-p-eight-donor/README.md)
handles \(p=\xi\). For \(p\ne\xi\), use active-four
[deficient](../erk12-nineteen-aligned-five-seven-five-head-solitary-affine-active4-eight-donor/README.md)
and [full](../erk12-nineteen-aligned-five-seven-five-head-solitary-affine-active4-full-eight-donor/README.md)
exits, where §1 here earns \(x,y\ne0\) for the latter.
For active five, the [deficient exit](../erk12-nineteen-aligned-five-seven-five-head-solitary-affine-active5-deficient-eight-donor/README.md)
and the full exit above apply. These reductions use only the first eight
physical donors and the through-six grades of the genuine receiver.
Thus \(10\le i\le13\) with a nonzero tap beyond row 8,
not exclusion of receivers genuinely using row 9 or later.

With python-flint (checked version 0.9) run

    python -B replay.py mid
    python -B replay.py quartic
    python -B emit_lean.py > FullActive5EightGates.lean

The replay uses the public coefficient-field helper in the deficient
active-five directory without writing into that directory.
The stock Init modules verify the explicit two-row coefficient
factorizations and the five finite Bézout and leading-degree
checks. The real RK inference and characteristic-zero calculations
are written and exact Python, not a native Lean tableau theorem.
