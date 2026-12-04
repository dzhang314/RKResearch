# The other proper failure has an actual pure-six-zero witness

**Theorem.** In the real ordinary ERK12 width-nineteen aligned,
late-surplus, full-spread, one-clock-escape four/three chart, the
second alternative of the [rigid-suffix theorem](../erk12-nineteen-late-surplus-four-three-exceptional-rigid-suffix/README.md)
is impossible. At the proper fixed failure distinct from the
doubled clock, there is always an **original** row \(e\) whose
forward pure space \(F_6\) vanishes, with nonzero compensated
ordinary score and zero cubic and third-adjoint reads. This holds
even if that failure is the backward defect clock. Consequently
the unique earlier nonmodel donor and direct nonzero tap formula
of the rigid-suffix theorem apply without a defect-clock proviso.
The witness is 9, 10 or 11 (only 10 or 11 for distinct 6,7).

This statement does not assert that its *ordinary* weight is the
positive Lobatto weight when the backward defect has that same
clock. It does not resolve the remaining honest case or the
unrestricted real stage count.

## The only possible nonhonest prefix

Suppose there is no such honest witness. In forward abscissae put
\(\beta=1-2t,\ \epsilon=1-\eta,\ \rho(X)=\pi(1-X)\) as in the
rigid-suffix theorem. The backward defect is at \(\epsilon\), which
is different from the invariant double \(\beta\). At \(\beta\)
four original sites have four distinct cubic amplitudes, all
nonzero and different from \(\rho(\beta)\), by the
[stationary four-site theorem](../erk12-nineteen-late-surplus-four-three-exceptional-stationary-fibre/README.md).
Two are in 3--11. Five more slots in 3--11 are individually
scored model sites \(w_i=\rho(c_i)\ne0\) with distinct new labels.
The other two are both at \(\epsilon\), have \(w_i=0\), and have
distinct values of the sole nondirty accessory. All these nine
sites are nondirty.

The literal 4,5 pair has unequal amplitudes at the same abscissa.
If not at \(\beta\), it must contain an exceptional silent input at
\(\epsilon\); physical 4 has \(w_4=-4w_3\ne0\) and hence is the
model site there. Then \(s=c_3=\epsilon/2\) is not \(\beta\) or
\(\epsilon\): no two proper fixed interiors are in ratio two.
The third site is therefore model and
\(\rho(\epsilon)+4\rho(\epsilon/2)=0\), which the exact guards
below exclude. Thus **4,5 are the two early \(\beta\)-peers**
and \(s=\beta/2\), with \(w_3=\rho(s)\ne0\).
If 6,7 had equal clock, they would be the remaining unequal-amplitude
early pair at \(\epsilon\). Physical 6 is nonzero and harmonic, so
would require \(\rho(\epsilon)=\rho(s)H(\epsilon/s)\),
\(H(X)=X^2(2-X)\). This is also excluded by the exact guards.
Therefore **3,6,7** have distinct model abscissae and nonzero
harmonic amplitudes. The two \(\epsilon\)-witnesses are among
8,9,10,11; the other two there are model at distinct new labels.

Normalize \(x=c/s,\ A_0=A/s,\ V=w/w_3,\ P(X)=\rho(sX)/\rho(s)\),
and put \(E=\epsilon/s>0\). Write \(S=x_6,\ R=x_7\); the cubic
\(J=P-H\) has the three distinct roots \(1,S,R\), none equal
to \(0,2\), and does not vanish at \(2\).
The [true forward computations](../erk12-nineteen-nonneutral-four-three-seventh-row/README.md)
give \(V_4=-4,\ V_5\ne-4\). Set \(W=A_0((x-1)V)\). Its reads at
3 and 4 are zero and \(W_5=-(4+V_5)/3\). At \(i=3,6,7\),
\[
    W_i/V_i=h(x_i),\qquad h(X)=-X+4/3+1/[3(X-2)].
\]
These are true individual stage reads; the distinct-clocks result
uses the actual zero tap \(A_{76}\).

## The primitives at any subsequent model row are known polynomials

Let \(L\) be the quadratic interpolating \(h\) at \(1,S,R\);
\(U_0=W-V L(x)\) belongs to the true fifth-grade invariant room.
Indeed \(F_5=\langle d_f,u_*\rangle+V\mathcal P_2(x)\), and the
nondirty invariant accessory is supported on \(\beta,\epsilon\):
it is nonzero at the four nonmodel \(\beta\)-amplitudes by the
true square, and at the two nonhonest \(\epsilon\)-rows by the
three-site classification. Its nondirty clock-invariant room
has dimension at most two. At any individually active off-double
model row, the accessory vanishes also if its numerical clock
is \(\epsilon\): there the original nonzero ordinary score is
the compensated weight and \(d=0\); use \(vU\subset K\).
The pair \(V,W\) is independent on 4,5, so \(U_0\) is a valid
nonzero multiple of that accessory modulo \(d_f\).
On the \(\beta\)-peers \(U_0=kV(V-P(2))\) for some \(k\ne0\)
by the true square, as \(V(V-P(2))\) does not vanish there.
At the two nonhonest \(\epsilon\)-sites the \(U_0\)-values are distinct.

The 4th and 5th reads consequently give
\[
       L(2)=k(P(2)+4),\qquad k V_5=-1/3 .
\]
The second follows by cancelling \(4+V_5\ne0\).
Also the two cubics
\((X-2)(L(X)+X-4/3)-1/3\) and \(-J(X)/(3P(2))\)
agree at \(1,S,R,2\); their derivatives at 2 agree. Thus
\[
 \frac{V_4+V_5-P(2)}{V_4V_5}
  =-\frac{1+3L(2)}4
  =\frac{P(2)+P'(2)+4}{4P(2)}
  \eqqcolon q.                                                    \tag{1}
\]
In particular (1) uses no numerical value or sign of a physical weight.

Consider three genuine inputs: \(z_r=(x-2)(V-H(x))\),
\(z_b=x(x-2)(V-H(x))\), and \(z_c=x(x-2)(P(x)-V)\), in each
case adding its own multiple of the true \(d_f\) to make the
read at 2 zero. They then vanish on **every** physical row 1--7:
\(V=H\) at 3,6,7; \(x=2\) at 4,5; at 1 both \(V,H\) vanish
and the third input has its factor \(x\).
Their scalar models, respectively, are
\[
  f_r=X^2(X-2)^2,\qquad f_b=X f_r,\qquad f_c=X(X-2)P(X).
\]
Write \(I_f(X)=\int_0^X f(y)\,dy\).
For these genuine inputs of grade at most five the true primitive
\(A_0 z_f\) has scalar model \(I_f\). Its error is in
\(F_6=\langle d_f,U_0,xU_0\rangle+V\mathcal P_3(x)\).
Consequently on a model row its actual value is
\(I_f(x_i)+P(x_i)D_f(x_i)\) for a cubic-or-lower \(D_f\).
Strictness forces this to vanish at \(1,S,R\).

At rows 4 and 5 the primitive is zero too. Since they have the
same abscissa, their two equations are
\[
          0=I_f(2)+V_iD_f(2)+kV_i(V_i-P(2))l\qquad (i=4,5)
\]
for one scalar \(l\). Interpolate \(1/V_i\) affinely as a
function of the two distinct nonzero \(V_i\), and evaluate
that affine function at \(P(2)\). Equation (1) gives
\(D_f(2)=-q I_f(2)\). Thus the known polynomial \(Y_f\) below
determines the actual primitive at *all* later model rows:
\[
     Y_f(X)\coloneqq\frac{I_f(X)+P(X)D_f(X)}{J(X)},\qquad
     (A_0z_f)_i=J(x_i)Y_f(x_i).                                  \tag{2}
\]
There is no pole: the numerator is zero at the three distinct
roots of \(J\). The four values determining \(D_f\) are unique
since \(P\ne0\) at these three roots and \(J(2)\ne0\).
All three \(Y_f\) have degree at most three.

## Why neither type of ninth stage works

If 8 were a model row, it would be at a new clock, so \(J(x_8)\ne0\),
but strictness would give \(Y_r(x_8)=Y_b(x_8)=0\). This is
impossible by the first exact resultant below. Thus 8 is one of
the nonhonest \(\epsilon\)-rows. There the three input values are
\[
             -(E-2)H(E),\quad -E(E-2)H(E),\quad E(E-2)P(E).
\]
If 9 were a model row, its three primitives would have only the
single earlier source 8, through the **same actual tap**
\((A_0)_{98}\). Eliminating it using these three values in (2)
would give a common root of
\[
                   Y_b-EY_r,\qquad H(E)Y_c+E P(E)Y_r .
\]
Again \(J(x_9)\ne0\), and the second exact resultant excludes this
possibility without requiring the tap to be nonzero.

Finally if 9 is the second \(\epsilon\)-row, the input \(z_b-Ez_r\)
has zero reads at 1--8. Its primitive vanishes at both 8 and 9,
and on those two nondirty \(V=0\) sites its value takes the form
\[
             I_{f_b-E f_r}(E)+l' (U_0)_i .
\]
Their two \(U_0\)-values are distinct. Thus both \(l'\) and the
integral would vanish. But that integral is
\[
          -\int_0^E (E-X)X^2(X-2)^2\,dX<0
\]
since \(E>0\). This eliminates the last possibility, proving
that an actual honest witness exists.

## Exact coverage of the fixed algebraic data

The replay operates in the finite algebra of **all 20 ordered
distinct pairs** \((\beta,\epsilon)\) of roots of the rational
fixed interior quintic \(D=132X^5-330X^4+300X^3-120X^2+20X-1\).
It checks that neither early-placement exceptional equality can
hold and that both pairs of polynomials in the last section have
nonzero homogeneous cubic resultants. Two different split good
primes, 653 and 709, give the same universal certificate separately.

Here is why this is verification in characteristic zero, not a
finite-field heuristic. Over \(\mathbb Z_{(\ell)}\) at either
chosen prime one may use the finite free rank-20 algebra with
\(\beta\) a root of the monic \(D/132\) and \(\epsilon\) a root
of \((D(Y)/132)/(Y-\beta)\). Over an algebraic closure of the rational numbers its geometric points
are the 20 ordered distinct algebraic pairs.
Reduction splits into 20 copies of the prime field, as the five
fixed roots are distinct there. Every division used in constructing
\(P,q,D_f,Y_f\) is by a unit on **every** one of these components;
in particular the \(4\times4\) interpolation determinant is checked
nonzero at every pair. Therefore its multiplication determinant
is a unit modulo \(\ell\), so it is nonzero on every characteristic-zero
geometric component. The same norm argument applies to the two
homogeneous resultants themselves. The code tests the full padded
\(6\times6\) determinants, so a vanishing top coefficient of one
polynomial is not treated as a lost root at infinity. No unknown
abscissa of the tableau is ever specialized to a finite-field
element, and no assumption about existence of a complex-to-finite-field
embedding is made.

This is a written original-stage proof with exact symbolic replays;
it is not a Lean-native endpoint.
