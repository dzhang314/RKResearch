# A moving twelfth clock forces a singular point of the actual inlet curve

**Theorem.** Retain the real nineteen-stage late-surplus, full-spread
one-adjoint-escape ERK12 case with head lengths \((2,3)\). Write
\(t=c_3,\ z=c_6/t,\ r=c_8/t,\ x=c_{10}/t,\ y=c_{11}/t\). Then
\(y\ne x\). If \((z,r)\) is a smooth point of the irreducible
[inlet curve](../erk12-late-surplus-two-three-finite-inlet/README.md)
\(M_{135}=0\), the twelfth clock has only finitely many possibilities,
all real algebraic. The entire nineteen-clock string is then finite
over \(c_2\) (the fibre over a fixed \(c_2\) is finite). This is sharper
than the [two-free-clock theorem](../erk12-late-surplus-two-three-two-free-clocks/README.md)
on the smooth part. No claim is made yet that every genuine inlet
is smooth or that \(c_2\), the tableau, or its coefficients are fixed.

## Why stages 10 and 11 cannot have the same clock

In the [rigid census](../erk12-late-surplus-two-three-rigid-final-seven/README.md)
a duplicate early clean occurs only at an active shared root. The only
permitted extra dirty row is at an active shared double; in that
alternative **no** early clean is at its clock. Since 10 is clean,
\(y=x\) would therefore give a pair of clean stages at
the nonzero fixed clock \(\xi=tx\). The only capacity for a *second* early clean with this
clock is at an active unmarked root: the half, double, and either
newly scored clock have at most one earlier clean each. At an active
unmarked root the two early clean measurements have nonzero
determinant against \(1,w\), so their normalized readings
\(W_{10},W_{11}\) differ.

The genuine grade-five charge \(g_f\) vanishes through stage 10.
Its advance vanishes through 11 by strictness. The difference of
these last two clean reads is \(\Psi(x)(W_{11}-W_{10})\), so
\(\Psi(x)=0\). This pays the **second** actual quadratic \(B_2(x)=0\)
of the [old clean-pair calculation, §3](../erk12-nineteen-protected-two-five-active-shared-q-first-eleventh-clean/README.md):
its algebra uses the regular scalar fit \(D(x)M_x=-B_*(x)\),
\(x-r\ne0\), and precisely this zero of \(\Psi\), not a later
commutator. The first equation \(A_2(x)=0\) is the original
clean10 equation. The nonshared anchors \(2,z,r\) pay the original
marker normalization and the two quartic probes at \(z,r\);
\(x\ne0,1,2,z,r\), \(D(r)D(x)M_r\ne0\) are already proved.
These are exactly the inputs of the [midpoint](../erk12-nineteen-protected-two-five-active-shared-q-first-eleventh-midpoint/README.md)
and [nonmidpoint](../erk12-nineteen-protected-two-five-active-shared-q-first-eleventh-quartic/README.md)
exclusions. Both use only these two marker probes, **not** the optional
third probe at a later clean in the old write-up. The five nonzero
fixed roots are exhausted, so \(y\ne x\). None of the old proof's
smaller global seventh-grade rank assumptions are transferred.

## How a twelfth clock can evade the known quadratic

Keep \(W_d=3\Lambda,\ W_n=-2X D_5(tX)\) and the polynomial
\(N=W_d Jp+\Psi W_n\) of the
[finite-eleventh theorem](../erk12-late-surplus-two-three-finite-eleventh/README.md).
Here \(g_f\) has clean read \(p-\tau W\). The coefficients of \(N\)
are fixed by the finite algebraic inlet. If \(N\equiv0\), we already
know that \(c_{12}=\xi\), the shared fixed root. Otherwise \(N\)
has at most seven roots. If 12 is an extra dirty row the rigid census
gives its fixed shared clock. Thus aside from a finite algebraic
list assume that stage 12 is clean, \(k=c_{12}/t\) is not a
root of \(N\), is not the calibrated marker root, and \(k\ne y\).

There is then a **nonzero** measured advance at physical 12:
\((\widehat A g_f)_{12}=N(k)/W_d(k)\), for \(\widehat A=A/t\).
The commutator \(\mathcal R=\widehat A^2+\widehat A\widehat C-
\widehat C\widehat A\), \(\widehat C=C/t\), maps any grade-five
input into the pure seventh-grade space. The five dirty indicators
and four independent early clean probes leave at most one dimension
zero through 10. Both \(\mathcal Rg_f\) and \(\mathcal R U_E\)
belong to that subspace, for the genuine grade-five \(U_E\) zero
through 9 with \(U_{E,10}=E(x)\ne0\).
But \(\mathcal Rg_f\) vanishes through 11, and at 12 reads
\((y-k)(\widehat A g_f)_{12}\ne0\). Consequently
\(\mathcal R U_E\) is zero at 11. Its eleventh entry is
\((x-y)\widehat A_{11,10}E(x)\); hence \(A_{11,10}=0\).

Interchange 10 and 11 in this actual tableau. Strict explicitness is
preserved by the literal zero tap. All the flags and rank equalities
are equivariant under this coordinate permutation, their reverse
endpoint at 18 is unchanged, and the two-layer clean-first inlet
through 9 is untouched. The [uniform physical tenth-stage
theorem](../erk12-late-surplus-two-layer-q-first-uniform-ten/README.md)
and the regularity theorem apply in the permuted tableau as well.
Thus the two distinct normalized clocks \(x,y\) are both new cleans
with exactly the same eligible nine earlier donors; the raw8 and
clean9 remain separate. Applying the *same original tenth-stage*
equations before and after the swap, we obtain
\[
 f_r(z,r,t)=0,\qquad A_2(z,r,j)=Z_q(z,r,t,j)=0
 \quad (j=x,y).
\]
Here \(A_2\) is a nonzero polynomial of degree at most two by the
two-anchor argument, and \(Z_q\) is the undivided marker polynomial
after the four original forbidden factors have been removed. No
marker value at \(x\) or \(y\) is divided by. Since the two finite
roots are distinct, the specialized \(A_2\) has degree exactly two,
a nonzero leader, and \(A_2\mid Z_q\).

## Two simple roots give a double zero in the plane of inlet parameters

Work in the formal power series ring over the reals in the two
increments of \(z,r\) at the proposed point. Write \(\mathfrak m\)
for its maximal ideal. The unit-leading quadratic \(A_2\) splits
there into its two monic linear factors with roots \(X_1,X_2\)
lifting \(x,y\): the roots are simple, so the formal implicit-function
recursion applies. Both roots are independent of the scale variable
\(T\). Set \(V_i(T)=Z_q(z,r,T,X_i)\). The first padded resultant
\(R_3=\operatorname{Res}_X(A_2,Z_q)\) is a unit independent of
\(T\) times \(V_1(T)V_2(T)\); the unit is the quadratic leader
cubed, up to the nonzero rational primitive normalization.
Homogenize \(V_1,V_2,f_r\) to their padded degree five in \(T\).
Multiplicativity of the homogeneous resultant gives
\[
 \operatorname{Res}_T(f_r,R_3)
  =(\text{unit})\,\operatorname{Res}_T(f_r,V_1)
                    \operatorname{Res}_T(f_r,V_2).
\]
Both factors on the right belong to \(\mathfrak m\): at the base
point both pairs have the common finite homogeneous root
\([T:1]=[t:1]\). Therefore the left side belongs to
\(\mathfrak m^2\), even if high scale coefficients vanish or a
specialized \(V_i\) is identically zero.

The original exact projection factors as a constant times
\(z^{25}(z-2)^{10}r^5G_2^5 M_{135}\). The other factors are units
here by the regular inlet and the
[exclusion of the entire \(G_2\) branch](../erk12-late-surplus-two-three-formal-root-exclusion/README.md).
It follows that \(M_{135}\in\mathfrak m^2\), that is,
\(M_{135}=\partial_zM_{135}=\partial_rM_{135}=0\) at the inlet.
On its smooth part the exceptional case just supposed is impossible.
Thus \(c_{12}/t\) is among the roots of \(N\), the calibrated marker
root, or \(y\) when \(N\ne0\); when \(N=0\) the cited shared-root
conclusion suffices. This proves the claim using the already finite
inlet and the finite clock reconstruction after \(c_2,c_{12}\)
are fixed. The singular points are a finite algebraic set in the
plane, but that fact alone is **not** a bound on clocks above them.

The replay checks the commutator and the padded double-resultant
mechanism, including specialization with vanishing leaders.
The existing primitive projection and the two fixed-root exclusions
are separately pinned. This is a scoped written proof, not a
Lean theorem or an improvement of the unrestricted real interval.
