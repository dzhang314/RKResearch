# The calibrated marker is not shared at the original third-stage clock

**Result.** Throughout the real nineteen-stage late-surplus full-spread one-adjoint-escape ERK12 \((2,3)\) chart the shared root cannot equal \(t=c_3\). No hypothesis on the later shared placement or on the fifth clean determinant is needed. This does not exclude a shared marker on some other old clock.

If \(t\) is shared, \(t\ne0\) and the original terminal factor satisfies
\[
 D_5(t)=(2t-1)(66t^4-132t^3+84t^2-18t+1)=0 .
\]
Set \(z=c_6/t\). The [actual affine calibration](../erk12-late-surplus-two-layer-q-first-both-fits-regular/README.md) at the two distinct nonzero clean readings gives, on evaluating its root at normalized coordinate 1,
\[
 (z-1)z^2(3z^2-15z+20)D_5(2t)-8D_5(zt)=0 .
\]
Here \(z\ne1,2\) by the four distinct nonzero dirty clocks. For each of the two irreducible factors of \(D_5(t)\), reduce this last polynomial modulo the factor in \(t\) and divide by the two exact factors \((z-1)(z-2)\). The resulting cubic in \(z\) has a nonzero field norm. For the midpoint this is \(30z^3-57z^2+34z-4\) up to constant. For the quartic field the norm is irreducible of degree twelve. The replay computes both primitive integer norms and proves their irreducibility, without assuming a generic scale or selecting one real root.

For the degree-three field choose the simple place \(z=34\bmod41\); the recovered \(t\) is 21. For the degree-twelve field choose \(z=18\bmod43\); the original quartic and the reduced cubic condition have linear gcd in \(t\) with residue 9. In both cases the degree of the original fixed-\(t\) polynomial is preserved, so every true common \(t\) is integral at the place and its characteristic-zero gcd is linear: it is the reconstructed element of the whole \(z\)-field. The [original inlet necessities](../erk12-late-surplus-two-three-finite-inlet/README.md) require \(f_r(z,r,t)=R_3(z,r,t)=0\) at the same \(r=c_8/t\). At both places these two polynomials in \(r\) retain their full degrees four and eighteen and are relatively prime. The unit leading coefficient makes any putative common \(r\) integral at an extending place, giving a common residue root where none exists. Thus neither fixed-\(t\) component occurs.

This is an exact, scoped characteristic-zero exclusion, not a new Lean theorem or global stage bound.
