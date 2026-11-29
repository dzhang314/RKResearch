# Native real second clock and affine first driver

This checkpoint advances the
[exact ordinary and first-ghost reads](../dirk11-thirteen-native-ordinary-samples/)
on the selected real DIRK11 scalar branch.

* [DIRK11RealSecondClock.lean](../../lean/RKCert/ReviewedNative/DIRK11RealSecondClock.lean)
  defines the literal $L_2=(X-1)B-(1+t_0)C$ with
  $t_0=(r-1)/B(r)$. The first cubic gives $L_2(r)=0$.
  The shared contact register for the second clock is exactly
  $s=-[X]L_2/[X^2]L_2-r$, with a swept kernel check for the
  nonzero leader. The linear deflation $D_L=L_2/(X-r)$
  has $D_L(s)=0$. The polynomial relation $L_2=(X-r)D_L$
  holds at every real test point. It also proves
  $1-\ell t_0=B(1)/B(r)$ and the live actual Möbius relation
  $r=(1-\mu t_0)/(1-\ell t_0)$.
* [DIRK11RealMobiusDriver.lean](../../lean/RKCert/ReviewedNative/DIRK11RealMobiusDriver.lean)
  checks the exact cleared factor for $L_2(r)$:
  $$L_2(r)=-\frac{(\ell-\mu)g}
     {10(2p+3)(1-\ell t_0)^2},$$
  where $g$ is the primitive affine driver in $\ell,\mu$ from
  the [ordinary squared-diagonal calculation](../dirk11-thirteen-weighted-first-second-ghost-zero-diagonal/).
  Hence the actual real driver is zero. This uses live $B(1)$
  and the checked Möbius denominator. It does not divide by the
  coefficient of $\mu$ in the affine driver and introduces no
  generic-fibre restriction.

The ordinary squared-diagonal identity and the second ghost's
surplus read are **not** claimed as kernel theorems here. The exact
characteristic-zero symbolic proof exists separately. The eventual
physical width-13 Lean assembly remains a separate step.

    cd ai-generated/lean
    lake build RKCert.ReviewedNative.DIRK11RealMobiusDriver

Both checked declarations use only standard Lean axioms; see
[verified.txt](verified.txt).
