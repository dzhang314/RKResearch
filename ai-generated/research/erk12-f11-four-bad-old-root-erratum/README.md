# Correction to the ERK12 four-bad old-site calculation

The claimed Radau-weight restriction is withdrawn. The two former
center exclusions that used it are not proofs for the actual RK tableau.
This correction does not affect the real 19–20 stage interval, the
earlier tail proof under its stated rank hypotheses, the rank recovery
away from the four bad old sites, or the separate freely moving ninth
clock construction.

## The missing term

Use the notation of the [original alignment calculation](../erk12-f11-four-bad-old-root-alignment/README.md).
Here \(K_5=XL\), \(L=(X-z)L_3\), and \(N\) is the raw nodal
polynomial. The scalar rule on all thirteen distinct sites is exact
through degree eleven. Its weight numerator at any site is the
integral of the nodal polynomial divided by the corresponding
linear factor, plus the common scalar parameter \(\xi\).
Thus at the **old** site \(z\) the exact numerator is
\[
 b_zK_5'(z)N(z)
 =\int_0^1\frac{K_5(X)N(X)}{X-z}\,dX+\xi
 = A_N(z)+N(z)\int_0^1 X L_3(X)\,dX .
\]
Dropping the last term is valid at a raw root of \(N\), not at
this old site. Dividing the resulting mistaken equation led to
the unsupported Radau-weight condition.

For orientation, if the two literal mode responses were aligned at
the old site, writing \(Q=(X-1)(X-z)S\) and differentiating the
undivided Bézout identity instead gives
\[
 A_Q'(z)=-(z-1)S(z)\int_0^1 X L_3(X)\,dX .
\]
The direct derivative of the same divided integral has that term
and an additional \(-\int_0^1 X(1-X)L_3(X)S(X)\,dX\).
The corrected restriction is therefore the vanishing of this latter
integral; it is not the earlier Radau condition. The [corrected two-mode argument](../erk12-f11-four-bad-old-cardinal-correction/README.md) now proves the guarded attachment impossible, without the Radau condition.

## Affected material

- The [old-root alignment note](../erk12-f11-four-bad-old-root-alignment/README.md)
  used the incorrect equality in its Radau derivation.
- The [old-horizon center calculation](../erk12-f11-four-bad-center-horizon-veto/README.md)
  and [old-sigma center calculation](../erk12-f11-four-bad-center-sigma-veto/README.md)
  test the earlier projected equations only. They cannot be cited as
  exclusions for the actual RK problem.

The original versions are preserved in the public Git history.
