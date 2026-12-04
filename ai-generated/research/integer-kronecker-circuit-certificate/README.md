# One integer comparison certifies a bivariate polynomial identity

Let `p,q` be circuits in two variables with integer coefficients. A leaf is an explicitly listed polynomial in the first variable or the second variable itself; addition, subtraction and multiplication form the other operations. The [two-variable certificate](../../lean/RKCert/ReviewedNative/IntegerKroneckerTransfer.lean) states:

* Let the positive stride `m` exceed the computed upper bound for the degree in the first variable of both circuits. There is no condition on their degree in the second variable.
* Let the positive integer `B` exceed the sum of their computed coefficient-norm bounds. At a polynomial leaf the bound is the sum of the absolute coefficients; through addition or subtraction it adds, and through multiplication it multiplies.
* If the single ordinary integer equality `p(B,B^m)=q(B,B^m)` holds, then `p(x,y)=q(x,y)` for **every** pair of elements in any nontrivial commutative ring. In particular no integral-domain, field, order, or characteristic hypothesis is required.

First substitute `Y=X^m` into both circuits. Substitution is norm-safe because the monomial has coefficient norm one. The existing signed univariate packing theorem converts the integer equality into equality of polynomials along this curve. Now fix any ring element `v` and subtract the two circuits. The monic polynomial `X^m−v` divides the difference between evaluation at `Y=X^m` and at `Y=v`. Consequently it divides the specialization at `v`, whose degree is strictly less than `m`. A nonzero multiple of a monic polynomial cannot have smaller degree, even over a ring with zero divisors. This proves the specialization vanishes, and hence the desired identity.

The kernel checks all three conditions in the single Boolean `Kronecker.check m B p q`. A mere numerical agreement without the two bounds is not a certificate. No Runge–Kutta definitions or application-specific calculations are imported.

The `closure.txt` and hashes pin the source of every local dependency; the seven declarations in `Consumer.lean` record their Lean axiom dependencies. In the canonical checkout, with an empty build directory and `MATHLIB_ONLY_LEAN_PATH` containing only matching mathlib and its dependencies:

    sha256sum -c SHA256SUMS
    sha256sum -c SOURCE-SHA256SUMS
    python3 -B replay.py plan --repo ../../../ | cmp - closure.txt
    python3 -B replay.py run --repo ../../../ --lean "$LEAN_BIN" --mathlib-path "$MATHLIB_ONLY_LEAN_PATH" --build "$EMPTY_BUILD" | cmp - native-exact.txt

The recorded native transcript is for Lean 4.36.0; other toolchain versions are not claimed by this replay.
