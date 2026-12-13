# Held exact check of the moving all-proper exceptional leader

**Unrun and scoped.** This checker is only for the \(L=0\) branch of
the [guarded rational hull](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-moving-all-proper-guarded-rational-hull/README.md).
It does not construct the ordinary-branch projection, test any
moving weighted-origin allocation, or give a stage bound. No
arithmetic has been run in preparing this packet.

The verified hull pays \(aH(a)L_7(a)\ne0,\ k_6\ne0\);
the exceptional leader gives \(S=(\alpha k_6-k_5)/(2k_6)\)
and the explicit nonzero \(E(a)=0\) of degree at most 21.
After imposing the two mask moments in the padded quartic,
the remaining \(X^2,X^1,X^0\) coefficients are three
polynomials in \(B\), each of degree two under those guards.
The checker tests them in **one** exact factor field at
a time.

## Fixed execution contract

Verify the source and the pinned hull manifest and payloads.
If approved, invoke \(\mathtt{check_exceptional.py}\) once
in one process, with an external 45-second wall cap and
no fallback prime, ordinary solver, or numerical retry.
It uses Python rational arithmetic with SymPy over
\(\mathbb Q\) only for factorization and the exact
irreducibility checks. No files are written by the checker.

* Construct \(H,L_7,K_a\) from the literal shifted-Legendre
  coefficients; multiply the \(K_a\) quotient back in all
  eight coefficients and verify its degree and leader.
* Construct \(E\), require the degree-21 cap and the
  source's nonzero test at \(a=0\), factor over \(\mathbb Q\),
  and multiply the content and all irreducible powers
  back to the **full** \(E\). Every factor is retained
  until its actual branch is checked.
* A whole irreducible \(a\)-factor can be rejected only
  by exact divisibility into \(a,H,L_7\), with quotient
  multiply-back. Otherwise work in \(\mathbb Q[a]/(f)\),
  verifying field inverses by Bézout and multiplication.
  Compute the specified \(S\), check \(L=N=0\), and
  recover the padded quartic. Evaluate both normalized
  moments independently. Then multiply the quartic by
  \(X^2-SX+B\) and compare **all nine padded coefficients**
  of the three lower residuals \(k_2,k_1,k_0\) against
  the separate formula table in the hull. Check
  the other four factor coefficients and all three
  quadratic leaders as well.
* Compute the joint gcd by two exact Euclidean gcds;
  check the division identities, quotient multiply-backs
  and the two Bézout identities. A unit joint gcd excludes
  just that \(a\)-factor. A nonconstant joint gcd is
  **OPEN** unless exact nonvanishing guards suffice:
  take its gcd with the power of
  \(B(S^2-4B)(a^2-aS+B)\) with exponent equal to the
  joint gcd degree (at most two). This power covers
  every multiplicity in the joint gcd supported on
  forbidden zeros. A quotient of degree zero excludes
  only through those exact guards; otherwise retain
  the raw joint gcd and its unguarded factor.
  No real-root approximation, discriminant sign test
  or inference from a residue guard is used.

The output is one JSON record with the complete factor list
and multiplicities, the exact \(E\), and each factor's status.
For field rows it includes the nine padded coefficients, both
gcd and Bézout records, and any exact guard split, with field
elements recorded as ascending rational coefficients in \(a\)
modulo the corresponding monic factor. The bounds are a single
degree-at-most-21 \(E\), three degree-two \(B\) equations per
surviving factor, and guard powers of degree at most six.
A check failure aborts without a mathematical outcome.
