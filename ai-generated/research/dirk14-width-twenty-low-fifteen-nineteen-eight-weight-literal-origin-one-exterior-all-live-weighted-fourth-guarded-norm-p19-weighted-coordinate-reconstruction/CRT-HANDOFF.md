# Separate source-only CRT/K stage contract

Do not run this stage from any value or reconstruction entry
point. It is an independently reviewable follow-up, not an
implicit approval or an executable in this draft. Its
input must pin the sealed reconstruction receipt including
the exact five-bank rows, their names, coefficient hashes,
ordered whole-slice ledger digest, and the immutable
interpolation source manifest. Pin the original structural
norm and exact fifth-companion coefficient source as well.
Check the structural norm, recovered bank hashes, field and
weight labels literally. Retrieving a receipt alone does not
suffice for a valid run.

1. Select only the simple **and** clock-good part \(G\)
   of the structural norm, by square-free multiplicity
   and the monic hull's \(C_0\mathcal D\) test. Verify
   degree 4788, squarefreeness and exact complement,
   retaining all repeated-good (weighted degree 720)
   and clock-bad (852) factors outside \(G\). Neither
   their multiplicities nor their present status can be
   inferred from a good simple screen.
2. In \(A=\mathbb F_{19}[T]/G\), test the single recovered
   denominator \(\gcd(S_1,G)=1\) explicitly. If it fails,
   report the exact factor and **stop the entire screen**.
   Do not discard it. Recover \(r,u,\sigma=a+b,\pi=ab\)
   as the ratios to \(S_1\). The simple-good formal lifting
   proof gives these pointwise; no guessed inverse is valid.
   Check the monic quartic divides the true \(W\) with an
   exact monic complement of degree 3, and validate
   \(r,u,r-u,\pi,\sigma^2-4\pi,r^2-\sigma r+\pi,
   u^2-\sigma u+\pi\) for units via gcds. If this fails,
   stop with component information. The existing
   independent quintic receipt provides a useful smoke
   check for the CRT construction but does not replace
   global diagnostics.
3. Over the free separable quadratic role algebra
   \(B=A[Y]/(Y^2-\sigma Y+\pi)\), use the exact necessary
   \(M,F\) and fifth multiplication determinant. The
   first two forms are symmetric. For the third remove
   precisely the cubic power of the old Hermite clearing
   scalar, checked a unit by quadratic norm and gcd, or
   build ordinary Hermite weights with their paid
   unit dependencies. Check all monic divisions,
   reduction at the complementary algebra, and descent
   under the swap to \(A\). A failure of a unit, a
   remainder, the known finite projective gauge, or
   a nonzero \(Y\)-coefficient is a diagnostic; there
   is **no** elimination on a nonunit diagonal-dependent
   guard or by silent truncation. Homogenize all three
   forms to degree 3.
4. Form the pair Sylvester matrix \(L\) with six
   columns of cubic times quadratic in the fixed
   homogeneous degree-five basis, as in the
   four-value proof. Check \(\det L=0\) in \(A\).
   Check the gcd of \(G\) with **all** rank-five
   minors is 1. The sole surviving pair projective
   point at each component guarantees rank five
   pointwise, not one global unit minor. An exact
   failure stops the screen without discarding a
   component. Use division-free determinant/adjugate
   arithmetic or a small trace recurrence whose only
   scalar inversions are the verified units 1–6.
   Do not attempt Gaussian elimination through
   an unearned pivot on this product-of-fields ring.
5. Check the 18 determinants obtained by replacing
   one pair column by each of the three \(K\)-times-
   quadratic columns. Equivalently pair those
   columns with the corresponding rows of the
   adjugate, after independently validating the
   adjugate identities. Gcd over the ground field
   with \(G\) gives the exact good-simple survivor
   support, because row rank five makes this a
   test for one homogeneous projective point.
   \(d_0=0\) and any degree loss are included;
   testing a finite affine slope or requiring a
   nonzero guard would be incorrect. A surviving
   factor is not a real tableau. Do not infer a
   result for repeated or bad clock factors. A
   separate characteristic-zero/lying-over argument
   is needed for any global algebraic-degree result.

This handoff requires no factorization of \(G\), no
explicit large residue fields and no high-degree root
scan. No bound on an actual parameter, diagnostic
of this CRT stage, or result from it has been obtained
in the interpolation packet.
