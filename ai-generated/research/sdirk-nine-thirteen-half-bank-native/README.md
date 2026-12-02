# Finite low/high rooted-tree banks imply ordinary RK order

To bound the size of a constructive order certificate, fix a cutoff such that the requested order is at most twice the cutoff plus one. No paid root attachment then has two high-order children. Keep actual low forward generators, and a set of high backward covectors. This avoids storing the full stage vector of every high-order tree.

The [general bank theorem](../../lean/RKCert/ReviewedNative/RootedTreeHalfBank.lean) requires only the following finite generator checks when the supplied sets are finite:

* The leaf lies in its low span. Two low generators combine into the proper low span, or, if their combined order is high, annihilate every corresponding high generator.
* A high output covector pulled through a low generator belongs to the relevant earlier high span. The left-varying and right-varying attachments are checked separately.
* Low output rows annihilate the original low generators; high output rows belong to the high spans.

Bilinearity extends these statements to the spans. Structural induction then covers every reviewed tree. No rank, independence, positive weights, or injectivity of the generator sets is assumed.

The [physical adapter](../../lean/RKCert/ReviewedNative/RootedTreeHalfBankActual.lean) verifies the normalization with the reviewed forest factorial: for an attachment with right child of order j, apply j times the actual stage matrix before the componentwise multiplication. The first linear readout is the normalized true stage vector; the affine readout remains one. At order n the final residual is n times the output of the former minus the latter. Its public theorem concludes exactly RKResearch.HasOrder over any commutative ring. Finite certificate coefficients and physical splitting for a particular method are separate premises, not established by this generic theorem.

To replay, use `bash native.sh FULL_LEAN_4_36 PRIOR_PATH EMPTY_DIR` with the pinned Mathlib dependencies and public RKResearch.OrderConditions on `PRIOR_PATH`. It builds both new source modules and a separate fresh consumer serially; [native-exact.txt](native-exact.txt) gives the standard axiom audit.
