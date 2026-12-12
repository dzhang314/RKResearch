# Separate scope and resource plan for the ground-field census

The proposed check is one sequential invocation of census.sh, with an
arithmetic subprocess ceiling of **60 seconds**. It must not be
executed on the strength of this draft alone. It reads only the
fixed structural-division receipt and its exact direct input
manifest. All polynomial coefficients are in the prime field 19.
There are no extension fields, root searches, role evaluations,
factor-field preflights, fifth-condition arithmetic, or fresh
norms. Do not use a favorable guard residue to exclude a factor.

* Degree cap on polynomial operands is 6360. Manual square-free
  recursion descends degrees by at least factors of 19. The
  whole while-loop census has at most
  \(6360+\lfloor6360/19\rfloor+\lfloor6360/361\rfloor=6711\)
  iterations. Native square-free decomposition is only a separate
  multiplicity crosscheck, not full FLINT factorization.
* Distinct-degree discovery takes at most one modular
  \(19\)th power per degree index up to half the incoming piece
  degree, and the unweighted sum of piece degrees is at most
  6360. Hence at most **3180** discovery powers and at most
  that many product updates. One gcd per batch of up to 16
  tests is taken on the large remainder; additional gcds for
  refinement are on the pooled factor for that batch. At most
  16 fixed-modulus difference polynomials are cached at once.
* The degree proof for block \(H_j\) uses at most \(j\)
  modular \(19\)th powers and at most one gcd per distinct
  prime divisor of \(j\). Since \(j\le\deg H_j\) and these
  block degrees sum to at most 6360, the proof phase uses at
  most **6360** further Frobenius powers. Both phases avoid
  constructing any polynomial with exponent \(19^j\).
* The program checks its corresponding operation counters and
  prints no factor coefficients. On timeout, pin/coverage
  failure or failed check, preserve exact output and stop
  without automatic retries or extensions. An unexplained
  multiplicity or bad-clock factor is not a failure; it is
  retained in the reported partition.

A factor-free bounded-prefix fallback, if separately authorized
after an unsuccessful complete pass, is to run the same algorithm
through one fixed \(d\) cap per piece, then report those verified
degrees and the exact degree/multiplicity totals of the still
unsplit pieces (all remaining irreducible degrees greater than
the cap). That would be an **incomplete census**, not the
automatic workflow or a new exclusion. No fallback or full
irreducible factorization is implemented here.
