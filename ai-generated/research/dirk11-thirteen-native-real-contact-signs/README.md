# Kernel-checked signs at the two guarded real DIRK11 contact endpoints

The [real triangular route](../dirk11-thirteen-real-triangular-ingress/)
uses two refined exact rational boxes to give opposite signs for its
last contact $\Gamma(s)$. This packet certifies the endpoint arithmetic
inside the Lean kernel, with no `native_decide` or outside arithmetic
axiom. The previously checked real interval soundness lemma and the
symbolic/archival proofs are independent.

* [DIRK11IntegerTrace.lean](../../lean/RKCert/ReviewedNative/DIRK11IntegerTrace.lean):
  fixed-point enclosures use integer numerators over $10^{86}$.
  Each gate supplies its own enclosure, and Lean checks integer
  inequalities for addition, negation, the four product corners, or
  the two guarded inverse endpoints. An inverse gate must exclude
  zero with a strict sign. There is no rational-gcd normalization in
  the proof. The array theorem and small single-step theorems prove
  soundness directly over real values.
* [DIRK11RealContactSigns.lean](../../lean/RKCert/ReviewedNative/DIRK11RealContactSigns.lean):
  one shared 495-gate real arithmetic DAG and 990 individual
  endpoint enclosures. `Contact.left` proves a strict negative sign
  uniformly on the exact left refined $(z,a,p,r)$ rectangle;
  `Contact.right` proves a strict positive sign uniformly on the
  right refined rectangle. The exact final enclosure numerators
  are those in the earlier [guard receipt](../dirk11-thirteen-real-triangular-ingress/bounds.txt).
  The proof of every integer inequality is checked using
  `decide +kernel`. The two theorems have standard axioms only.
  [generate.py](generate.py) reproduces the generated Lean source.
* [DIRK11OldGhostSurplus.lean](../../lean/RKCert/ReviewedNative/DIRK11OldGhostSurplus.lean)
  is an independent connection to the exact reverse rows. The first
  old one-coordinate solve then satisfies both missing moments, using
  the first cubic and the explicit $K_0$ identity. The next two-coordinate
  solve satisfies its missing second moment by evaluating $(X-r)(X-s)$.
  The short second-marker transfer cancels the $A_3$ coefficient at
  $r$, then uses the other exact zero at $s$. These lemmas state the
  needed polynomial identity evaluations and live factors, rather
  than presuming a fitted tableau.

The certified contact is the real evaluation of the finite emitted
DAG. The generator uses the actual clock, synthetic division,
fixed-pivot four-sample solve, and contact formulas of the earlier
exact replay. Still needed for a native simultaneous scalar branch
is a Lean equality identifying those DAG registers with the abstract
polynomial remainder and the formal Real IVT attachment. The root
boxes' membership proofs for the chosen tuples still need to be
connected, as do the literal reverse matrix solves. Nothing in this
packet alone asserts an actual Lean width-13 method.

## Replay

    python3 -B ai-generated/research/dirk11-thirteen-native-real-contact-signs/generate.py
    cd ai-generated/lean
    lake build RKCert.ReviewedNative.DIRK11RealContactSigns
    lake build RKCert.ReviewedNative.DIRK11OldGhostSurplus

The generated file checked in 17.3 seconds of wall time on the
pinned 4.36.0 kernel using at most its selected 5500 MB cap. See
[verified.txt](verified.txt) for exact receipts.
