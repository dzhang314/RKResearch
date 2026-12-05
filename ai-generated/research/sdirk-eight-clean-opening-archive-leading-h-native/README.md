# Actual opposite-leading H polynomial at the chosen finite section

Over F1031, fix the ordinary opening to 559. This packet proves that the actual raw omitted-row incidence coefficient of opposite degree 348, viewed as a polynomial in the strict diagonal, equals the previously recorded H receipt. The proof does not merely check the coprimality of independently computed lists.

The previously audited Q packet identifies the four actual top cofactor polynomials. The HGrid leaf supplies the exact degree bound 577 for the actual coefficient polynomial and 522 for the receipt, with 578 pairwise distinct diagonal residues. The 145 small exact kernel capsules cover each integer residue 0 through 577 exactly once. The HMatch leaf joins these already checked blocks without recomputing them, uses the proved interpolation theorem, and exposes the unconditional fixed-section equality. Its focused five-name axiom audit is byte-pinned. The only locally increased recursion depth (2048) is in the individual numeric checks; heartbeat stays default.

No cross-ring leading-pair theorem, diagonal or opposite-opening integrality, or unrestricted stage exclusion is asserted here.

## Replay

First independently replay the exact Q and LH-Bézout packets pinned by ANCESTOR-LOCK.json, using their own historical source locks and stock Lean 4.36.0. Supply those fresh output overlays to:

    python3 -B replay.py --repo REPO --q-packet Q_PACKET \
      --lh-packet LH_PACKET --q-ancestor Q_BUILD --lh-ancestor LH_BUILD \
      --lean LEAN4_36 --library-root REPO/.lake/packages --output EMPTY_OUT

The verify-only flag in place of output checks source regeneration (including the collector), coverage, prior packet digests, and exact 10490-object ingress. Cold replay reuses the pinned public serial builder and checks all five artifacts of each of the 22 new source modules and exact audit; 30 seconds/3 GiB per source, first diagnostic stop. No ancestor receipts or input coefficient tables are copied. All source and output bytes are pinned under SHA256SUMS.
