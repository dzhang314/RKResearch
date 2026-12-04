# Original archived incidence endpoint

Every one of the six archived homogeneous clock pairs fits
its actual clock, and rho uses the same original factor
(161280/g^6) times q0 on both paid fifth traces. No q0, clock
difference, midclock denominator, or fifth-pair coordinate is
inverted.

The final endpoint earns nonzero ratioGuard from the original
nine-edge frame and proves all four archived incidence
minors vanish, using original HasOrder 8, lower triangularity,
strict common diagonal g nonzero, ordinary beta(u)=0,
source-only ordinary D2, and opposite beta(v) nonzero.
The latter three are explicit hypotheses. No valuation
argument, scalar S normalization, or end-to-end exclusion
of the clean chart is asserted by this packet.

## Replay

Lean 4.36.0. Reuse P31 and the independently rebuilt
incidence and middle archive overlays, including their verified
linked dependencies. Compile the two new modules from their
source pins and match the three-declaration axiom audit.

    sha256sum -c SHA256SUMS
    python3 -B replay.py --ancestor "$P31_COLD"         --ancestor "$CLEAN_ARCHIVE_INCIDENCE" --ancestor "$CLEAN_ARCHIVE_MIDDLE"         --source-checkout "$MAIN/ai-generated/lean" --library-root "$MAIN/.lake/packages"         --lean "$LEAN" --output /tmp/fresh-clean-archive-original
