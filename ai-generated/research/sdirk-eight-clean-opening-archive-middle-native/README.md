# Ordered homogeneous archive middle-clock fits

For a fitted input and output clock pair, each homogeneous
shifted cell carries the product of a row and a column scale.
This statement is over commutative rings and does not exclude
the zero pair. On the original width-ten frame the archived
two-site table is the original supported table multiplied
entrywise by mu=161280/g^6, by 1 or -q0 on the output, and
by 1 or q0 on the input. The minus sign is the reflected mark.

The paid two-site identities make both ordered archive pairs
fit original c4 and c5 when written as numerator = clock times
denominator. The hypotheses are original HasOrder 8, a physical
nine-edge Frame, lower triangularity and common diagonal g
nonzero over a characteristic-zero field. The proof never
divides by q0, a clock difference, or a middle denominator.
No defect profile, rank assumption, fifth-pair identification
or valuation result is included.

## Replay

Lean 4.36.0. Reuse P31 and the independently verified
fourth-cofactor overlay, with linked dependencies.
Replay both new modules and the six-declaration audit.

    sha256sum -c SHA256SUMS
    python3 -B replay.py --ancestor "$P31_COLD" --ancestor "$CLEAN_ARCHIVE_FOURTH"         --source-checkout "$MAIN/ai-generated/lean" --library-root "$MAIN/.lake/packages"         --lean "$LEAN" --output /tmp/fresh-clean-archive-middle
