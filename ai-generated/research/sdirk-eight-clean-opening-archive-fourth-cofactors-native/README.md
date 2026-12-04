# Literal signed fourth-clock cofactor fitting

The four alternating deleted columns of the archived 3-by-4
matrix are in (1,a,d,a*d) order. Their signs are minus the
Segre minors ordered (3,1,2,0). The common factor 4 in each
checked table makes 4^2 in every bilinear row and 4^6 in
each three-row signed cofactor. The signed order and determinant
homogeneity are checked over commutative rings.

From original HasOrder 8, a nine-edge Frame, lower triangularity,
and the common nonzero diagonal g, any common scalar multiple q
of the archived cofactors satisfies q1=c3*q0, q2=(1-c6)*q0, and
q3=c3*(1-c6)*q0. Hence (q1,q0) and (q0-q2,q0) fit the two
literal fourth clocks. In the primitive convention only the
shared ratioGuard is inverted, not a cofactor. No calibration
rank or defect hypothesis is assumed. The explicit q0=0 case
gives q1=q2=q3=0 and does not invalidate the two equalities.
Middle-clock fitting, fifth scaled read and valuation are separate.

## Replay

Lean 4.36.0. Reuse P31 and the independently verified balanced
archive-cells overlay including its transitives. Replay the two new
sources and match the six-declaration standard-only axiom audit.

    sha256sum -c SHA256SUMS
    python3 -B replay.py --ancestor "$P31_COLD" --ancestor "$CLEAN_ARCHIVE_CELLS"         --source-checkout "$MAIN/ai-generated/lean" --library-root "$MAIN/.lake/packages"         --lean "$LEAN" --output /tmp/fresh-clean-archive-fourth-cofactors
