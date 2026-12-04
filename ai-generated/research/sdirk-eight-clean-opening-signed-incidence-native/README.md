# Signed accelerator and undivided physical incidence

On the original nine-edge SDIRK8 frame, put Y=(1-c)/g, v=the
normalized first opposite shift, and q=the original signed quadratic
defect divided by g^2. Let E=2 times the original dimensional signed
accelerator divided by g^5, and let O be its first normalized strict
signed step. With the displayed quadratic T in the Lean source, its
formal integral J, P=JT-T, and k=4v-beta(v)(2-v), the actual reads are

    E_i = T(Y_i)b_i-k q_i,
    O_i = P(Y_i)b_i-D(Y_i)q_i.

The second read divides only by the global opposite beta(v), while
the relation before that division holds even if beta(v)=0. The
general commutative-ring scalar identity eliminates the original
weight and original signed defect without dividing by either site
coordinate or by a determinant. Combining it with the actual
weighted source-column relation yields

    n_i0 (k O_i-D(Y_i) E_i) = (a+d Y_i)(T(Y_i) O_i-P(Y_i) E_i)

with the same a,d at every original stage. This last conclusion
requires both the separately stated source-only ordinary defect
and beta(v) nonzero. It does not pay those two premises, recover the
middle stages, clear clock products, or exclude the clean chart.

## Replay

Lean 4.36.0. The pinned public ancestors are the P31 cold tree plus
the independently rebuilt clean-opening original-support and
quadratic-hop packets. The two new sources and exact five-declaration
axiom audit are built fresh.

    sha256sum -c SHA256SUMS
    python3 -B replay.py --ancestor "$P31_COLD" --ancestor "$CLEAN_SUPPORT"         --ancestor "$CLEAN_QUADRATIC" --source-checkout "$MAIN/ai-generated/lean"         --library-root "$MAIN/.lake/packages" --lean "$LEAN" --output /tmp/fresh-clean-signed
