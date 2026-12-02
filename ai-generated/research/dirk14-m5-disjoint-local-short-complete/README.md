# Real DIRK14 width 19: complete disjoint local short-fourth split at \(f_5=3\)

**Result and exact hypotheses.** No real ordinary width-19,
order-14, \(C(2)\), literal-terminal-one tableau lies in the
full-\(E_{11}\) \(M_5\) conditional chart with
\((k,z_{\rm core})=(2,1)\), nonzero numerical \(q\)-pools,
local nonzero cubic \(h=\mu H\), physical disjointness \(Hw=0\),
and \(f_5=3\). This is the precise short disjoint cell isolated
by the stated hypotheses, not a statement that every width-19 DIRK must have this shape.
Here \(H\) is a literal mask, not a numerical class indicator
in general. A head may use its clock on a different physical row.

This split keeps both matched \(M_4=U_r\) and unmatched \(M_4\)
through all branches. In particular no audited amplitude condition
is upgraded to a sign condition on raw ordinary output weights.

## 1. Common real geometry

The [local fourth reduction](../dirk14-m5-one-forward-local-fourth-reduction/README.md)
gives \(F_4=\mathbb RH+\mathbb Rv\) with actual \(v=wL(c)\),
\(0\ne L\in\mathcal P_1\). The
[short-fourth bands and true square](../dirk14-m5-disjoint-local-short-fourth/README.md)
give \(v^2=wP(c)\), \(\deg P\le5\), and the terminal expression
\(e_s=G(c)+u_s+wS(c)\), \(G=xD,\ \deg S\le4\). For affine \(L\),
\(bw\in U_r\) is genuinely paid; for constant \(L\) its genuine
mismatch is eliminated [separately](../dirk14-m5-disjoint-ordinary-head-exclusion/README.md)
by the actual grade \(6+7\) product. Thus there are exactly eight
head clocks of monic hull \(K\) and
\(\Delta=L^2G+SP=TK,\ \deg T\le1\). The ordinary pooled mass,
not the individual row signs, is the fixed positive Lobatto rule.

## 2. Exhaustive dispatch

| Factor and physical branch | Exact exit |
|---|---|
| Constant \(L\), width of scalar multiplier \(\deg P\le4\) | True short-fourth diagonal and [reverse-fourth exclusion](../dirk14-m5-disjoint-quartic-reverse-fourth/README.md). Degree \(\le3\) and the small terminal identity also have the direct forward exits. |
| Constant \(L\), \(\deg P=5,\ T=0\) | [Fixed-divisor identity](../dirk14-m5-disjoint-invariant-quintic-identity/README.md). The [identity reduction](../dirk14-m5-disjoint-identity-quintic/README.md) supplies the exact grade-five clean support and early diagonal. |
| Constant \(L\), \(\deg P=5,\ T\ne0,\ P(0)=0\) | [True anchored shifted grammar](../dirk14-m5-disjoint-invariant-quintic-anchored/README.md). |
| Constant \(L\), \(\deg P=5,\ T\ne0,\ P(0)\ne0\) | [True grade-six clean shadow](../dirk14-m5-disjoint-invariant-quintic-clean-reduction/README.md) for every affine or constant remainder \(T\), using the independent [fixed/binary certificate](../dirk14-m5-disjoint-invariant-quintic-constant-remainder/README.md). |
| \(L=x-\theta,\ P(\theta)\ne0\) | Inactive by the exact square. Both remainders and flags excluded by the [nondivisible inactive proof](../dirk14-m5-disjoint-affine-inactive-nondivisible/README.md). |
| \(L=x-\theta,\ P(\theta)=0\), and the pole is inactive or \(Q(\theta)=0\), where \(Q=P/L\) | [Affine divisibility corollary](../dirk14-m5-disjoint-quartic-reverse-fourth/README.md), §5, including moving off-grid correction for the active higher multiplicity. The \(T=0\) case is in the [identity reduction](../dirk14-m5-disjoint-identity-quintic/README.md). |
| Simple active affine pole \(P=LQ,\ Q(\theta)\ne0,\ T=0\) | [Physical active identity proof](../dirk14-m5-disjoint-simple-active-identity/README.md); its admissible proper pole split is evaluated on actual two-pivot moments. |
| Simple active nonidentity affine pole \(\theta=0\) | [Actual origin pole proof](../dirk14-m5-disjoint-simple-origin-pole/README.md). |
| Simple active nonidentity affine pole \(\theta=1\) | \(G(1)\ne0\) and the literal terminal force a single nonzero head amplitude on nonterminal pole rows. Use the [single-amplitude proof](../dirk14-m5-disjoint-simple-active-nonidentity-paid-splits/README.md), which handles the true \(u=0\) extra refunded placement. |
| Simple active nonidentity affine pole at a proper fixed \(D\)-root | First unmasked amplitude zero gives the [literal two-cut missing-ratio exclusion](../dirk14-m5-disjoint-simple-active-one-missing-ratio/README.md). Two distinct amplitudes before the first nonpole proper clean give the [actual early two-pivot exclusion](../dirk14-m5-disjoint-simple-active-virtual-first/README.md). In every other case use the [calibrated causal shadow](../dirk14-m5-disjoint-simple-active-causal-shadow/README.md) and [same-clock change](../dirk14-m5-disjoint-simple-active-causal-conjugation/README.md). The ordinary pole coordinate and signed head coordinate are retained independently, even without a physical clean row or with later varying amplitudes. |
| Simple active nonidentity affine pole off the whole fixed grid | [Un-erased low reverse quadratics](../dirk14-m5-disjoint-unerased-two-quadratics/README.md), including an independent raw off-grid ordinary copy correction. No root of a moving clock, third refund, or \(M_4\) match is assumed. |

These cases exhaust a nonzero degree-at-most-one \(L\): after
constant or affine normalization the pole is inactive or active;
the latter requires \(P(\theta)=0\) by the actual square, then
has simple or higher multiplicity; nonzero remainder uses exactly
one of origin, terminal, proper fixed, and off-grid locations.
The proof never identifies an active physical pole with an
algebraic zero skipped by a division.

## 3. Audit and limits

PINNED.tsv lists the frozen direct proof-chain packets and
their manifests. verify_inputs.py checks those manifests and all
their file entries; their own shell scripts verify any further
pinned imports. Exact scalar receipts use independent split-place
and integer Bareiss checks (with FLINT where recorded), and the
new scalar modules pass stock Lean 4.34.1, 4.35.0, 4.36.0, and
4.37.0-rc1. The whole stage reduction and finite-order proof are
mathematical, not a native kernel theorem.

~~~sh
python3 -B verify_inputs.py
sha256sum -c SHA256SUMS
~~~

The branch remains conditional on the full stated flag shape.
The disjoint saturated \(f_5=4\) transfer and the actual overlap
\(Hw\ne0\) are not decided by this dispatch. Other \(M\)-shapes
and the unrestricted real width remain separate.

