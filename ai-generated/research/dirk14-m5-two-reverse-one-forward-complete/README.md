# Real DIRK14 width nineteen: the conditional \(M_5\) two-reverse, one-forward cell is closed

**Scope and result.** No real ordinary width-19 order-14,
\(C(2)\), literal-terminal-one tableau in the full-\(E_{11}\)
\(M_5\) chart with true ranks
\[
 (\dim E_7,\ldots,\dim E_{11})=(14,15,17,18,19)
\]
and actual endpoint and low pure/reflected bands of the
[common reduction](../dirk14-m5-reverse-core-zero-pools/README.md)
can have \((k,z_{\rm core})=(2,1)\). These bands, rank step and
endpoint assumptions are not being derived here from width alone.
The principal new local result closes **physical overlap**.
The disjoint proof is a separate, untouched dependency.

## 1. The actual overlapping local cubic

After the proved overlap reduction \(H w\ne0\), the only
potential regime is \(f_4=2,\ f_5=3,\ M_4\ne U_r\) and the
same proper fixed pole on both mask and nonmask populations.
The [physical trace proof](../dirk14-m5-overlap-eight-head-causal-trace/README.md)
first forces exactly eight head clocks at **either** remainder,
by actual ordinary pool positivity and the seventeen-dimensional
clock-invariant trace. It selects three original rows:
first masked, first outside, first new amplitude on either
side (the third pivot in rank, not necessarily third in time).
The true triangular reverse normalization retains exactly one
ordinary pole coordinate, one nonzero signed head coordinate,
and one silent mask, preserving the actual discarded operator.

* **Identity \(G+S_0Q=0\).** The
  [identity exclusion](../dirk14-m5-overlap-terminal-identity/README.md)
  proves that the first mask and outside pivots occur before
  the first literal ordinary proper clean, and the first
  variation is after it. The actual early outside forward read
  and actual late ordinary reverse read give the same compensated
  fixed quartic, even when that late physical row is masked.
  Exact rank, real Gram, quadratic factor and five-head norm
  checks exclude all four possible earlier-head counts.
* **Nonidentity \(G+S_0Q=\omega K_0,\ \omega\ne0\).** The
  [nonidentity exclusion](../dirk14-m5-overlap-nonidentity-physical-split/README.md)
  splits first outside amplitude zero, early variation on the
  mask, and an outside base before first variation. The last
  case uses the masked/unmasked true calibrated shadow and
  distinguishes whether the third trace pivot follows the
  first nonpole literal proper clean. All necessary contacts
  occur at actual raw forward rows. Two masked zeros can
  force a *pure* pole coefficient to vanish, but a scalar
  pole read is recovered only from all three actual pivots.
  The true degree-four/five reverse quadratics or the
  single missing signed ratio check exclude the resulting
  fixed/binary grammars. No third forward refund or
  pointwise sign of \(b\) was used.

These are literal chronology checks on the unreordered
tableau, not a claim that a fused smaller tableau has
the original order.

## 2. Exact whole-cell dispatch under the stated chart

| Physical/flag entrance | Source |
|---|---|
| All numerical \(q\)-pools zero | [Both zero-pool cubic entrances](../dirk14-m5-two-reverse-one-forward-zero-pool-exclusion/README.md). The actual signed \(q\) need not be zero. |
| Nonzero numerical \(q\)-pool, nonlocal cubic \(h\notin U_f\) | [Nonlocal exclusion at both \(f_5\) ranks](../dirk14-m5-two-reverse-one-forward-nonlocal-cubic/README.md). |
| Nonzero pool, local cubic, \(f_4=3\) | [Local fourth exclusion](../dirk14-m5-one-forward-local-fourth-reduction/README.md); hence \(f_4=2\) in the remaining local branches. |
| Nonzero pool, local cubic, \(f_5=4\) | [True saturated transfer](../dirk14-m5-disjoint-local-saturated-transfer/README.md); the actual local grade-eight product already forces physical disjointness. |
| Nonzero pool, local cubic, \(f_5=3,\ Hw=0\) | [Separate exhaustive disjoint factor/pole dispatch](../dirk14-m5-disjoint-local-short-complete/README.md). |
| Nonzero pool, local cubic, \(f_5=3,\ Hw\ne0\) | [Actual overlap geometry and mismatch](../dirk14-m5-two-reverse-one-forward-overlap-mismatch/README.md), [genuine grade-nine escape](../dirk14-m5-local-overlap-grade-nine-escape/README.md), then the independent identity/nonidentity exclusions in §1. |

This closes the nonzero-pool local cubic at this
\((k,z_{\rm core})\), and hence the other listed
entrances by their explicit independent dependencies.
It does not exclude \((k,z_{\rm core})=(1,1)\) or
\((2,2)\), establish the \(M_5\) opening for every physical
19-stage method, or change the documented real
DIRK14 **19–21** interval.

## Replay

~~~sh
python3 -B verify_inputs.py
sha256sum -c SHA256SUMS
bash ../dirk14-m5-overlap-terminal-identity/replay.sh
bash ../dirk14-m5-overlap-nonidentity-physical-split/replay.sh
~~~

PINNED.tsv contains each direct immutable proof manifest.
The direct verifier checks every listed file entry.
The two overlap replays verify their own imported exact
arithmetic and run independent field and integer Bareiss
(or Horner), Euclidean and optional FLINT checks. Their
new module-style scalar lemmas pass stock Lean 4.34.1,
4.35.0, 4.36.0 and 4.37.0-rc1. The proofs of physical
causality and true flag binding are mathematical,
not a native whole-width kernel theorem.



## Cold-public restoration

`bash cold-replay.sh` validates the current public dependency layout
and reproduces the hash trees, both join input receipts, the signed
zero-pool/nonlocal/mismatch replays, and both overlap arithmetic
transcripts. This default mode normalizes exactly three whole-line
pairs announcing the optional FLINT backend. The numeric outputs,
case counts, products, dependency status lines and all historical
receipt bytes are unchanged and compared literally. With python-flint
installed, use `bash cold-replay.sh exact` to reproduce both
original FLINT transcripts byte-for-byte. Neither mode runs Lean.
The retested or historical stock scalar receipts do not prove the
full physical grade transfer natively.

The supporting files come from the existing proof route, not from a
new treatment of the neighboring rank dimensions. In particular
the chronologically signed rank-two reverse lemma and the two-cut
calibration are used only where their premises are paid. Three
contextual links to unrelated private branches were removed; the
standalone exact and scalar checks remain. In the full original
rank dispatcher this chart's low hypotheses are paid at the
actual \(E_8\to E_9\) gain, not by an assumed \(M_4\) alternative.
