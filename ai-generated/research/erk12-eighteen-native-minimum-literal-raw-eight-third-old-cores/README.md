# Whole quiet fresh pair and separate third-old fourth-donor preparation

QuietFreshShape works on the original characteristic-zero Fin18
has-order tableau under the entirely raw literal exact-eight
assumptions, with a quiet whole off-unit pool in physical 13–16.
It pays exactly the pool {13,14}, distinct q,p clocks, and
nonzero h at physical 14. Its proof needs the actual scale-two
guard and original allowed support, including possible raw
origin, and does not assert a quiet older block.

ThirdOldMomentScalar is an independent field lemma. Given the
complete four normalized old donor coefficients, the later s/r
same-clock h contrast, and their exact original moment/dual
inputs, the adjusted three-donor vector is proportional to
the quiet fresh one. The determinant uses h_r,h_p and their
distinct clocks. The confluent moment residual forces the
two block clocks equal. No step-four output is used.

ThirdOldTransport pays the entire original four-donor transpose
and reflected seed sums when EVERY allowed representative of
the complete older block is at or after index 12. Strictness
then removes earlier rows, and the terminal's stated row zero
independently removes physical 17. The s term is retained
explicitly with its own weight and clock denominator. This
cannot be used to crop an old class with any earlier peer.

These three verified modules do not include the actual
marked cut-12 third-old dispatcher. Earlier old labels and
cut 11 remain separate. DERIVATION.md describes the precise
forthcoming actual join and does not assert it is already checked.

Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
PUBLIC_DEPS.tsv records exact public project inputs. With
their checked objects and pinned Mathlib on LEAN_PATH:

    sha256sum -c SHA256SUMS
    python3 check-third-old.py
    out=$(mktemp -d)
    export LEAN_PATH="$out:$LEAN_PATH"
    while IFS= read -r m; do
      timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 -o "$out/$m.olean" "$m.lean" || exit
    done < ORDER.txt

All five printed endpoints use [propext, Classical.choice, Quot.sound].
Worker elapsed 3.471, 1.506, and 1.881 seconds.
