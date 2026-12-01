# Original earlier allowed-clock compensation at the four nonunit tail rows

The checked endpoint uses the original strict tableau, the actual
terminal reflected-clock and quadratic-row zeros, all four
nonzero late normalizers, the two nonzero whole allowed block
weights, a repeated fresh block exactly {s,r}, its nonzero r tap
and h_r, and quiet readings on primitive step three for both
fresh and old blocks. It computes the **complete** early
compensation, rather than deleting earlier rows:
```
B*v*a^2*(a-z)^2 =
  2 * SUM [i.val <= 12]
    eta_i * (y_i-z) *
    (v*b_i*y_i*(2*y_i-z) + (2*v-z)*h_i)
```
Here y_i=1-c_i, v=y_p, z=1-x for the quiet fresh block,
a=1-old, B is the original old allowed block's actual signed
weight, and eta = A applied to the indicator of that whole
allowed pool. The physical origin is included when allowed by
the old label, even if its weight is raw. No individual earlier
weight is divided by. All calculations use primitive step three
payments, with no assumption of step-four closure and no
conclusion excluding cut 12 or 11.

The exact earlier transport and scalar calculation are dependencies.
The separate marked-raw support and actual early census siblings
are included in the ordered chain for the later actual-chart binding;
the current identity does not use them or assume their hypotheses.
No actual earlier label dispatcher or witness adapter is part of this
packet.

## Replay

Lean 4.36.0; Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
PUBLIC_DEPS.tsv pins exact project boundary sources in the public
checkout. With those boundary objects and pinned Mathlib on LEAN_PATH,
from this packet alongside its two sibling packets:

    set -e
    CHAIN="$PWD/CHAIN.tsv"
    sha256sum -c SHA256SUMS
    while IFS="$(printf '\t')" read -r file digest; do
      printf '%s  %s\n' "$digest" "$file"
    done < "$CHAIN" | sha256sum -c -
    build=$(mktemp -d)
    mkdir "$build/src" "$build/out"
    while IFS="$(printf '\t')" read -r file digest; do
      cp "$file" "$build/src/"
    done < "$CHAIN"
    export LEAN_PATH="$build/out:$LEAN_PATH"
    (
      cd "$build/src"
      while IFS="$(printf '\t')" read -r file digest; do
        f=${file##*/}
        m=${f%.lean}
        timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 -o "$build/out/$m.olean" "$f"
      done < "$CHAIN"
    )

With the exact scalar and transport objects already present, build
the final source alone against a fresh output directory. Its elapsed
worker check was 5.330 s and printed only [propext, Classical.choice,
Quot.sound], with redundant sequencing lints. The other four chain
sources likewise printed standard axioms only.
