# The actual marked cut-11 chart and its single early compensator

In the original strict characteristic-zero Fin18 exact-eight
literal entirely-raw minimum rank-six chart with third measured
nonzero living clock at physical index 11, suppose primitive step
two has some row outside the original allowed dual. There are two
entire original fresh nonunit allowed blocks. One is quiet **for
every** primitive-step-three row. The other earns an actual block
mass mark by a primitive-step-two row. Separately, the third
measured clock has nonzero signed weight, differs from both fresh
labels, and its whole original allowed block is also quiet.
Neither fresh block is assumed to omit actual physical row 12.

The third measured block has no allowed member before 11. Its
original A-indicator tap vanishes through 11, and at physical 12
its only contributing coefficient is exactly A[12,11], regardless
of where or whether that clock occurs again later. Further, if the
quiet fresh block omits physical 12, the certified quiet form is
the repeat {13,14}, and the exact earlier compensation identity
has just one contributing term. In notation a=1-c_11, z=1-x,
v=1-c_16, k=1-c_12 and B the original signed third pool mass:

    B*v*a^2*(a-z)^2 =
      2*A[12,11]*(k-z)*
        (v*b_12*k*(2*k-z) + (2*v-z)*h_12).

In particular A[12,11] is nonzero in this chart. This is not
an exclusion of the marked chart, nor a statement about the
other chart where the quiet new label uses row 12. No primitive
rank-two/affine profile inference or completed cut-11 result is
asserted.

## Replay

Lean 4.36.0; Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
With the exact public boundary objects from PUBLIC_DEPS.tsv and
pinned Mathlib on LEAN_PATH:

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

With the exact Census/FreshGeometry checked objects already present,
compile only the new source. Its printed endpoints have only
[propext, Classical.choice, Quot.sound]. Worker time 3.064s.
