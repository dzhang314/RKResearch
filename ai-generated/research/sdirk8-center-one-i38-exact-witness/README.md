# Exact center-one candidate for the omitted-three minor

The degree-eight diagonal candidate makes the literal raw gate vanish through degree eight. After stripping two powers from each of the four raw cofactors, the original omitted-three minor has zero coefficients in degrees zero through five. Its degree-six coefficient has a unit numerator in the oriented cubic residue algebra at 1031. These are exact arithmetic checks for the candidate, **not** native Lean proofs of those checks or of the original tableau exclusion.

The generator checks the earlier B2 receipt and all inherited and literal source pins. It independently checks the gate derived from the mixed coefficients against the literal exterior-column gate. For the minor it checks both the historical forward and backward word formulas and compares the signed wedge with the original determinant. Each of the three signed wedge terms starts in degree six before the common epsilon squared. The counted replay used 40,599 model multiplications.

Reproduce from the repository root in an absent directory outside the checkout:

~~~sh
p=ai-generated/research/sdirk8-center-one-i38-exact-witness
(cd "$p" && sha256sum -c SHA256SUMS)
tmp=$(mktemp -d)
(ulimit -v 262144; exec timeout --signal=TERM --kill-after=1s 29s \
  python3 -I -B "$p/exact-i38-witness.py" "$PWD" "$tmp/out")
(cd "$tmp/out" && sha256sum -c "$OLDPWD/$p/OUTPUT.sha256")
~~~

The generated receipt and candidate source are pinned rather than duplicated here.
