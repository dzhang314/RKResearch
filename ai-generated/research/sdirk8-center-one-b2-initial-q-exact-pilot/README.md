# Exact second weighted-gate coefficient and initial raw cofactors

This characteristic-zero replay computes the second coefficient of the normalized formal gate with raw derivative (D=C_{10}) and (η=D^2\tau). It also computes the first coefficient of each of the four literal reduced cofactors `qRaw` evaluated along that same path. **All four first coefficients are exactly zero.** This is an exact arithmetic result in the six-coordinate model, not yet a Lean theorem about the actual cofactors or their full remainder.

The generator checks 45 source pins and the inherited exact A01 receipt, cross-checks the two expressions for the second coefficient and the first gate variation, and checks the doubled rear-guard identities. Two independent runs agreed byte for byte. The receipt records 2,324 model multiplications, maximum stored-register size 1,904 bits, and maximum scale exponent 142. No omitted-row determinant or higher coefficient is evaluated here.

To reproduce from the repository root, use a fresh output directory outside the checkout:

~~~sh
tmp=$(mktemp -d)
(ulimit -v 262144; exec timeout --signal=TERM --kill-after=1s 9s \
  python3 -I -B ai-generated/research/sdirk8-center-one-b2-initial-q-exact-pilot/exact-b2-initial-q.py "$PWD" "$tmp/out")
diff -u ai-generated/research/sdirk8-center-one-b2-initial-q-exact-pilot/receipt.json "$tmp/out/receipt.json"
sha256sum "$tmp/out/"*.lean
~~~

The expected hash of the generated Lean candidate data is `cd7ff36a96ba33aa47dc77d4ca327fb21e366f16960332fd0bdbdab506ed6a17`. The candidate data are not duplicated here.
