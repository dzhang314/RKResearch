# Fourth-pair front coefficients

The exact replay cross-checks both compact front vectors with independent head-and-hop and head-and-mark calculations. It records 24 coefficients and three shared weights. The Lean data module states no identities; the adjacent native proofs establish them and use them for the pair check.

From this directory, with an absent output directory outside the checkout:

```sh
sha256sum -c SHA256SUMS
(ulimit -v 262144; timeout 10s python3 -I -B replay.py <checkout-root> <fresh-output>)
```
