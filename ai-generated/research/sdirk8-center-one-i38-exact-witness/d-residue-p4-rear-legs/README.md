# Fourth-pair rear coefficients

The exact replay cross-checks the four three-coefficient vectors against an independent head-and-hop calculation. Its Lean data module records the coefficients but does not assert equality to the actual model.

From this directory, with an absent output directory outside the checkout:

```sh
sha256sum -c SHA256SUMS
(ulimit -v 262144; timeout 10s python3 -I -B replay.py <checkout-root> <fresh-output>)
```
