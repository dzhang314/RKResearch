# Center-one residue pair minors

The bounded exact replay checks 28 short pair-minor coefficients and 16 cofactor coefficients using two determinant expansions. The Lean module records the data; the native numerical identities are separate.

From this directory, with an absent output directory outside the checkout:

```sh
sha256sum -c SHA256SUMS
(ulimit -v 262144; timeout 10s python3 -B replay.py <checkout-root> <fresh-output>)
```
