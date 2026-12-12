# Center-one rear word slots

The bounded exact replay checks 14 short oriented residue reads against independent forward and backward evaluations. Six shallow prefix formulas agree with the previously recorded E/O values. The stock Lean data module records the slots; the separate prefix module proves the two-front formula and the base moment at center one. This does not prove the native numerical identities for the slots or close the center-one branch.

From this directory, with the checkout root and a fresh output directory outside that checkout:

```sh
sha256sum -c SHA256SUMS
(ulimit -v 262144; timeout 10s python3 -B replay.py <checkout-root> <fresh-output>)
```
