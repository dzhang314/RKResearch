# Center-one middle-pair residue checks

This replay verifies the constant term of the first middle pair and the degree-two term of the second by independent paired contractions. The Lean data file records the intermediate slots; it does not establish their equality to the model.

From this directory, with an absent output directory outside the checkout:

```sh
sha256sum -c SHA256SUMS
(ulimit -v 262144; timeout 10s python3 -B replay.py <checkout-root> <fresh-output>)
```
