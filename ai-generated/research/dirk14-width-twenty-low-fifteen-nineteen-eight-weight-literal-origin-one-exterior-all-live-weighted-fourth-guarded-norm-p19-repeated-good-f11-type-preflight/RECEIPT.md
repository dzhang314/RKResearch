# Exact degree-eleven preflight receipt

One arithmetic invocation completed after the read-only checkout and
canonical verifier were restored. It checked three exact endpoint
manifests and 20 listed files. It used immutable source-only manifest
`8ea6817e74c92f6110786272f0828addc19f5e1bb5de13305c3cb167c8ad0b7e` and `preflight11.py` SHA-256
`8fdd937f63fa4cded7d2bd98f3616bb3b47f2edbc42c77a3fcd3d44271e50ea7`.
Both sources, the wrapper and the pins are unchanged from the approved
draft. A read-only adapter executed the canonical verifier and the exact
Python entry point with the same 12-second cap and arguments as the
on-disk wrapper. An earlier interrupted launch before workspace recovery
did not start the verifier or any arithmetic.

Exit status 0 after 0.089384 seconds. Literal stdout is in
`expected.txt` (6009 bytes, SHA-256
`8b758340abef5d64dae976210636558834e59fbcf7975a31331db3d0543c5da5`); literal stderr is empty (SHA-256
`e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`). The coefficient arrays in stdout are complete.

The selected irreducible factor has ascending coefficients
`[5,4,2,6,5,4,17,1,8,0,10,1]`, SHA-256
`addd1bd916bdbe9fb5659661b73acceee59c6c14dfc1c64c9d0f0964a3a362e9`.
The other repeated-good support has degree 109, SHA-256
`2b4cbd8a4dd03d860eebb900acee2749e84b35db44336e1faa037a2bd810de0b`.
The untouched complement, including the zero-clock power, has degree 666,
SHA-256 `2422975602a367453dfcc8215a3c5505ecbc3ff20c6f531bec1e93d7dfef3d91`.
The complete retained support including the selected factor to power six
has degree 732, SHA-256 `61e30c1d9e50b1b9f2d50fe8acf36dbd76f3348ad566f3fec2df2ccfd51ddc67`.
No factor was removed.

The relative septic factor degrees are **1, 1, 2, 3**, with independent
whole-septic Frobenius gcd degrees **2, 4, 5, 4, 2, 7, 2**.
The monic septic and ordered factor polynomials have SHA-256
`bf1a984991690f3ab5bddf26e19f741d9ff8880d59d88d5ddf9e555f0818d3c1` and
`b259deaf347d26fa210124c0a37c8c0b1a745da4dae4387ab8889085ef1121df`, respectively, in the fixed degree-eleven
basis printed in stdout. No hull splitting extension, role determinant,
diagonal guard, fifth companion, or new exclusion was evaluated.
