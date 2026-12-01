# The additional quartic diagonal field cannot support the all-dirty depth-eight layouts

Assume ordinary RK order ≥8, a common nonzero diagonal g, width ≤10, true active depth eight, sole doubled forward height 1, 6 or 7, and all original quadratic defects nonzero. The last irreducible in the [seven-field cover](../sdirk-eight-depth-eight-dirty-seven-field-cover/README.md),
`1680g⁴−840g³+180g²−20g+1`, is impossible over every characteristic-zero field. This is distinct from the [six earlier boundary fibres](../sdirk-eight-depth-eight-dirty-six-boundary-fibres/README.md).

Work in K=Q[g] modulo this irreducible. The actual D42 has degree 18 in v and D9 has degree 3, with nonzero leading coefficient in K. The normalized monic D9 is exactly
```
H(v) = v³ + (−1260g³+630g²−135g+17/2)v²
          + (−2520g³+840g²−60g+3)v
          + (2240g³−840g²+100g−6).
```
All nineteen original coefficients satisfy D42=H·V with deg V=15 in K[v]. This is division by the **whole literal forbidden cubic before reduction**: [D9=0 is excluded on each real or complex placement](../sdirk-eight-depth-eight-long-d9-impossible/README.md). No original splitting into linear rational functions and no assumption that a legal point avoids the three forbidden residues is used. A true finite ratio therefore must annihilate V. The [true physical covariance E₀ and five-site square F₈₀](../sdirk-eight-depth-eight-dirty-six-boundary-fibres/README.md#original-all-dirty-test-and-all-twelve-complete-places) also give R=Res_x⁽³˒⁸⁾(E₀,F₈₀)=0 in characteristic zero, even if the x-leading terms drop at the particular ratio.

At (p,g)=(65537,42419) and (786433,757788), the defining quartic is degree four with a simple chosen root. All original coefficient denominators are units. The D9 leading coefficients are respectively 30148 and 692364; the full residual V retains degree 15, with leading coefficients 17697 and 775762. The reduced H cubics have three simple roots in each residue field, listed explicitly in [full-exact.txt](full-exact.txt); the product identity is checked without dropping any of them at specialization. At each place the original E₀,F₈₀ retain x-degrees 3 and 8, R retains v-degree 171 (its original bound), and the gcd of R with **all of V** is one. Every embedded copy of K admits the corresponding place. Extending it to a putative ratio field, the full unit-leading V makes that ratio integral and its residue is a common root, impossible. There is no integrality requirement for x.

With Python-FLINT 0.9.0 run `python3 -Bu certify.py`, `python3 -Bu direct.py`, `python3 -Bu kernel.py`. The second script independently reconstructs V by *ascending* formal-series coefficients at the constant term, checks all nineteen convolution entries in K, then compares 172 independently interpolated padded x-resultants and full quotient remainders at each place. `python3 -Bu stock.py LEAN EMPTY_DIRECTORY` builds the [two portable degree-15 Bézout identities](../../lean/RKCert/ReviewedNative/SDIRK8DepthEightDirtyQuarticBoundary.lean) plus the public importer. These finite kernel checks are not a native formalization of the physical order-eight transport.
