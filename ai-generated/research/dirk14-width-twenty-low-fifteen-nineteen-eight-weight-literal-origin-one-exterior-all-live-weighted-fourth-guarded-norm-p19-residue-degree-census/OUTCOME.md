# Exact ground-field residue census receipt

The one authorized invocation in draft manifest
`bce441dcccd804d6df5b15cb35ed32bb6ecfcbe54997b6ed22a8af7ba20b7915`
completed in 25.874 s under its 60 s arithmetic ceiling,
with empty stderr and the one unchanged live structural input
verified first. The script, launcher, input pin, proof README
and resource plan are unchanged. Only this outcome and the
literal expected streams were added.

The table below records irreducible **degrees, not roots or
factor coefficients**, and the multiplicity of those factors in
the full degree-6360 structural quotient.

| Clock residue class | Multiplicity | Factor degrees, including repeats in the census |
| --- | ---: | --- |
| Distinct nonzero clock hull | 1 | 2, 5, 7, 11, 12, 17, 33, 865, 3836 |
| Distinct nonzero clock hull | 6 | 1, 1, 11, 12, 95 |
| Coalescent hull, no zero clock | 70 | 2, 10 |
| Zero clock, otherwise simple hull | 12 | 1 |
| Both zero clock and coalescence | any | none |

The multiplicity-weighted degree partitions are 4788 simple-good,
720 repeated-good, and 852 clock-bad. The sum is 6360, and the
degree counted once per distinct factor is 4921. The exact
discovery, certificate, and square-free loop counts are 1971,
4920, and 70 respectively.

Only the arithmetic and degree census in the approved source
were executed. A degree factor in this table is a necessary
residue locus, not an actual real tableau or parameter lift.
No role, fifth companion, guard-locus exclusion, equal-degree
splitting, extension field, or new bound is claimed. All
repeated and clock-bad factors remain in their recorded classes.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash census.sh | diff -u expected.txt -
~~~
