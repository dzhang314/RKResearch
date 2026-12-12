# Exact structural-division receipt

Both authorized sequential modes of the source draft passed. The checked
script, pin table, wrapper, and mathematical README are unchanged from
`503b083dfb418e58782ce4ba29999a78ea60bf073976863c6b546b653b0255fb`.
Only this outcome and the literal expected streams have been added.

From the fixed degree-6720 unnormalized input, the structural divisor
has degree 360 and leading coefficient 16 in the prime field. The exact
quotient has degree 6360, leading coefficient 18 and constant 10. Its
ascending coefficient JSON has SHA-256
`823ab35700a7576bcf06a1a592d205d6461345856f8017750a0bd45d87059628`.
Both the whole Sylvester/Newton/division method and the quotient
multiplication/Lagrange/short-division method reproduced the original
coefficient array by exact recombination. Every one of the four live
input manifests and all their entries was checked in each mode.

Each literal stdout has 17,046 bytes and SHA-256
`6fa4f99abf84b3d2e4361b283dbb3f90f01560215abb8dfba24e65e97b67667a`.
Both stderr streams are empty. Arithmetic wall times were 0.205 s
standard and 0.561 s direct with the unchanged 12 s ceiling.

This is only an exact divisor removal. The quotient retains any further
occurrence of factors supported on the zero-clock or coalescent loci,
and all multiplicities. No factor, root, gcd, new norm input, companion,
or additional tableau exclusion was computed. The broader real DIRK14
stage interval is unchanged.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash divide.sh | diff -u expected.txt -
bash divide.sh direct | diff -u expected.txt -
~~~
