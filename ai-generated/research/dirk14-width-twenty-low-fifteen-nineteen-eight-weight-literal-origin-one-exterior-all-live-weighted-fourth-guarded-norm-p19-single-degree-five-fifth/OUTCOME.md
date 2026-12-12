# Verified single quintic fifth-companion pilot

The one authorized run of draft manifest
`fde323995c0f864835b20742e17aeeb469ef9f83dee6a127f89a40f212a628eb`
completed in 0.449 s under its 20 s cap. The five direct
input manifests and all their entries passed; stderr is empty.
The literal output SHA-256 is
`25917ad99df6f913d3e09b51d9c056f2c694417f928af0e8ced5a77964e6750b`.
The mathematical source, launch script, input pins, limits
and proof README are byte-identical to the reviewed draft.
Only this outcome and the two literal streams have been added.

The sole simple-good degree-five factor over \(\mathbb F_{19}\) is
\[
                 T^5+11T^4+T^3+10T^2+13T+4 .
\]
The relative septic factor degrees are \(1,1,2,3\),
with absolute splitting degree 30. Of the 420 verified
padded marked/first-adjoint roles, 419 have constant gcd
and one has linear gcd. The two forms have full degree
three in every role, so there is no common point at
infinity. Both independent fifth-companion evaluations
agree and are nonzero at the unique finite common point.
The finite guard happens to be nonzero there, but this
fact is not used to reject the point.

Consequently, in the precise earlier-ghost weighted-fourth
DIRK14 chart of the proof, no actual parameter can reduce
to any root of this factor at a place over 19. This excludes
one residue orbit of degree five. No other residue factor,
other ordering, coalescent fiber, or unrestricted stage
bound has been tested. No survivor was discarded.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash fifth5.sh | diff -u expected.txt -
~~~
