# Exact fixed-group support at degree 95

The third tested group (fixed fourth clock 0 in the ordered pair of
fixed clocks; early set consisting of the other fixed clock and the
irreducible quadratic) has a square-free degree-two shared finite
divisor and no common infinity. The guard norm is a unit at both
finite points, so all three choices of distinguished early clock
have unit guards there.

The three roles each pay at least two formal determinant orders.
This exhausts all six orders of the degree-95 factor. The other
roles cannot vanish. No point is deleted in this proof: the shared
fifth companion has not been tested. The raw and independently
joined residual degrees remain 594 and 570.

Reproduce with `sha256sum -c SHA256SUMS` and `bash fixed95.sh`,
using python-flint 0.9.0, and compare the literal stdout and stderr.
