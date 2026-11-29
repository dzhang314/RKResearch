# Fifteen-stage exact ERK10 over the 13-adic integers

There is a strictly explicit 15-stage Runge–Kutta method of **exact order ten over \(\mathbb Z_{13}\)**. The same method gives exact order ten over \(\mathbb Q_{13}\), every \(\mathbb Z/13^k\) (\(k\ge1\)), and every nonzero commutative algebra over any of these rings. In particular this covers all nonzero commutative rings of characteristic \(13^k\). No stage minimum, rational tableau, or uniform factorial-only bound follows.

Unlike the [earlier nonintegral \(13\)-adic literal](../erk10-fifteen-q13/README.md), this literal really does reduce and lift. Its mod-13 instance has weighted host error zero pointwise, while the error vector itself is nonzero. The 13-adic method is obtained from a characteristic-zero tower; the proof does **not** assume a full-Jacobian Hensel condition on the 1,205 order equations or extrapolate from any finite lift.

## An exact tableau in a rational tower

Use the [non-origin fixed-\(q\) construction](../erk10-fifteen-nonorigin-center/README.md) at rational outer triple \((c,g,R)=(4,2,6)\). The artifact [tower.json](tower.json) contains its actual three monic relations, all \(15^2+15\) matrix entries and weights, all row sums, and the normalized eleventh-order bush discrepancy. The ambient algebra has dimension \(3\cdot2\cdot2=12\) over \(\mathbb Q\); irreducibility is not needed. Its generators are \((\tau,d,a)\), corresponding to file keys \(R,g,a\).

The [whole-algebra audit](field-replay.txt) scales to an integral basis and a 4,579-decimal-digit common denominator. The standard independent rooted-tree enumerator checks the strict matrix, the actual clocks, every one of the 1,205 order conditions **in all 12 coordinates**, and a nonzero mod-103 determinant of multiplication by the normalized bush defect. This is an exact characteristic-zero check, not modular evidence for an equality.

## Integrality at a specified place

Clear the denominators and common integer content of the monic cubic. At \(\tau=2\bmod13\) the resulting primitive cubic vanishes, with derivative \(7\bmod13\). The other two polynomials are monic quadratics, with \(13\)-integral coefficients after calculating in \(\mathbb Z_{13}[\tau]\); the last in fact does not depend on \(d\). At \(d=3,\ a=7\bmod13\), both vanish and their derivatives are \(11,\ 9\bmod13\), respectively. Simple-root Hensel gives a homomorphism from the entire rational tower to \(\mathbb Q_{13}\). One need not divide by the leading coefficient of the integral cubic in \(\mathbb Z_{13}\); the monic rational polynomial has the same zero in the fraction field.

Every coefficient in the rational power-basis expansions of every matrix entry, weight, clock and bush discrepancy has 13-adic valuation at least \(-3\). Compute the three Hensel roots to precision \(13^4\). Scaling each full expansion by \(13^3\) before evaluation leaves polynomial coefficients integral at 13. Therefore its value modulo \(13^4\) at the three root approximations is exactly its residue at the true roots. The 256 scaled evaluations all equal \(13^3r\bmod 13^4\) with \(0\le r<13\); the bush has \(r=3\). **Thus all coefficients are integral and the bush is a unit**. This proves existence at all powers simultaneously. The normalized identities hold in the integer ring by its injection into the fraction field. Entries reduce, in full, to the [separately enumerated F13 tableau](../erk10-fifteen-small-prime-split/tableaux-13.json).

The explicit [64-digit literal](tableau-13pow64.json) is an additional reproducible check. [local.py](local.py) lifts the three simple roots to 67 digits before evaluating the expansions, retaining the three possible digits of loss. The [direct check](local-replay.txt) tests every rooted equation on the resulting integers. The finite [core Lean file](Integral13Local.lean) separately computes the three four-digit root congruences, simple mod-13 derivatives, and all 256 scaled residue evaluations from their modular coefficients. This finite arithmetic certificate is not itself a Lean formalization of Hensel, the tower embedding, or the full all-exponent statement.

## Reproduce

From this directory, using the unmodified sibling packets (Python standard library, SymPy for reconstruction, GMP/G++ for the independent full-algebra verification):

~~~sh
S=../erk10-fifteen-split-fixed-q-spectrum
N=../erk10-fifteen-nonorigin-center
Q=../erk10-fifteen-q3
python3 -B "$N/nonorigin-literal.py" "$S" /tmp/erk10-13-tower.json 4 2 6
cmp tower.json /tmp/erk10-13-tower.json
g++ -O3 -std=c++17 "$Q/verify-q3.cpp" -lgmpxx -lgmp -o /tmp/erk10-13-replay
python3 -B "$Q/emit-integer-q3.py" tower.json | /tmp/erk10-13-replay | diff -u field-replay.txt -
python3 -B local.py tower.json 13 2 3 7 64 /tmp/erk10-13-64.json
cmp tableau-13pow64.json /tmp/erk10-13-64.json
python3 -B ../erk10-fifteen-small-prime-split/verify.py tableau-13pow64.json
python3 -B emit_gate.py
lean -j1 Integral13Local.lean
~~~
