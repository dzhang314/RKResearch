# Exact one-bank DIRK14 scalar exclusion of the zero, unit, or proper formal pole

**Scope.** For a single actual four-head bank satisfying any of the five unmarked or marked scalar fits of the [exact interval construction](../dirk14-m6-two-two-live-bw-twelve-head-headed-formal-marked-poles-bilateral/README.md), its oriented affine denominator is genuinely nonconstant and its absolute zero is different from \(0,1,a_*\). This needs only one such bank, not a simultaneous reflected match. Applied to the original real width-19 full-\(E_{11}\) \(M_6(2,2)\) twelve-head, live \(q,bw\), escaping \(F_4\), headed-formal-\(a\) chart with a headed \(\theta\ne0,a\), it holds whenever **at least one** of the [actual compensated first-four banks](../dirk14-m6-two-two-live-bw-twelve-head-headed-formal-early-headed-carrier/README.md) misses \(\theta\). In particular \(g\) is nonconstant and \(g(0),g(1),g(a)\) are each nonzero for a headed numeric-unit \(\theta=1\): inverse has oriented carrier zero and nonzero clock detections necessarily miss it. This is a denominator restriction, not an exclusion of all unit carriers or a width bound.

## Exact replay and real transfer

The exact one-bank coefficient and root conditions are the same as in the full interval parent. We replay that parent as published in each backend, retaining all its certified unmarked scales and all four marked snapshots for each of the six fixed embeddings. Its one-bank slope guards already exclude the constant case. There are 368 real necessary intervals in all: 72,66,76,50,60,44. On each one, the interval is separated from the exact numeric 0 by more than \(1/1000\), from the exact numeric 1 by more than \(1/1000\), and from its **own fixed** real \(a_*\) bracket by more than \(1/1000\). No counterpart bank, measured stage sign, zero-degree reduction of unknowns, or numerical near-zero predicate is used for these three exclusions. In reverse orientation the set \(\{0,1,a\}\) reflects exactly to \(\{1,0,1-a\}\), so these three absences are assertions about the original \(g\), not merely the scaled shadow \(g(1-X)\).

The standard backend uses the parent Arb roots. The direct backend retains the parent rational Rouché certificate for every root and uses the same verified rational interval endpoints to compare disjoint sets. The six \(a_*\) brackets are those already verified against the fixed degree-six Legendre polynomial, not arbitrary approximations or fitting clocks.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
