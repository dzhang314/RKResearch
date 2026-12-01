# Portable exact Lobatto scalar primitive interval inventory

Five disjoint rational boxes in (0,1) bracket all five roots of
D(X)=132X^5−330X^4+300X^3−120X^2+20X−1; the stock receipt
checks exact polynomial sign changes. The companion native real
root-exhaustion and interval interpretation are separate.

The seven integer interval codes are 0, five interior boxes, and 1.
The reverse inventory is all 156 omitted-target combinations for
a target in the five interior boxes or 1 and at most three
factors at other such scores. The forward inventory is all 40
four-element factor sets drawn from 0 and the five interior boxes,
with target among the interior boxes or 1 and outside the set.
Every interval for J[X ∏(X−a)] at the receiver is strictly
separated from zero by more than 1/100000; the executable stores
the exact 60-fold multiple to clear all primitive denominators.

Run `python3 replay.py` for independent standard-library Fraction
evaluation. Compile `ERK12WidthEighteenLobattoOmittedIntervals.lean`
after the same published Init-only `ERK12WidthEighteenGaussOmittedIntervals`.
Passed single-thread stock Lean 4.34.1 (7.64 s), 4.35.0 (7.14 s),
4.36.0 (7.88 s), and 4.37.0-rc1 (6.49 s). Printed inventory uses
no axioms in 4.34.1, and only the ordinary axiom set in the later
releases; no native-decide compiler axiom. The interval matching
and actual-tableau payment remain independent prerequisites.
