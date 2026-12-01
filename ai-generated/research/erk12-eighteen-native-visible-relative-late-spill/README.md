# ERK12 width 18: the visible-quintic spread has a genuinely late exterior line

Let a strict, original `Fin 18` characteristic-zero tableau have
`HasOrder 12`, actual pure sextic rank seven, and visible quintic.
There is a paid retained cut with six retained suffix slots, no
removal before the original cut, and a true original sextic
(eta) that is zero strictly before the cut and is outside
(S=F_5+CF_5). It follows that (F_6=S+Keta).

The proof chooses a minimum retained width among chronological
paid tail retractions. Failing the stated spill, the real original
fold criterion removes any nontrivial retained raw tail kernel.
Minimality forces saturation, so the paid suffix exit supplies
an ordinarily pool-balanced, nonraw true late sextic. Its four
actual (hP_3) payments and the protected slot debit allow promotion
to the required exterior line. No ordinary order is claimed after
any retained fold; the line and the cutoff are original.

Direct public import: `ERK12WidthEighteenPromoteLateSpill`.
Checked with Lean 4.36.0 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`
and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, 3.352 s
wall, using only `propext`, `Classical.choice`, `Quot.sound`.
