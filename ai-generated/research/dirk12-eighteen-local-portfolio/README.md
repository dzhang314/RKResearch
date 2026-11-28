# Two exact width-18 DIRK12 tableaux covering all clean rings and finite characteristics

There is an 18-stage ordinary DIRK method of exact order 12 over
every nontrivial **clean commutative ring** with \(12!\) invertible.
In particular this covers every such local ring and every admissible
field. Independently it covers every such commutative ring of
positive characteristic, whether clean or not. It does not provide
a single 18-stage tableau over \(\mathbb Z[1/12!]\) or an
unconditional upper 18 for arbitrary mixed-characteristic rings.

## Two literal coefficient localizations

Let \(D_0\) be the least common coefficient denominator of the
[first width-18 rational tableau](../dirk12-eighteen-rational-three-copy/README.md).
The second literal here has the same old ten-row bank and three
whole copies, but it uses different head clocks and chronology.
First read the reverse nontraps \(1/4,1/18,5/6,1/6\).
The three proper head reciprocals are \((-141/16,69/16,621/22)\),
with sum \(261/11\) for this first-two mixed gate. Their clocks
are \(157/141,53/69,599/621\). The exact constructor checks the
literal reverse block and all three actual merges before exporting
the 18 physical rows. Its first two diagonal entries are again
\(0,1/60\). Its least common coefficient denominator \(D_1\) is
\[
311089160643825286795484959255206423228595805244349872788827800924160679492487869030400 .
\]

The standalone integer rooted replay checks all 7,813 conditions
through order twelve for the second literal. Its order-thirteen
bush, mixed, and tall density-normalized defects are
\[
\frac{654475009}{2604589449960960},\qquad
-\frac{225535403}{260458944996096},\qquad
-\frac{20114687033068879}{1038678701863219200}.
\]
The first two numerators have a checked Bézout identity. All three
denominators divide a power of \(D_1\). As with the first literal,
integer identities transfer the order to any coefficient ring
inverting \(D_1\), and the two checked next defects cannot both
vanish there if the ring is nontrivial. This is exact rooted
order, not just order at least twelve.

The actual denominators satisfy
\[
G=\gcd(D_0,D_1)=71700791500800,\qquad
(12!)^2=3200G .
\]
In particular \(D_1\) is prime to all seven primes
\(13,17,19,29,43,101,409\) that were unpaid in \(D_0\).
The arithmetic replay checks the denominator Bézout coefficients
and minimum factorial exponent of \(G\) directly.

## Where the two choices give a width-18 upper

*Local rings.* After passing to any target \(R\) with \(12!\) a unit,
\(D_0,D_1\) generate the unit ideal. A local ring cannot have both
in its maximal ideal. At least one literal therefore specializes.

*Clean commutative rings.* A ring is clean if every element is a
sum of an idempotent and a unit. Take \(x=uD_0\) and \(1-x=vD_1\)
using the unit ideal identity. Write \(x=e+w\), with \(e^2=e\)
and \(w\) a unit. In \((1-e)R\), \(x=(1-e)w\) is a unit,
so \(D_0\) is a unit. In \(eR\), \(1-x=-ew\) is a unit, so
\(D_1\) is a unit. Use the two tableaux on these two factors
of \(R\) and combine their entries. The rooted identities,
ordinary diagonal, and failure at order 13 follow componentwise
(disregard any zero factor).

*Positive characteristic.* Decompose by the prime-power
factors of the characteristic using the integer Chinese remainder
idempotents. On a \(p\)-power factor, every integer prime to \(p\)
is a unit, and \(p\) does not divide at least one of \(D_0,D_1\).
Choose that literal on this factor and assemble the entries.
This proof does not require the ring itself to be clean.

*After faithfully flat extension of any \(R\) with \(12!\) a unit.*
The product \(R[1/D_0]\times R[1/D_1]\) gives a faithfully flat
cover; the two localizations are flat, and a module that vanishes
on both is zero because the respective annihilating powers still
generate the unit ideal. Over this **extended** coefficient ring
one can use the two literals componentwise. This does not descend
the tableau to \(R\) in general; the proof does not assume a
descent or idempotent decomposition for arbitrary \(R\).

Use \(\mathtt{python3\ -B\ construct\mbox{-}companion.py}\) to
regenerate \(\mathtt{tableau18\mbox{-}companion.json}\), then
\(\mathtt{python3\ -B\ verify.py\ tableau18\mbox{-}companion.json}\)
for the independent rooted check and
\(\mathtt{python3\ -B\ coverage.py}\) for the integer receipts.
The first tableau has a separate native Lean certificate;
the second literal and this coverage proof are exact arithmetic
and mathematics, not a claim of a native certificate for the portfolio.

The [native proof of the full portfolio](NATIVE.md) checks the second literal
and the clean, local, and positive-characteristic theorems on pinned
Lean/Mathlib 4.36.0. The after-extension faithfully flat observation remains
a separate mathematical statement.
