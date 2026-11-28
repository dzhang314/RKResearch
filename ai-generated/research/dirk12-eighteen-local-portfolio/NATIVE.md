# Native width-18 DIRK12 for clean, local, and positive-characteristic rings

Both literal tableaux and their portfolio are kernel-checked.
For each literal the denominator-qualified theorem supplies
a lower-triangular \(18\)-stage matrix \(A\), with \(A_{00}=0\)
and \(60A_{11}=1\), and proves \(\operatorname{HasOrder}(12)\)
and \(\neg\operatorname{HasOrder}(13)\) for the same matrix
and weights. Its coefficient hypothesis is that the
literal integer denominator is a unit in the nontrivial
commutative target ring.

The second literal is
\(\mathtt{RKResearch.Certified.DIRK12RationalEighteenCompanionFlag.exists\_exact\_localization}\).
It reuses \(\mathtt{ScaledIntegerFlagReplay}\), not the
Python rooted check. The integer data are generated from
\(\mathtt{tableau18\mbox{-}companion.json}\) with the
hash in the accompanying source receipt. The flag sizes
in grades \(0,\ldots,11\) are
\(0,0,0,1,2,4,7,10,12,14,15,16\). The kernel checks
every paid grade action, product, and output condition,
and certifies actual next bush and mixed defects with
coprime numerators \(654475009,-225535403\).

## The three coefficient-ring theorems

In the namespace
\(\mathtt{RKResearch.Certified.DIRK12EighteenPortfolio}\)
the following theorems return the same exact width-18
statement, with \(12!\) a unit:

- \(\mathtt{exists\_exact\_local}\), with the local-ring instance.
- \(\mathtt{exists\_exact\_clean}\), with the clean hypothesis
  explicitly stated as every \(x\) admitting \(x=e+w\)
  with \(e^2=e\) and \(w\) a unit.
- \(\mathtt{exists\_exact\_positive\_characteristic}\),
  with \(\mathtt{CharP\ R\ p}\) and \(p\ne0\). The integer
  \(p\) need not be prime and the ambient ring need not be
  finite, reduced, or clean.

The exact integer identities making the two denominators
generate the unit ideal are checked in the kernel. The modular
lemma \(\mathtt{exists\_exact\_of\_projected\_scales}\) combines
the two actual integer matrices and their vectors after
taking inverse scales on complementary idempotents. It
uses scalar idempotent cuts of the actual rooted
polynomial, so no product decomposition of the stage set
or field assumption is needed. If the combined tableau
had order 13, each component would kill both of its
normalized next defect numerators. The two Bézout
identities force each component's support idempotent
to vanish, contradicting nontriviality.

For the finite-characteristic theorem, the first denominator
has an idempotent positive power already in \(\mathbb Z/p\),
by repetition in a finite monoid. Its image supplies a
projector on the target. The complementary component uses
an inverse of \(1\) minus a nilpotent, as certified by the
same scalar proof. This does not rely on locality of the
full coefficient ring. The clean case gets its projectors
directly from the clean decomposition.

No theorem claims width 18 over all commutative rings
inverting \(12!\). In particular, a faithfully flat
cover in the mathematical note is a base extension,
not a descent result in this native packet.

## Replay

Run \(\mathtt{bash\ replay\mbox{-}portfolio\mbox{-}native.sh}\)
from this directory. It regenerates the data byte-for-byte,
builds the listed dependencies and target modules, and
runs separate imported typed audits for the companion and
all three portfolio scopes. Verified on Lean **4.36.0**
with Mathlib
\(\mathtt{fc4f59e577feb1a4956671bc04ac18aaaf8cd842}\).
All published endpoint proofs use only
\(\mathtt{propext}\), \(\mathtt{Classical.choice}\),
and \(\mathtt{Quot.sound}\). The full Mathlib-dependent
proof was not recompiled on other Lean releases.
