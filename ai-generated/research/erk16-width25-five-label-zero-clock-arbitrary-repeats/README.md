# Five numerical contrasts including zero: no bound on physical repeats

In a field with \(16!\ne0\), consider the genuine weak-five
quartic/tertiary contrast ports of the original width-25
order-sixteen lower-middle chart. If there are exactly five
numerical contrast labels **including forward clock zero**,
they are impossible with any number or placement of physical
repeats. In particular the physical zero-clock contrast need
not be the original origin. This is a conditional scalar and
actual-mask result, not an unconditional conclusion about a
dead origin with five nonzero contrast clocks.

## 1. Original mask input even if the physical origin is dead

In the original hypothesis of the
[lower-middle census](../erk16-width25-full-eighth-lower-middle-census/README.md),
\(f_8=10,\ f_7\le8,\ f_5=5,\ f_6=6\), positive fifth fit rank
and blind rank three, the first part of its Section 4 earns
the actual fourth-grade pair and the entire grade-four blind
carrier. Use \(q(X)=Q_\ast(1-X)\) and the compensated quartic
column \(\theta\) there. It vanishes at the seed and nonorigin
blind rows; it equals \(q(c_i)\ne0\) on the actual contrast.
At any other live zero-seed nonunit coordinate the zero
contrast forces \(q(c_i)=0\), and \(F_7\)-nullity forces the
pure part also to vanish there. The only extra possible
support is the physical terminal and the physical origin.
No claim about \(q(0)\) is made if that origin is dead,
as required by the [origin-guard correction](../erk16-width25-origin-guard-erratum/README.md).

Let \(u\) be the first physically encountered nonzero contrast
clock, \(a\) the first contrast clock outside \(\{0,u\}\),
\(z\) the last contrast clock, and \(h\) the latest contrast
clock different from \(z\). The original forward multipliers
\(X,X^2\) at \(u\), and \(X(X-u)\) at \(a\), kill every
relevant earlier physical contrast and also any extra
original-origin support. The terminal is not a causal
predecessor. The pure correction for the actual advance is
in \(F_7\), which vanishes at the physical contrast receivers.
The original reverse two unmasked stops at \(z\) and one
masked stop at \(h\) use the actual quartic/tertiary fits and
the full \(E_8\) band as in the
[repeated-stops proof](../erk16-width25-fourth-mask-repeated-contrast-stops/README.md).
These reverse stops use the actual contrast support, not the
forward source \(\theta\). Thus all the same stopped equations
hold with arbitrary repeats. The four nonzero numerical
labels give the same quartic \(Z\); multipliers \(XZ X^j\)
for \(0\le j\le5\) vanish on the whole physical contrast,
so the six global equations are unchanged as well.

## 2. A single forward inner stop always suffices

For \(z=u\) or \(z=0\), use the normalized cofactor quartic
and the six global equations from the repeated-stops proof.
That precise univariate arithmetic only uses \(u\ne0,1\)
and the fact that \(X-u\) divides the monic quartic \(Z\).
It does not use the number of original rows or either
inner stop, so applies without a repeat-count assumption.

Now let \(u,z\) be distinct and nonzero. Low degrees and
cubic are the same paid gates as in the
[repeated-five join](../erk16-width25-fourth-mask-repeated-five-complete/README.md).
For degree four, the same projection and integer hull leave
only the same three prime characteristics. The exact
[exceptional replay](../erk16-paid-weak-five-quartic-exceptional-primes/README.md)
solves the four outer and six global equations first,
independently of either inner stop. It verifies precisely
one geometric outer pair in each prime, a one-dimensional
actual \(q\)-kernel, and the forward primitive
\[
                I(T)=\int_0^T X(X-u)q(X)\,dX
\]
coprime to \(Z_2=Z/((X-u)(X-z))\). If the actual \(a\ne z\),
then \(a\) is a root of \(Z_2\) and \(I(a)=0\) is impossible.

If \(a=z\) instead, the same unique geometric survivor
also has **\(I(z)\ne0\)** in all three primes. The adjacent
standalone exact replay checks those three nonzero values
directly. It constructs the original normalized four
outer rows over the prime field at their previously
certified sole survivors \(u,v=1-z\), checks rank four
and the nonzero value on the monic kernel polynomial.
These residues survive any extension; scaling the kernel
polynomial does not change nonvanishing. The actual inner
stop at \(a=z\) is therefore also impossible. The reverse
inner stop is not used by this final residue argument.

This is a proof for five numerical contrast labels
including zero, even in the exactly-seven-seed chart
when its stated actual fourth mask has already been earned.
It does not remove the remaining possibility of a dead
origin with **five nonzero** numerical contrast labels.
No Lean check or stronger numerical stage-floor claim is
made. Run the extra exact arithmetic with standard Python:

    python3 replay.py
