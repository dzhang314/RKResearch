# The eight-seed zero-fifth ERK16 chart is excluded

Let \(A,b\) be an original strictly explicit 25-stage tableau of
ordinary rooted order sixteen over a field of characteristic zero
or \(103\). Write \(F_j\) for its pure rooted-grade space (grade
is size minus one), \(f_j=\dim F_j\), \(c=A\mathbf 1\), \(y=1-c\),
and \(d=2A^{\mathsf T}(yb)-y^2b\).
Assume
\[
                       (f_5,f_6,f_7,f_8)=(5,6,8,10)
\]
and actual zero fifth fit. Then the number of distinct numerical
\(y\)-labels with \(d_i\ne0\) cannot be **eight**. This is a
written join of exact arithmetic and actual tableau proofs.
It is not a Lean endpoint or an unrestricted width-25 exclusion.

## 1. It suffices to use the normalized tableau

Under the eight-label hypothesis the
[output normalization](../erk16-width25-zero-fifth-eight-seed-normalization/README.md)
earns sixteen physical seed rows, two per label, the eight literal
blind axes \(\mathcal H\), and the separate terminal. It constructs
invertible disjoint lower equal-clock shears preserving strict
explicitness and ordinary order sixteen, the clocks and seed support,
and transporting all pure/full spaces through the needed grades.
In particular all four ranks in the hypothesis are unchanged.
The zero fifth fit also persists: the original \(F_5\subset
F_6\subset\mathcal H\) transports identically on \(\mathcal H\),
whose coordinates still have \(d=b=0\). Equivalently, the fit's
two paired read rows \(d\) and \(yb\) transform by the same dual
change and remain zero on the transported \(F_5\).

After normalization each seed label has one output-bearing and
one zero-output copy; the normalized \(w\)-read at the output copy
is zero. The original origin is still the output-bearing member of
its pair: its \(w\)-read is zero, the difference of the two
\(w\)-reads is nonzero, and the original weighted-mean identity
forces the other member's original \(b\) to be zero. The origin
clock is zero, the terminal clock is one, and the other seven
forward labels are precisely the internal Lobatto clocks. Every
normalized output has genuine monomial stage order eight.
These conclusions are earned by the original normalization
on both domains, with no positivity requirement.

## 2. Dispatch the two actual blind alternatives

The [common blind-tap dichotomy](../erk16-width25-zero-fifth-eight-seed-suffix/README.md)
exhausts the normalized tableaux: the restriction of every output
row of \(A\) to \(\mathcal H\) is a common functional times a row scalar.
Either all scalars vanish, or every nonorigin output scalar is
nonzero. The cases are separate.

* **Zero blind taps.** The
  [zero-blind exclusion](../erk16-width25-zero-fifth-eight-seed-zero-blind/README.md)
  independently uses all seven earlier internal silent rows.
  The first five such physical rows and the last three ports
  force a genuine three-space to contain a forbidden squared
  clock mark. This proof does not divide by a blind output
  coefficient or invoke any live-blind chronology.
* **Nonzero common blind tap.** All eight blind rows are before
  the first nonorigin output by the paid trailing-blind crop.
  Let \(k\) count the earlier zero-output internal seed providers.
  There is exactly one zero-output copy at each of seven internal
  labels, hence \(0\le k\le7\). The
  [at-least-four proof](../erk16-width25-zero-fifth-eight-seed-first14/README.md)
  excludes \(0\le k\le3\), including cases where an earlier silent
  provider shares the first output label. The
  [four-provider](../erk16-width25-zero-fifth-eight-seed-first15/README.md),
  [five-provider](../erk16-width25-zero-fifth-eight-seed-first16/README.md),
  [six-provider](../erk16-width25-zero-fifth-eight-seed-exact-six-providers/README.md),
  and
  [seven-provider](../erk16-width25-zero-fifth-eight-seed-exact-seven-providers/README.md)
  proofs exclude \(k=4,5,6,7\), respectively. These proofs all
  allow the separate zero-clock origin mate on either side
  of the first nonorigin output. No support or chronology
  is inferred from a numerical ordering of the clocks.

Both alternatives are contradictory, so the original eight-label
tableau cannot exist. Each arithmetic dependency includes its own
exact characteristic-zero transfer and characteristic-\(103\) check;
no claim is made in any other positive characteristic here.

## 3. Residual scope

The [lower-middle census](../erk16-width25-full-eighth-lower-middle-census/README.md)
and [zero-fit structure](../erk16-width25-single-step-zero-fit-seven-seeds/README.md)
already require at least seven seed labels, give the same eight
literal blind axes, and separately exclude exactly seven seed labels
in this pure-rank/zero-fit case. If the number of labels is at most
fourteen then all signed seed masses cancel per label by
interpolating the paid tests \(dY^j=0\) for \(0\le j\le13\).
At least two physical seed rows are then required per label.
Only sixteen seed slots are available alongside the eight
blind axes and the terminal, so at most eight numerical seed
labels can occur in that range. Consequently only **fifteen
or sixteen** seed labels remain possible in this same original
pure-rank and zero-fit subchart over the stated two domains.
No result for either of those remaining counts, other pure
ranks, other fifth fits, or a change to the overall stage
floor follows from this join.
