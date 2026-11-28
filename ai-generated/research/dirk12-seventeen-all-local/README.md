# Exact 17-stage DIRK12 over every admissible local ring

There are four literal ordinary DIRK tableaux in this dossier.
Each exactly satisfies all 7,813 rooted conditions through grade 12.
For each literal, two integer-normalized grade-13 defects have coprime
reduced numerators, so they cannot both vanish over any nonzero
commutative ring in which that literal's denominator is a unit.
The gcd of the four individual denominators is 1032727449600,
a divisor of \((12!)^3\).
Consequently, **every nonzero commutative local ring inverting \(12!\)
admits an exact order-twelve ordinary DIRK method with 17 stages**.
No lifting, Henselian assumption, completeness, or real ordering is used.

This is a choice among rational literals. It is not a single tableau
over \(\mathbb{Z}[1/(12!)]\), a descent result for arbitrary rings, or
a change in the lower bound. The old 18-stage single-tableau construction
continues to cover arbitrary nonzero commutative rings inverting \(12!\).

## Literal constructions and arithmetic scope

| Literal | Older exceptional primes dividing its denominator |
|:--|:--|
| `earlier-rational17.json` | 13, 17, 19, 23, 151 |
| `tableau17-late-zero.json` | 13, 17, 23 |
| `local13-23.json` | 17, 19 |
| `local17.json` | 19, 23 |

The second literal is the previously frozen independent late-zero-offset
construction. The last two are new. Other primes can divide these new
denominators; this table concerns their intersection with the old, fully
factored obstruction set. The first choice works at all other residue
characteristics (including zero). The second works at 19 and 151, the
third at 13 and 23, and the fourth at 17. These four actual donors are
minimal *within this stated collection* for the gcd condition.

* The combined 13/23 literal uses six nonzero weighted cubic offsets at
  \(2/33,2/11,1/3,1/2,2/3,5/6\). Its explicit later zero-offset clock
  \(h=-67\) is physically placed after both the \(2/33\) and \(2/11\)
  offset inputs. The local arithmetic solves the simultaneous residue
  requirements, and the exact rational reverse fit retains both signed
  nonzero taps into the earlier rows. The rational leading head
  distances from 1 are \(-113,6,7787862791976/88904990981491\).
  The constructor verifies the true low and high reverse reads,
  that signed late-row equation, all row sums, and all three physical
  causal merges. `local13-23-reverse.json` records the unmerged literal.
* The 17 literal uses a **different** seven-live-body profile. The three
  copies are \(1/3,1/2,2/3\), the four genuine bodies occur in reverse
  chronology \(3/10,8/15,2/5,2/15\), and the exact reciprocal-distance
  parameter is \(100/7\). All pre-head body offsets and causal body
  equation taps are factorial-paid. The leading head distances
  \(3,-1/3,21/356\) preserve a separated, live scalar quadrature modulo
  17. The complete physical literal is 17-local but is not factorial-paid.
  `local17-reverse.json` records the unmerged literal.

The earlier late-zero construction is not helped by repeating the
obvious smooth quartic operations in its mod-17 seed orbit. The auxiliary
`replay-mod17-orbit.py` checks that the smooth nodal special fiber has
group size 18 while the seeded subgroup has size 6. Clean affine
first-root residues 2, 13, 14 are outside that subgroup; all 18 computed
rational curve points (3 triples) also fail the mod-17 separation test.
For the finite smooth calculation, \(u=11/t,\ v=11y/t^2\) gives
\(v^2=(u-1)(u-6)^2\). The normalization parameter \(m=v/(u-6)\)
has \(u=1+m^2,\ v=m(m^2-5)\). A quadratic-graph section, intersected
at four nonsingular points with multiplicity, has norms giving
\(\prod_i (m_i-\sqrt{5})/(m_i+\sqrt{5})=1\): its section polynomial
has identical value at both preimages of the node, \(m=\pm\sqrt{5}\).
The signed double-anchor operations can therefore be checked by
\(q_{\mathrm{new}}=(q_{\mathrm{anchor}}^2 q_{\mathrm{other}})^{-1}\).
This is only a seed-choice diagnostic. It does not exclude every rational
point of the quartic or every rational six-body construction.

## Why the local selection gives exact order

Let \(D_i\) be the common reduced denominator of the \(i\)-th literal.
The independent graft replay clears the exact rooted equation at grade
\(n\) by \(D_i^n\); it does not divide by small primes in the coefficient
ring. Coefficient and order identities therefore specialize over any
ring inverting \(D_i\). Of the grade-13 defects, take the order-13 bush
and the root with two leaves and one order-10 bush. These give
\[
13\,\mathbf b^{\mathsf T}\mathbf c^{12}-1,\qquad
130\,\mathbf b^{\mathsf T}\bigl(\mathbf c^2\odot A\mathbf c^9\bigr)-1
\]
where vector powers and \(\odot\) are componentwise. Their reduced
denominators divide \(D_i^{13}\) and their integer numerators have a
Bézout combination 1. Thus both cannot vanish in a nonzero ring
inverting \(D_i\); at least one grade-13 equation fails. The independent
ring replay also reconstructs the grade-13 tall defect and gives the
exact integer gcd and Bézout chain for the four \(D_i\).

In a local ring, if none of the \(D_i\) is a unit, all four images
belong to the maximal ideal. Their integer Bézout combination equals
1032727449600, which is a unit because it divides the cube of the
unit \(12!\). This contradiction proves that at least one actual tableau
specializes directly over the given local ring. The same selection works
for any finite product of such local rings by componentwise construction.

## Direct coefficients in clean rings, and a Zariski cover in general

The four choices also give a direct tableau over any nonzero
**clean** commutative ring inverting \(12!\), meaning every element
is a sum of an idempotent and a unit. The denominator Bézout identity
gives \(1=\sum_i a_iD_i\). Write \(a_0D_0=e+u\) with \(e^2=e\)
and \(u\) a unit. On the factor \((1-e)R\), \(a_0D_0=u\) is a
unit, so use the first literal there. On \(eR\), the sum of the
remaining terms is \(1-a_0D_0=-u\), a unit. Rescale the remaining
coefficients to get another sum equal to one, and repeat. A zero
factor is omitted. Combining the finitely many factor tableaux
entry by entry proves exact order over the original ring.

Over any commutative ring with \(12!\) invertible, the four principal
opens on which the \(D_i\) are units cover the spectrum. In particular
the product of the four localizations of \(\mathbb Z[1/12!]\)
is a single finitely presented faithfully flat coefficient extension
with a width-17 tableau. It is already a Zariski cover and so does not
need separate Henselian sections. The chosen coefficients on different
opens need not agree on their overlaps. This does not give a tableau
over \(\mathbb Z[1/12!]\) itself. The uniform bound over arbitrary
admissible commutative rings remains **18**.

## Reproduction

Use Python 3.10+ with the standard library. Run from this directory with
a writable temporary directory of your choice.

~~~sh
T=$(mktemp -d)
python3 -B local-late-zero.py "$T/local13-23.json" --prime 13 23
cmp local13-23.json "$T/local13-23.json"
cmp local13-23-reverse.json "$T/local13-23-reverse.json"
python3 -B local17-seven-body.py "$T/local17.json"
cmp local17.json "$T/local17.json"
cmp local17-reverse.json "$T/local17-reverse.json"
for f in earlier-rational17 tableau17-late-zero local13-23 local17; do
  python3 -B verify-graft.py "$f.json" > "$T/$f-all-graft.txt"
  cmp "$f-all-graft.txt" "$T/$f-all-graft.txt"
  python3 -B verify-partitions.py "$f.json" > "$T/$f-all-partitions.txt"
  cmp "$f-all-partitions.txt" "$T/$f-all-partitions.txt"
done
python3 -B verify-portfolio.py "$T/ring-portfolio.json"
cmp ring-portfolio.json "$T/ring-portfolio.json"
python3 -B replay-mod17-orbit.py
sha256sum -c SHA256SUMS
~~~

The two verifiers generate rooted multisets by different algorithms:
a recursive minimum-child insertion versus independent size
partitions with combinations with replacement. The all-local
argument in this packet is a mathematical inference from exact literal
arithmetic. The two new literal evaluations are **not** represented
here as end-to-end kernel-checked Lean theorems.
