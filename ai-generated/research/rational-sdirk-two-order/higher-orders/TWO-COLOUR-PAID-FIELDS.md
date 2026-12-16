# Sharp leading SDIRK stage count over paid fields

Over every field and every nonzero commutative semilocal ring in
which \(p!\) is a unit, there is a strict SDIRK tableau of diagonal
\(1\), exact ordinary rooted-tree order \(p\), and at most
\(p^2/8+\sqrt{2/3}\,p^{3/2}+O(p\log p)\) stages. The coefficient \(1/8\) is the sharp
leading term by the word lower bound. This is a written construction,
not a Lean extension or the \(p^{3/2}/3\) correction in the original
schedule. There is no extra field-size condition, even for prime
fields of size \(p+1\).

**Fixed-depth theorem.** Assume \(p!\) is a unit and write
\(N=\lfloor(p-1)/2\rfloor\). For \(L\ge10\) with \(N\ge2L^2+L-1\), if
every finite residue field has size \(>p+5L^2\), there is such an exact
order-\(p\) tableau of width \(p^2/8+O(p^2/L+pL+L^4)\). For a field
apply the size condition to the field itself. All constants here
are absolute.

## Actual head schedule

Use the [protected early block and mixed decoders](HEAD-PREPARATION-AND-FRONTIER.md) of the [written diagonal-one extra-clock proof](FAMILIES-AND-COUNTS.md#one-extra-clock-improves-the-paid-field-size-cutoff). The ordinary-order mechanism is unchanged. At target \(2n+1\) there are \(n\) designated slots, three spare unsampled slots, and \(n-1\) fixed tail pivots. The base decoder through \(n+1\) needs two pure old samples; the deeper decoder through \(n+L+1\) needs \(2L+2\). Their old order is \(2n-1\), so both are literally the original moment-and-evaluation solves. Use the same depth \(L\) throughout; there are no upgrades.

Start at \(n_0=2L^2\). The bootstrap lift at \(n_0-1\) uses \(q=a=n_0-1\) and \(n_0+1\) free rows: two pure through \(n_0\), then two through \(n_0+1\), in disjoint pairs. The latter pair pays the base decoder at \(n_0\). At \(n_0\) make the original one-time preparation for depth \(L\): \(2k\) fresh rows pure through \(n_0+k\) for \(2\le k\le L+1\), in chronological batches, hence \(L^2+3L\) preparations. This supplies the deeper decoder; no preparation or bootstrap label is copied.

At each birth \(n\ge n_0\), produce \(C_n=\lceil n/(L-1)\rceil\) **copy-only** marks and \(H=2L+4\) **sample-only** marks, all pure through \(n+L+2\). At \(n_0\) these fit after the preparations since \(C_{n_0}=2L+3\) and \(L^2+7L+7\le2L^2\). In every later lift take the two base and \(2L+2\) deep samples from disjoint subsets of the preceding sample-only marks. Every actual sample is used in at most one mixed determinant and all samples of each determinant have the same birth. No sample-only or auxiliary label is copied, and a copy-only label never pays a mixed determinant.

Use no copies up to \(n_*-1\), where \(n_*=n_0+L-1\). At each \(n\ge n_*\) copy
\[
                     t_n=n-C_n-H
\]
of the newest copy-only labels from the last \(L-1\) cohorts, then assign all fresh slots as above. The reserve is at least \((L-1)(n-L+1)/(L-1)=n-L+1\ge t_n\), and \(t_n\ge n(1-1/(L-1))-2L-5>0\). Every selected label was born at \(m\) with \(n-m\le L-1\), so its true purity through \(m+L+2\) suffices for size \(n+2\). Use literal copies without earlier taps, then fold them exactly as in the written construction. The old rows and each actual sample retain their required profile.

Number copy-only labels by chronological birth and write \(g_n=\sum_{m=n_0}^{n-1}C_m\). The selected earlier labels are exactly the integer interval \([g_n-t_n,g_n)\). Its left endpoint is nondecreasing since \(t_{n+1}-t_n=1-(C_{n+1}-C_n)\le1\le C_n\). Therefore a copy cannot re-enter after being skipped or dropped. A label born in warmup that is ever copied must already be present at \(n_*\); a later-born label present at a future steady lift is present at every intervening steady lift since its birth.

## Clock coefficient bound

Take the same full-degree gate product as in the extra-clock proof: distinct used clock-pair factors once, and the scheduled mixed determinants. The sample-pair denominators use only same-birth pairs already paid by the corresponding scalar quadrature. No sample-to-copy difference is needed in a mixed inverse: after dividing by the monic sample hull, the moment solve uses a polynomial quotient. In the lexicographic order put **all copy-only variables before all remaining variables**; within the copy class put younger births first, breaking ties chronologically. A mixed determinant still leads with its simultaneous separate-degree cap at each sample, the signed paid Hilbert determinant. It charges at most \(N-1\) per sample, since for old order \(2m-1\) any nonempty bank has \(d\ge m+1\). There are at most \(N\) nested fixed pins. The variable-pair leading exponent goes to the copy class first.

* A non-copy variable is never copied and has its own birth only for variable-pair factors. In the steady range there are \(H+3=2L+7\) non-copy births, so it pays at most \(2N+2L+5\) after pins and its possible single sample use. Bootstrap and warmup have at most \(n_0+L\) such same-birth charges and hence at most \(2N+2L^2+L-1\) total. Ordinary initial and terminal one-order lifts have no pins, samples or copies, so keep their cap \(p\).
* A copy-only variable born at steady \(n\) meets any older copy-class neighbour already at birth, by the interval argument. At birth, its charge from older/same-birth copies and the non-copy variables is at most \(t_n+C_n-1+H+3=n+2\). Its later visits, at most \(L-1\), charge only non-copy births: younger copy variables pay their own mutual factors. The total with pins is at most \(2N+2+(L-1)(2L+7)\).
* For a warmup copy-only variable, charge its entire birth by \(n_0+L\). Any older copy neighbour met later is already present at the first steady lift, adding at most \(t_{n_*}\le n_*\). Later non-copy neighbours add at most \((L-1)(2L+7)\), as above. Including pins this is at most \(N+6L^2+7L-8\le 2N+4L^2+7L\).

Thus every separate exponent of the full-total-degree leading monomial is at most \(2N+4L^2+7L\). Since \(L\ge10\), the hypothesis \(|K|>p+5L^2\) supplies the needed grids. A unit point exists by the existing coefficient-grid argument. The free top scalar moment then avoids at most \(p+2\) values for unit weights and terminal exactness, as before. Over semilocal rings the same clock and moment values are chosen in each residue field and lifted by CRT before the paid solves. No inequality, positivity or global field ordering is used in the tableau identities.

## Stage count and scope

A steady lift uses at most \(2n+2-t_n=n+C_n+H+2\) new physical rows. The initial one-order run and bootstrap together use at most \(2n_0^2\); the \(L-1\) full warmup lifts add at most \((L-1)(2n_0+L)\); a final even lift adds at most \(p+1\). Hence one explicit bound is
\[
 s\le (1+1/(L-1))\,N(N+1)/2 +(2L+7)N
       +2n_0^2+(L-1)(2n_0+L)+p+1.
\]
## Removing the field-size condition

Take \(p\ge1728\), \(L=\lfloor p^{1/3}\rfloor\), and \(r=p-6L^2\).
Then \(L\ge12\), \(r\ge6L^2\), and
\(\lfloor(r-1)/2\rfloor\ge2L^2+L-1\). Every finite residue field
of the chosen ring has size at least \(p+1>r+5L^2\); indeed its
characteristic exceeds \(p\). Apply the fixed-depth theorem at order
\(r\), retaining diagonal one.

Since \(p-r\) is even, apply \(3L^2\) [selective Newton lifts](../selective-pins/README.md#the-two-order-construction-and-count)
to this actual old tableau. Each needs only old ordinary order
\(t-2\) and the common diagonal, not any high marks or a prescribed
old head. The unsplit lift adds \(t+1\le p+1\) stages and uses only
units guaranteed by \(p!\); its next bush fails, including in the
terminal lift at \(t=p\). This adds \(O(pL^2)\) stages without
altering any old row. With the chosen \(L\) the combined remainder
is \(O(p^{5/3})\). The fixed range \(p<1728\) uses the same selective
lift from the order-one/two seeds and fits in the absolute constant.

The old gate-product obstruction relies on many sampled **copies**,
which are absent in the new schedule. The [integer sanity runner](replay-two-colour-paid-fields-count.py)
checks 26,425 reserve, no-reentry and collision-budget instances.
It does not compute tableaux or replace the symbolic proof.

## Tapered depth improves the remainder

The fixed-depth construction above is a simpler alternative with
\(O(p^{5/3})\) remainder. To get \(O(p^{3/2})\), keep the same two
classes of marks but reduce the preparation depth near the last
odd lift. The local gate budget then fits in every paid residue
field.

### Actual varying depth and no-reentry

For \(p\ge5400\), put \(n_0=1600\), \(n_*=1609\), \(N=\lfloor(p-1600)/2\rfloor\), and at \(n_0\le n\le N\) set
\[
 M_n=\min(n,p-2n),\qquad L_n=\left\lfloor\sqrt{M_n/16}\right\rfloor,\qquad
 C_n=\left\lceil n/(L_n-2)\right\rceil,\quad H_n=2L_n+4 .
\]
Always \(L_n\ge10\), with \(L_n=10\) during the warmup \(n<n_*\). The function \(M_n\) is 2-Lipschitz, so \(|m-n|\le L_n\) implies \(L_n-1\le L_m\le L_n+1\): use \(16L_n^2\le M_n<16(L_n+1)^2\) and change it by at most \(2L_n\). In particular consecutive depths differ by at most one, so \(n-L_n+1\) is nondecreasing. At \(n_*=1609\) it equals \(1600\); all steady reserve cohorts therefore exist.

Use the same protected head and extra-clock quadrature as in the fixed-depth proof. The base bank needs two real samples through \(n+1\). The deep bank needs \(2L_n+2\) through \(n+L_n+1\). The two classes remain disjoint: \(C_n\) copy-only and \(H_n\) sample-only marks, all actually pure through \(n+L_n+2\). If depth is unchanged or decreases, the old marks of birth \(n-1\) pay the base and deep banks disjointly. On an increase, the same old marks pay the base and the intermediate \(2L_n\) samples through \(n+L_n\); \(P_n=2(L_n+1)\) fresh preparatory rows then pay the deeper bank. In every other step put \(P_n=0\) for the copy budget. The distinct bootstrap sample pairs are unchanged at \(n_0-1\); at \(n_0\) the one-time 130 preparations plus \(C_{n_0}+H_{n_0}=224\) fit with no copies. All mixed banks use one birth each, sample labels at most once; never a copy.

In the steady range copy the newest \(t_n=n-C_n-H_n-P_n\) labels among the last \(L_n-1\) copy cohorts. Their capacity is at least \(n-L_n+1\): for each of those earlier births \(m\), \(L_m\le L_n+1\), hence \(C_m\ge(n-L_n+1)/(L_n-1)\). Also \(t_n>0\) since \(C_n\le n/8+1\), \(H_n+P_n\le4L_n+6\), and \(n\ge16L_n^2\). Eligibility is literal because \(n-m\le L_n-1\le L_m\). Copies occupy the first head slots and fold without introducing taps. As before the selected indices are \([g_n-t_n,g_n)\), where \(g_n=\sum_{m=n_0}^{n-1}C_m\). Its left endpoint is nondecreasing:
\[
 t_{n+1}-t_n\le C_n+3+P_n-C_{n+1}\le C_n.
\]
Here \(H_n-H_{n+1}\le2\), and \(C_{n+1}\ge16L_{n+1}\ge16(L_n-1)>3+P_n\). Thus the only possible active ages after birth are a single interval, with upper endpoint at most the birth depth \(L_n\) past that birth. If a warmup label is ever copied, it is already present at \(n_*\).

### Local pins replace the global \(N\) charge

Use the copy-first full-degree monomial and the same single gate product as in the fixed-depth proof. For a steady copy-only birth \(n\), all its older copy neighbours already meet it at birth, so its total birth charge with non-copy neighbours is at most \(t_n+C_n-1+H_n+P_n+3=n+2\). A later visit meets at most \(4(L_n+1)+9=4L_n+13\) non-copy births. There are at most \(L_n\) later visits. The nested fixed-pin sets it ever meets have union of size at most \(n+L_n\), not \(N\). The resulting exponent is at most
\[
                   2n+4L_n^2+14L_n+2\le2n+6L_n^2\le p .
\]
At a steady non-copy birth \(n\), the pins cost at most \(n-1\), same-birth non-copy pairs at most \(4L_n+8\), and a single mixed sample at most \(n\). Indeed it is sampled either in a fresh bank with old order \(2n-1\) or immediately next with old order \(2n+1\), and either bank is nonempty only at the corresponding paid depth. Thus this exponent is at most \(2n+4L_n+7\le p\).

The numerical warmup caps are absolute. A warmup copy label pays at most \(1610\) pairs at birth, \(1609\) older copy neighbours at the first steady lift, \(1618\) nested pins and \(10\cdot53\) later non-copy neighbours, for \(5367\) total. A warmup non-copy label pays at most \(3n+1\le4825\); a bootstrap one at most 4798. Initial and optional even one-order lifts have no mixed samples, reuse or pins and keep their target-sized exponent cap. Therefore every exponent is at most \(p\), and every paid residue field has size at least \(p+1\) if finite.

Use the full-degree coefficient grid and CRT as before. The exact written seed finishes at \(r=2N+1\) for odd \(p\), or \(r=2N+2\) via the original final even one-order lift for even \(p\). Since \(r\le p-1598\), the independent weight/top-moment choice forbids at most \(r+2<p+1\) values. The same-parity gap is 1598 or 1600; the proved selective two-order lift then reaches \(p\) in at most 800 steps and fails the terminal next bush. The finite earlier range uses that same lift from the order-one/two seeds.

### Width

Each steady lift uses \(n+C_n+H_n+P_n+2\) new physical rows.
Let \(\varepsilon=1\) if \(p\) is even and \(0\) otherwise, and
\(k=(p-r)/2\). The exact scheduled width (counting stages without
any further deletions) is
\[
 \begin{aligned}
 s={}&2n_0^2-n_0-3+9(2n_0+10)\\
    &+\sum_{n=n_*}^{N}(n+C_n+H_n+P_n+2)
     +\varepsilon(2N+3)+k(r+k+2).
 \end{aligned}
\]
The first line counts the one-order prefix, bootstrap and warmup;
the last term sums the \(k\) selective lifts. Those end steps cost
\(O(p)\). Since \(L_n-2\ge\sqrt{M_n}/8\),
\[
 \sum_{n=n_*}^{N} C_n
 \le \sum_{n=n_*}^{N}\left(1+\frac{8n}{\sqrt{M_n}}\right)
 \le O(p^{3/2})
\]
by bounding \(1/\sqrt{M_n}\) by \(1/\sqrt n+1/\sqrt{p-2n}\) and summing \(j^{-1/2}\). The sum of \(H_n+P_n+2\) is also \(O(p^{3/2})\) since \(L_n\le\sqrt p/4\). Finally \(\sum_{n\le N} n\le p^2/8+O(p)\). All constants are absolute.

The [integer sanity](replay-two-colour-tapered-count.py) only checks the displayed integer schedule and collision bounds (120,020 indices). The operator, decoder, fold and next-bush arguments are the original written ones and the independently audited selective lift, not a newly formalized tableau replay.

## Unimodal taper: an explicit second coefficient

A copy's future preparation load counts depth increases, not all
its visits. Using that distinction strengthens the previous
\(O(p^{3/2})\) result without changing the solved rows or requiring
a larger residue field.

For \(p\ge1600\) set \(n_0=392,\ n_*=401,\ N=\lfloor(p-392)/2\rfloor\), and retain the exact layout but use
\[
 M_n=\min(n,p-2n),\quad L_n=\lfloor\sqrt{M_n/2}\rfloor-4,\quad
 C_n=\lceil n/(L_n-2)\rceil,\quad H_n=2L_n+4.
\]
Again \(L_n\ge10\), with \(L_n=10\) through warmup. At \(n_0\) the 130 preparations and \(C_{n_0}+H_{n_0}=49+24\) marks fit. The depth is unimodal, and \(|m-n|\le L_n\) yields \(L_n-1\le L_m\le L_n+1\) from the 2-Lipschitz bound on \(M\): change \(2(L_n+4)^2\le M_n<2(L_n+5)^2\) in either direction by at most \(2L_n\). The same reserves, eligibility, and pairwise disjoint actual base/intermediate/deep banks follow. Reserve indices exist since \(n-L_n+1\) is nondecreasing and starts at 392 at \(n_*\). Positivity of \(t_n=n-C_n-H_n-P_n\) follows as before from \(C_n\le n/8+1\) and \(n\ge2(L_n+4)^2\). The newest-copy interval has nondecreasing lower endpoint: \(P_n\le2(L_n+1)\), while \(C_{n+1}\ge2(L_{n+1}+4)^2/(L_{n+1}-2)\ge2L_{n+1}+20>3+P_n\).

During any future lifetime of a copy born at \(n\), the depth can increase at most once: the upward portion is nondecreasing from \(L_n\) and cannot exceed \(L_n+1\), and the downward portion has no increases at all. Thus total future preparation births are at most \(2(L_n+2)\), not one charge at every visit. The steady copy's exponent is at most
\[
 (n+2)+(n+L_n)+L_n(2L_n+9)+2(L_n+2)
 =2n+2L_n^2+12L_n+6\le 2n+M_n\le p.
\]
The non-copy exponent stays at most \(2n+4L_n+7\). Warmup copy cap \(402+401+410+10\cdot29+24=1527\), warmup non-copy cap 1201, and bootstrap non-copy cap 1174 are below \(p\). The seed order is \(r=2N+1\) for odd \(p\) and \(2N+2\) for even \(p\); its ordinary top moment has fewer than \(p+1\) exclusions. The same-parity gap is 392 or 390 and costs at most 196 selective lifts. For smaller \(p\) use the old selective fallback, an absolute finite range.

### Exact width and asymptotic coefficient

The exact scheduled stage count for \(p\ge1600\), without additional
pruning, is
\[
 s=314079+\sum_{n=401}^{N}(n+C_n+H_n+P_n+2)+196p-38024.
\]
The fixed first term counts the order-two seed, one-order prefix,
bootstrap and warmup. The last term counts the optional even
one-order lift and the selective completion: \(k(r+k+2)\) with
\(k=(p-r)/2\), plus \(2N+3\) in even parity. In the steady sum use
\(P_n=2(L_n+1)\) on a depth increase and zero otherwise.

The sum of \(P_n\) is \(O(p)\), since the increasing half has each new depth once and \(L_n=O(\sqrt p)\). Also
\[
 C_n=\sqrt2\,n/\sqrt{M_n}+O(n/M_n+1),\qquad H_n=\sqrt{2M_n}+O(1).
\]
The first remainder sums to \(O(p\log p)\). Split at \(n=p/3\); on the latter interval substitute \(u=p-2n\), summed in one parity. The elementary integral estimates (the missing end interval has fixed length) give
\[
 \sum n/\sqrt{M_n}=\frac{2}{3\sqrt3}p^{3/2}+O(p),\qquad
 \sum\sqrt{M_n}=\frac{1}{3\sqrt3}p^{3/2}+O(\sqrt p).
\]
Taking both \(\sqrt2\) factors yields \(\sqrt{2/3}\,p^{3/2}\). The fixed prefix and \(O(p)\) final lifts, and \(\sum n=p^2/8+O(p)\), give the stated bound.

The [integer sanity replay](replay-two-colour-unimodal-count.py) checks 124,329 integer schedule indices; it neither tests tableaux nor replaces the existing proof of the paid solves.

## Transfer to further coefficient rings

The same written bound and exact diagonal-one order apply to a
nonzero commutative ring \(R\) with \(p!\) invertible in any of these
cases:

- \(R\) has positive characteristic.
- \(R\) has characteristic zero and only finitely many rational
  primes are nonunits in \(R\).
- \(R/J(R)\) is absolutely flat, where \(J(R)\) is the Jacobson
  radical. This includes zero-dimensional rings and arbitrary
  products of local rings.

**The fixed choices and unit tests.** For a given \(p\) the schedule,
the label reused at each copy, the sample and pivot rows, and the
finishing lifts depend only on \(p\), not on the residue field.
Choose the new clock variables and the free moments. The prescribed
clock differences, mixed Gram determinants, and required cardinal
weight numerators are a finite list of polynomial unit tests over
\(\mathbb Z[1/p!]\); any already paid denominators can be cleared.
All remaining coefficients come from the stated paid solves and
folds, with no polynomial equality left to lift. Include the
terminal polynomial \((p+1)\mu_p-1\), the cleared next-bush defect:
it is \(-1\) when \(p+1\) vanishes in a residue field and is avoided
by the free moment otherwise. The order-one and order-two seeds
have respective unit defects \(1\) and \(1/2\). Thus a field-valued
choice making the product \(G\) of these tests nonzero exists in
every residue field, and a choice making \(G\) a unit gives the
same exact-order proof over the ring.

In positive characteristic \(m\), every prime divisor of \(m\) is
greater than \(p\): an invertible prime \(q\mid m\) would annihilate
the nonzero element \((m/q)1_R\). Construct over the finite
semilocal prime subring \(\mathbb Z/m\) and base-change. In the
second case construct over the semilocal localization of
\(\mathbb Z\) inverting all primes that are units in \(R\).
Both ring maps preserve the unit next-bush defect.

For the third case put \(S=R/J(R)\). For each maximal ideal of
\(S\) lift a suitable residue-field tuple to \(S\) and call its
gate product \(f\). Absolute flatness gives \(f=f^2g\), so
\(e=fg\) is idempotent and \(f\) is a unit on \(eS\). The resulting
idempotents generate the unit ideal, since no maximal ideal
contains them all. Choose finitely many, and replace them by the
orthogonal \(d_j=e_j\prod_{i<j}(1-e_i)\), which sum to \(1\).
Patch their tuples using these \(d_j\); polynomial evaluation
agrees on each summand with its chosen tuple, so \(G\) is a unit
in \(S\). Lift the patched coordinates arbitrarily to \(R\).
The gate product then is a unit in \(R\) by the definition of
\(J(R)\). No idempotent has to lift.

This does not extend the stated subleading coefficient over
\(\mathbb Z[1/p!]\) or arbitrary characteristic-zero rings. The
[separated-head construction](../universal-separated-head/README.md#vary-the-depth-and-refresh-only-at-expiry)
separately gives \(p^2/8+(2\sqrt2/3)p^{3/2}+O(p)\) stages over every paid ring.

The [literal order-four selective ladder](../selective-pins/README.md#local-versus-global-units-at-order-four)
gives a small example in which all residue choices exist but no
global choice on that grid satisfies the two required pin units.
