# Sharp leading SDIRK stage count over paid fields

Over every field and every nonzero commutative semilocal ring in
which \(p!\) is a unit, there is a strict SDIRK tableau of diagonal
\(1\), exact ordinary rooted-tree order \(p\), and at most
\(p^2/8+O(p^{5/3})\) stages. The coefficient \(1/8\) is the sharp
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
