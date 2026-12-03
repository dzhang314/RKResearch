# Complete scoped real DIRK14 M6 (1,2) exclusion: live pools, nonlocal d, and an unsaturated escaping fourth

**Exact result.** No original real ordinary order-14
lower triangular Runge–Kutta tableau on 19 physical
stages has all of the following: full \(E_{11}\),
actual double gain \(E_7\to E_8\) (the \(M_6\) placement),
actual invariant-core ranks \((k,z)=(1,2)\), nonzero
numerical pools of the actual \(q\) and actual \(bw\),
actual nonlocal cubic adjoint \(d\notin U_r\), and
\(f_5=3\) with \(F_4\not\subset U_f\).
The entire stated chart is excluded; no physical row
deletion is assumed in its ingress. This is **not**
the original invariant \(F_4=U_f\) case or a local-\(d\)
exclusion, and does not change the real interval 19–21.

## Original-tableau dispatch

1. The [all-head-count identity](../dirk14-m6-one-two-live-bw-all-head-count-profiles/README.md)
   applies to the stated inputs without any assumed
   grade-five saturation. It gives the actual simple
   pooled hulls and fixes the number of formal sites.
   The [square of the true fourth head](../dirk14-m6-one-two-live-bw-nonlocal-unsaturated-escaping-square-support/README.md)
   then uses the genuine \(4+6\) mixed reads and
   \(4+4+j\le10\) square moments to force exactly
   three canceled roots and \(m=11\) or 12. It also
   pays \(F_5=\mathbb R v+XP_1\), where \(X\) is the
   actual fourth head and exactly one \(U_f\) direction
   is not available at grade five.
2. The [literal clean and two-cut proof](../dirk14-m6-one-two-live-bw-nonlocal-unsaturated-escaping-clean-two-cut/README.md)
   gives a clean actual row at proper \(\sigma\),
   another proper \(J\)-label at the headed nonclass
   reverse clock \(\theta\), and proper optional
   headless \(a\). It assigns an exterior head
   to \(\Omega\) when every actual \(d\)-live raw there
   is before the clean cut, and otherwise to \(\Xi\).
   The actual cut product forces \(3\le j=\deg\Omega\le7\).
   It does not count a straddler by its number of
   physical copies. A zero of \(R\) is allowed on
   either side and in the genuine local signed reads.
3. Exhaust the only counts:
   - \(j=6,7\): the [actual eighth-grade proof](../dirk14-m6-one-two-live-bw-nonlocal-unsaturated-escaping-high-cut-exclusion/README.md)
     earns an extra \(E_8\) vector on \(\theta\) by two genuine
     local reads, and uses its true earlier exterior pairings.
   - \(j=4\): [the four-earlier exclusion](../dirk14-m6-one-two-live-bw-nonlocal-unsaturated-escaping-four-earlier-exclusion/README.md)
     uses a genuinely grade-five zero-prefix test
     from the [one-debit prefix lemma](../dirk14-m6-one-two-live-bw-nonlocal-unsaturated-escaping-actual-low-prefix/README.md)
     and independent fixed interpolation rows.
   - \(j=5\): [the five-earlier exclusion](../dirk14-m6-one-two-live-bw-nonlocal-unsaturated-escaping-five-earlier-exclusion/README.md)
     uses the actual chronologically last earlier \(d\)
     carrier, not a chosen root detached from its row.
     Its two primitive advances are zero at earlier
     exterior carriers; no unpaid later \(\theta\)
     output zero is used.
   - \(j=3\): [the missing-clock restriction](../dirk14-m6-one-two-live-bw-nonlocal-unsaturated-escaping-three-earlier-shared-clean/README.md)
     first forces missing core at the clean clock with
     a zero actual fourth-head gauge on its earlier
     masks. The [last earlier mask proof](../dirk14-m6-one-two-live-bw-nonlocal-unsaturated-escaping-three-earlier-complete/README.md)
     exhausts the single and double mask counts by
     genuinely paid scalar reads. It deletes an original
     coordinate only under a proved literal invariant
     column with zero ordinary weight, invoking the
     independent unconditional width-19 floor.

Within original M6 (1,2), the ordinary-zero numerical
\(bw\) case and the live-\(bw\) saturated nonlocal
case were already separate results. After this join,
in the live numerical pool case the remaining
branches not dispatched here are \(d\notin U_r\)
with \(f_5=3, F_4=U_f\), and actual local \(d\in U_r\)
at either fifth rank (beyond their already guarded
eleven-head exits). No other M6 rank cell is decided
by this note.

## Replay

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~

The dispatcher pins and replays all nine direct
packets in dependency order with the selected exact
backend. Its receipt includes the separately checked
local and finite arithmetic, not a native proof of
the original tableau dispatch. Two drivers require
python-flint; the width-19 floor's canonical source
is verified by hash, with no new Lean build.
