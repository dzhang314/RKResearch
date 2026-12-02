# Original real DIRK14 M6 (1,2): zero ordinary-head pools require the invariant fourth

**Exact scoped result.** Start from an original real ordinary
order-14 lower triangular RK tableau on 19 physical stages
with full \(E_{11}\), actual M6 double gain \(E_7\to E_8\),
and actual invariant core ranks \((k,z)=(1,2)\).
If every numerical pool of the actual \(bw\) row is zero,
then \(F_4=U_f\), \(f_5=3\), the actual reflected cubic \(d\)
is nonlocal (\(d\notin U_r\)), and some numerical \(q\)
pool is nonzero. In particular this excludes a genuine
escaping grade-four head \(H=w+u_H\in F_4\) at zero
ordinary-head pools, without any further assumption on
whether its high forward axis shares the reverse clock.
The invariant fourth itself, nonzero ordinary-head pools,
and other original rank regimes are **not** excluded.
The unrestricted real interval remains **19–21**.

## The original grade split

Use the [original full-eleven flags](../dirk14-width-nineteen-full-eleven-dispatch/README.md).
In particular \(f_3=1\), the true cap is
\(F_4\subset U_f+\mathbb R w\),
and \(F_5\subset U_f+wP_1(c)\), so \(f_5\le4\).
Here \(U_f\) is the largest actual clock-invariant
subspace of \(F_6\) and has dimension two.
For clarity strict growth at each of grades three,
four and five needed here does not use a saturation
assumption or any new property of \(b,d\).

Indeed if \(F_j=F_{j+1}=U\) for \(j=3\) or 4, the
actual clock and \(A\) both preserve \(U\), and \(b\)
annihilates \(U\). There are at least two distinct
nonzero numerical labels with nonzero ordinary pooled
mass: if there were at most one, the square of the hull
of that label and zero contradicts scalar integration
through degree four. At each such nonzero label the
unit cannot be matched by its full local restriction
of \(U\): clock invariance permits localization
inside \(U\), whose ordinary read is zero. Define a
label's first detection to be the first physical row
where the unit on its observed prefix can no longer
be matched by a localized \(U\) vector. Let \(a,t\)
be the first two distinct nonzero detected clocks.

For \(p=x(x-a)(x-t)\), the scalar \(p(c)\) on the
entire prefix through the second detection matches
some localized sum \(g\in U\). It is zero on the
three named clocks, and on every other observed
label one may use the available unit match times
\(p\) of that label. Causality gives \(A(p(c)-g)=0\)
on the same prefix. The genuine scalar discrepancy
\(A p(c)-(Ip)(c)\) is in \(F_4\subset U\) and
\(Ag\in U\). At each of the two detection positions
there is a functional on that label's observed raws
annihilating the local \(U\) and reading one on the
unit, so \(I p(a)=I p(t)=0\). The primitive also
vanishes at zero and its derivative \(p\) vanishes
at \(0,a,t\). A nonzero polynomial of degree four
cannot have those three distinct double roots.
Thus \(f_4\ge2\) and \(f_5\ge3\).

## Exact joins, with the invariant fourth kept open

| Original additional assumption | Exact disposition |
| --- | --- |
| Every numerical \(q\) pool zero | Excluded by the [original zero-numerical-pool dispatcher](../dirk14-m6-original-zero-numerical-pools-complete/README.md), including both fourth cases for \((1,2)\). |
| Some nonzero \(q\) pool and actual \(d\in U_r\) | Excluded by the [local-\(d\) zero ordinary-head proof](../dirk14-m6-one-two-zero-bw-local-d-exclusion/README.md), for both fifth ranks without a head premise. |
| \(f_5=4\) | Excluded by the [whole saturated zero ordinary-head proof](../dirk14-m6-one-two-zero-bw-saturated-complete/README.md). |
| \(f_5=3,\ F_4\not\subset U_f\) | The true cap gives a genuine \(H=w+u_H\in F_4\). The two preceding reductions pay nonzero \(q\) pools and nonlocal \(d\). The [shared high clock](../dirk14-m6-one-two-zero-bw-unsaturated-escaping-shared-high-core-complete/README.md) and the [distinct high clock](../dirk14-m6-one-two-zero-bw-unsaturated-escaping-distinct-high-core-shadow-exclusion/README.md) exclude both cases. |
| \(f_5=3,\ F_4\subset U_f\) | As \(f_4\ge2=\dim U_f\), this is exactly \(F_4=U_f\). **Open in this join.** No grade-four head-square moment or shared-clock conclusion transfers to it. |

These are alternatives at the original tableau.
In the escaping fourth the cubic is localized, since
\(h_0,Ch_0,H,CH\) would otherwise give rank four in
the true fifth; the complementary forward eigenaxis
therefore has one clock \(\sigma\), and the unique
reverse eigenaxis has a clock \(\theta\). The two
chronological parent theorems consequently exhaust
\(\sigma=\theta\) and \(\sigma\ne\theta\). The deletion
in the distinct-clock parent is of a subsequently
proved literal isolated column and is not a quotient
assumption in this dispatcher.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~

Both modes verify six canonical direct manifests.
They cold-replay the distinct-shadow endpoint, including
its fixed pivot arithmetic and the published shared-clock
arithmetic, against immutable dependencies. Python-flint
is needed for the older shared arithmetic. Use sibling
packet paths or set RK_M5_INPUT_ROOTS to the colon-separated
research roots. The original flag join and strict growth
are mathematical arguments; no Lean compilation is run.
