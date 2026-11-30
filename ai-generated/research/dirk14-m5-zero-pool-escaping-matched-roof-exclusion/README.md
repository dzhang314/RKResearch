# Original real DIRK14 M5: the escaping zero-pool matched roof is impossible

**Scope.** In the real order-14 ordinary DIRK width-19
original \(M_5\) full-\(E_{11}\) gain, assume
\((k,z)=(2,2)\), all numerical \(q\)-pools zero,
\(f_5=4,\ f_4=2,\ F_4\ne U_f\), and actual
\(M_4=U_r\). No such tableau exists.
The second forward core direction may overlap the head
at a fixed \(G\)-root; it need not give a literal
coordinate class or a separate ordinary-clean amplitude.
A fixed-grid escaping overlap with unmatched \(M_4\)
is not excluded. Invariant \(F_4\), nonzero pools, and
the unrestricted real stage bound are also outside scope.

## 1. A causal dual trace quotient, not a claim of literal classes

By the
[original dispatcher](../dirk14-width-nineteen-full-eleven-dispatch/README.md),
the numerical clock closure \(D_\infty=\operatorname{Ann}U_r\)
is 17-dimensional, clock-local, and its local trace is
spanned by unit, \(w\) and \(U_f\) on every numeric block.
It is not assumed to be an algebra.
Choose in chronological forward order the earliest
independent evaluation functionals on this trace, separately
within their numeric blocks. Each raw evaluation is a
linear combination of the retained evaluations at the
same clock already seen by that physical row. Let \(R\)
extract the retained physical evaluations, and
\(E_f:\mathbb R^{17}\to D_\infty\subset\mathbb R^{19}\)
be unique reconstruction. Then \(R E_f=I\), both
maps commute with the indicated clocks, and the retained
\(RAE_f\) is lower triangular. A reconstructed input
at a raw forward row uses no later retained coordinate,
and the forward receiver only reads raw inputs at or
before its own index.

In actual reverse indices take
\(\pi=E_f^{\mathsf T}\), \(E=R^{\mathsf T}\) with
the necessary index reversals. Thus \(\pi E=I\),
\(\ker\pi=U_r\), and \(N'=\pi N E\) is lower triangular
in reverse order. Set \(Q=I-E\pi\); it is clock-local
with image \(U_r\). This argument does not identify
any of the basis functionals or their duals with
fictitious pointwise head amplitudes.

The literal terminal is an independent retained
evaluation, since the true \(e_s\in E_7\subset D_\infty\)
has that final evaluation one and every other raw
evaluation zero. Therefore \(E_f\) lifts the retained
terminal unit to that literal \(e_s\). As \(Ae_s=0\),
the first row of \(N'\) is zero. Also the first signed
entry of \(W=\pi q\) is zero by \(q\in M_5\)
and \(e_s\in E_7\). The first terminal ordinary
entry of \(\beta=\pi b\) is exactly \(b_s\ne0\).

## 2. Actual endpoint guards on the ordinary source

The
[seven-head zero-pool theorem](../dirk14-m5-two-two-zero-pool-unsaturated-exclusion/README.md),
§1 (before the unsaturated specialization), gives
\(S=0,\ e_s=G(c)+u_s,\ u_s\in U_f\), the ordinary
numerical positive Lobatto pools, and \(b u\in U_r\)
for all \(u\in U_f\). At any off-grid nonterminal clock
the whole local indicator is in \(U_f\), by localization
of the terminal equation. Therefore \(\beta\) is
literally zero at off-grid blocks: for every such
grid trace vector the ordinary read is its pairing
with \(b\) times the true indicator, in \(U_r\).
Similarly the full **preterminal** clock-1 indicator
is \(1_{c=1}-e_s\in U_f\), so the only retained weighted
inverse-zero entry is the literal reverse origin.
This step includes actual repeated forward clock 1.

We also have \(bw\in U_r\) in the matched escaping case.
Indeed the lower ingress in §1 of the
[escaping disjoint proof](../dirk14-m5-two-two-zero-pool-escaping-disjoint-exclusion/README.md),
before its disjointness isolation, produces the
genuine \(F_4\) vector \(v=w+u\), \(u\in U_f\),
after nonzero normalization of \(Ah\).
Thus \(bv\in M_4=U_r\) and \(bu\in U_r\).
At forward clock zero the actual local normalized
ordinary read annihilates both \(w,U_f\), and equals
1 on the unit. The literal first forward evaluation
has those identical values, since every genuine
forward defect at the marked initial zero row vanishes.
The two reads agree on the whole clock-zero trace.
Hence the positive ordinary clock-zero pool is
concentrated solely at that retained first forward
evaluation, i.e. \(y=1\) is the last reverse row.
This uses matched \(M_4\) to keep the origin read,
not any pointwise sign or a chosen clean raw copy.

At each proper grid clock the true \(\beta\) block
has at least one nonzero entry; otherwise its pairing
with the local unit, the known positive ordinary pool,
would be zero. In the actual retained reverse order
choose the **earliest nonzero \(\beta\) coordinate**
\(i\) in each proper block. An invertible lower
triangular same-clock shear \(S\) leaves all other
clocks and that coordinate fixed and acts on each
later same-clock coordinate \(j\) by
\[
                      x_j\longmapsto x_j-(\beta_j/\beta_i)x_i .
\]
It is invertible by adding those same multiples back.
Every scalar-source block now has exactly one
ordinary-active coordinate. No observation has been
moved to an earlier row. Replace
\(\pi,E,N',\beta,W\) by
\(S\pi,E S^{-1},S N'S^{-1},S\beta,S W\),
respectively. \(Q=I-E\pi\) remains the same raw
operator; causality and all clock-product identities
persist. In particular the endpoints are unchanged.
The new proper active values need only be nonzero,
not positive as individual coordinates.

## 3. The real canonical gates apply to this quotient

The actual matched \(M_4\) and genuine flags give
the same projected identities (1) in the
[complete off-grid paper](../dirk14-m5-offgrid-overlap-complete/README.md):
\(\pi N U_r\) has rank at most one, since
\(Nd\in U_r\) for the actual \(d\ne0\);
the scalar grades up to six project as stated there,
and \(N'W\in WP_2\).
Conjugation by \(S\) commutes with the numerical
clock and preserves these grades literally.
Nothing in those identities requires \(D_\infty\)
to be a coordinate algebra.

In the new actual retained reverse chronology
let \(y_1,\ldots,y_6\) be its sole proper weighted
coordinates. They are distinct proper fixed
Lobatto labels. If \(W\) were zero at a proper
weighted row numbered \(i\le5\), take the anchored
prefix polynomial \(p=y\prod_{j\le i}(y-y_j)\)
of degree \(i+1\le6\). Its raw retained ordinary
vector is zero through that row; both the
projected pure error and the discarded correction
on that row vanish because they are in \(W\)
times the stated true caps. This contradicts
the fixed nonzero \(Jp(y_i)\) and its nonzero
ordinary coefficient. Thus the first five proper
ordinary coordinates all have \(W\ne0\).

This pays all interfaces of §§2–3 of the complete
off-grid paper, whose virtual half-clock normalization
and head test do not use the number, values,
or locations of other \(W\)-live physical rows.
These canonical gates therefore contradict this
matched escaping chart, irrespective of whether
its overlap is at a fixed or off-grid label.

As a consequence, a remaining escaping fixed-grid
candidate must have \(M_4\ne U_r\) and node-local
actual \(d\): if \(d,Yd\) were independent, both
would lie in actual \(M_4\) and \(U_r\) and would
fill both dimension-two spaces. This consequence
does not infer the converse (a node-local \(d\)
need not make the roof unmatched in general).

## 4. Reproduce

```sh
bash replay.sh
lean -j1 M5EscapingMatchedRoof.lean
sha256sum -c SHA256SUMS
```

The replay verifies the direct pins and repeats the
canonical fixed arithmetic from the complete packet.
The additional independent rational replay checks the
same-clock reverse shear, inverse, clock commutation
and preservation of causal triangular matrices. It
does not claim that arbitrary traces are monotone or
literal classes. The module checks the basic shear
identities without Mathlib; the greedy trace,
actual grades and physical endpoint guards above
are mathematical.
