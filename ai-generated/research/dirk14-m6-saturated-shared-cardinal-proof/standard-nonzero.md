# A new branch: the standard distribution with nonzero coupling, at saturation

**Theorem.** In the original real 20-stage order-fourteen M6 case with ranks
\((13,15,17,18,19,20)\), one invariant reverse direction, nonzero numerical
pools of the escaping signed head, visible reflected cubic, full fourth
inclusion, genuine nonzero fourth profile, actual grade-eight model origin,
and \(z=\dim U_f=3\), the **standard weighted distribution with
\(T(\tau)\ne0\)** is impossible. This extends the earlier saturated hard
exclusion; it is not a general 20-stage obstruction.

We use (1)–(3) and the filtered-space inputs of proof.md, which also hold
in this chart. What changes is which physical coordinates precede the
clean stage at \(r\). Rather than treating unweighted stages as a single
ordinary stage, we retain the one functional on those stages which does
not vanish in the quotient by the invariant space.

## Physical coordinates, before taking any quotient

Let \(p\coloneqq P(\tau)\ne0\) denote the exceptional quartic value.
At \(\tau\) there are two weighted stages \(O,Q\) with values \(0,p\)
of \(\mathbf f\). Both follow the clean stage at \(r\). The unweighted
stages there form a set \(Z\). If \(\mathbf w\) spans the reverse core,
\(w_O w_Q\ne0\), \(\mathbf w|_Z\ne0\), and every stage of \(Z\) at which
\(w_i\ne0\) precedes \(r\). The part of \(U_f\) at \(\tau\) consists of
vectors supported on \(Z\) annihilated by \(\mathbf w^\top\).
These facts are the existing standard chronology, not assumptions on
the order of the abscissae.

There are three distinct weighted stages outside this exceptional fibre:
the clean origin, the proper clean at \(r\), and the literal terminal.
They have zero signed head. At least eleven other distinct off-core
abscissae carry nonzero signed pools, each requiring its own physical
coordinate, whether ordinarily weighted or not. No invariant dimension
is counted on any such row. Indeed each localized
\(\mathbf u\in U_f\subset F_4\) has zero ordinary product, and
\(\mathbf d\odot\mathbf u\in M_7^0=U_r+\mathbf q\mathcal P_4(C)\)
is localized. Its polynomial coefficient vanishes at more than four
other live abscissae, hence is zero. Off \(\tau\), \(\mathbf d\) is a
nonzero multiple of \(\mathbf q\), so \(u_i=0\) on these signed rows.
The localized components exhaust \(U_f\) by invariance under \(C\).

Write \(z_\tau\) for the dimension of \(U_f\) at \(\tau\). The exceptional
fibre costs exactly \(2+(1+z_\tau)\) coordinates: two weighted and
\(|Z|=1+z_\tau\) unweighted. The other invariant dimensions need at least
\(3-z_\tau\) separate off-core coordinates by the support argument. Thus
\[
 20\ \ge\ 3+11+[2+(1+z_\tau)]+(3-z_\tau)=20.
 \tag{9}
\]
Equality forces eleven distinct off-core signed rows and gives coordinate
axes on every remaining off-core row. No assumption about their order is
needed. The origin precedes \(r\) by the nonzero clean cardinal integral.

## What the initial segment retains

Restrict to the physical stages up to and including \(r\). Quotient this
coordinate space by the restrictions of \(U_f\). This quotient is only
for linear relations and diagonal multiplication: we **never** apply
\(A\) to a quotient class. At \(Z\) the quotient coordinate is precisely
\(\sum_{i\in Z} w_i v_i\); omitting later rows does not change its value
since every such \(w_i\) is zero. The kernel on the restricted set is
exactly the restriction of the full kernel by extending with zeros.
The images of \(\mathbf1,\mathbf f\) at this coordinate are
\[
 \xi\coloneqq\sum_{i\in Z}w_i=-w_O-w_Q,\qquad
 \eta\coloneqq\sum_{i\in Z}w_i f_i=-p w_Q\ne0,\qquad
 p\xi-\eta=-p w_O\ne0 .
 \tag{10}
\]
In particular \(\xi=0\) is allowed. If \(n\) signed rows precede \(r\),
the quotient has \(n+3\) coordinates: those \(n\), the two cleans,
and this one linear functional. The diagonal operator \(C\) acts on
the latter by \(\tau\). This includes every physical earlier unweighted
row, even when its coefficient in the functional is zero.

The grade-five span is proper even in this quotient: the nonzero row
in the grade-five argument of proof.md annihilates all \(U_f\) traces.
Also \(n\le7\), since the actual column \(A\mathbf e_r\) is zero on
every earlier signed row, so their abscissae are roots of
\(G+PB_r\), a polynomial of degree at most seven nonzero at each root
of \(P\) by (3).

Suppose \(n\le4\). Let \(V\) be the span in the quotient of the six
vectors \(\mathbf1,C\mathbf1,\ldots,C^4\mathbf1,\mathbf f\).
If independent, \(V+CV\) lies in the proper grade-five span inside a
space of dimension at most seven. Hence \(V=V+CV\). But then spectral
projections of \(C\), given by polynomial interpolation at the distinct
abscissae, put every coordinate into \(V\): the unit covers singletons,
the pair \(\mathbf1,\mathbf f\) separates a signed row at zero or \(r\)
from the clean row since \(P(0)P(r)\ne0\), and \(\eta\ne0\) covers the
exceptional coordinate even when \(\xi=0\). This contradicts properness.

Consequently some \(R\) of degree at most four and constant \(L\), not
both zero, satisfy \(R(C)\mathbf1-L\mathbf f=0\) in the quotient.
Here \(R\ne0\) by \(\eta\ne0\), and \(R(0)=R(r)=0\). Add an actual
\(\mathbf u\in U_f\) to make this vector vanish on the entire segment.
Multiplying by any polynomial in \(C\) of degree at most two preserves
vanishing. Applying \(A\) and evaluating at \(r\) therefore gives
\(\int_0^r q(X)R(X)\,dX=0\) for every such polynomial \(q\), since the
resulting defects have grade at most seven. Taking \(q=R/[X(X-r)]\)
makes the integral strictly negative. Therefore \(5\le n\le7\).

## Reduction to the five-point obstruction

Repeat (4) in proof.md with the exceptional condition changed to
\[
 \xi R(\tau)=\eta L(\tau),\qquad
 L(\tau)=\frac{\xi N(\tau)}{p\xi-\eta},\qquad
 R(\tau)=\frac{\eta N(\tau)}{p\xi-\eta}\ne0 .
 \tag{11}
\]
For \(n=5\), properness gives the same dependence of eight generators
in dimension eight. If \(LP-R\) were zero, the two cleans and (11)'s
first equality would give \(L(0)=L(r)=L(\tau)=0\), so normalization
to \(LP-R=N\) is valid. For \(n=6,7\), simply interpolate with (11);
the optional cubic correction at \(n=7\) vanishes at all three anchors.
In every case a vector from the actual \(U_f\) cancels the entire initial
segment before applying \(A\), by the definition of the quotient.
This also cancels each earlier unweighted physical coordinate.

For \(n=5,6\) the exceptional equation for the image in (5) becomes
\(\xi JR(\tau)+\eta B(\tau)=0\). Consequently
\[
 N(\tau)V(\tau)=JR(\tau)\big(1-p\xi/\eta\big),\qquad
 JR(\tau)=-V(\tau)R(\tau).
 \tag{12}
\]
The identical calculation for \(A\mathbf e_r\) gives \(wR=-G\)
at \(\tau\) for both \(n=6,7\). This column has grade seven. Neither
step divides by \(\xi\). At \(n=7\), the grade-eight relation is used
**only** at the four quartic roots, not at \(\tau\). The requisite
grade-eight localized vector exists also for this standard distribution,
including \(\xi=0\). Thus (6)–(8) of proof.md exclude all remaining
positions without any new numerical test.

## Source map at 36ad56189fda821fb0972ff0d20b4e52755d668b

Under ai-generated/research/dirk14-width-twenty-marked-full-eleven-,
each reference is to README.md in the named directory:

* m6-one-reverse-core-live-hard-tau-saturated-complete: “What this join leaves out”, second bullet. It explicitly leaves the standard nonzero-coupling branch open.
* m6-one-reverse-core-live-standard-tau-order: lines 3–18, 22–42, for the weighted stages, support, order and origin. The working proof uses actual support, not a convention that a projected scalar unit is still one.
* m6-one-reverse-core-live-weighted-tau-triple: lines 12–26 and §2 for the weighted and invariant coordinate claims.
* m5-m6-one-reverse-core-live-visible-anchored: lines 18–47, 51–56, 75–76, for the bands, pooled counts, local product bounds and fixed quartic.
* m6-one-reverse-core-live-tau-grade-eight-tail: lines 13–27, 41–57, explicitly including the zero-sum case at the unweighted coordinates.

The graph above does not invoke the earlier hard chronology, hard first-clean window or hard per-position certificates. It invokes the common inputs and the elementary argument of proof.md. Written deduction with the same exact arithmetic, not a Lean theorem.
