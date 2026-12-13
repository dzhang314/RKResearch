# A second new branch: zero coupling at saturation

**Theorem.** Under the same rank, visibility, full fourth, genuine quartic,
grade-eight model origin and saturation hypotheses as standard-nonzero.md,
the **standard weighted distribution with \(T(\tau)=0\)** is also
impossible. In particular, after using the earlier hard case and
the two new standard cases, no weighted distribution remains at \(z=3\)
under these hypotheses. This conclusion does not address \(z=2\).

For zero coupling the earlier stages at \(\tau\) need not represent the
whole space of unweighted stages there. Instead, the clean cardinal and
the exceptional cardinal provide opposite inequalities on the dimension
of the earlier trace. They determine it exactly without guessing the
positions of the unweighted stages.

## 1. Disjoint supports and the full exceptional fibre

The only weighted stage at \(\tau\) is \(O\), with \(f_O=0\), \(w_O\ne0\)
and weight the Lobatto mass at \(\tau\). Write \(Z\) for the unweighted
stages there. The reverse direction \(\mathbf w\) annihilates
\(\mathbf1,\mathbf f\). At this abscissa \(U_f\) consists precisely of
vectors supported on \(Z\) and orthogonal to both
\(\mathbf w|_Z,\mathbf q|_Z\). These two restricted vectors are
independent. Indeed \(\sum_Z w_i=-w_O\ne0\) and
\(\sum_Z w_i f_i=0\). If also \(\sum_Z q_i f_i=0\), the restriction of
\(\mathbf f\) to this whole fibre, extended by zero, belongs to \(U_f\).
It is orthogonal to \(U_f\) since at saturation \(\mathbf f\) is a
constant multiple of the canonical generator. Thus it is zero, contrary
to the live local head and nonzero multiplier. The silent head is
excluded separately by the existing theorem.

Thus \(|Z|=z_\tau+2\) and the whole fibre costs \(1+(z_\tau+2)\) stages.
The off-core support argument in standard-nonzero.md is unchanged:
the three weighted clean/terminal rows, at least eleven distinct
off-core signed rows and at least \(3-z_\tau\) coordinates for the
remaining invariant dimensions are physically disjoint from one
another and this fibre. Equality again holds in (9). The remaining
off-core invariant directions are literal axes. The origin precedes
\(r\) by the same nonzero cardinal integral.

## 2. The initial segment has exactly one exceptional coordinate modulo the invariant space

In the original grade-seven column \(A\mathbf e_r\), the row \(O\)
has value \(G(\tau)\ne0\): the invariant and quartic terms vanish there.
Hence \(O\) lies strictly after the stage at \(r\). Let \(S\) consist
of **all** stages at \(\tau\) strictly before \(r\). Brackets below mean
restriction to \(S\), modulo \(U_f|_S\). At the whole fibre the grade-seven
trace is \((\mathbf w|_\tau)^\perp\), spanned by the unit, the quartic
vector and \(U_f\). This trace surjects onto every coordinate of \(S\)
simultaneously: any prescribed values extend by using the omitted
coordinate \(O\) with \(w_O\ne0\). Therefore the quotient on \(S\) is
spanned by \([\mathbf1],[\mathbf f]\). The same column, now zero on
all of \(S\) by triangularity, gives
\[
 G(\tau)[\mathbf1]+B_r(\tau)[\mathbf f]=0. \tag{13}
\]
Thus the quotient has dimension at most one. To show it is nonzero,
use the vector
\[
 v_i\coloneqq
 \begin{cases}
 (p-f_i)/p & c_i=\tau,\\
 0 & c_i\ne\tau,
 \end{cases}
 \qquad p\coloneqq P(\tau)\ne0 . \tag{14}
\]
It is orthogonal to \(\mathbf w\). It is orthogonal also to \(\mathbf d\),
since the entrywise product of \(\mathbf d\) with the quartic discrepancy
lies in the zero-sum line \(U_r\). As \(\mathbf d\) is a nonzero multiple of
\(\mathbf q\) modulo that line, \(\mathbf q^\top\mathbf v=0\).
By localization the vector kills \(M_7^0=U_r+\mathbf q\mathcal P_4(C)\);
hence it belongs to \(E_6+\mathbb R\mathbf e_s\).

Its scalar polynomial modulo the terminal axis is the degree-six
cardinal \(K_\tau\) of (2) with \(r\) replaced by \(\tau\). Indeed,
the ordinary mass of (14) is precisely the Lobatto weight at \(\tau\).
Pairing against ordinary weights times \((1-X)q(X)\) for every
\(\deg q\le6\) kills the separate terminal term and the pure part.
The scalar pairing is exact by degree \(6+1+6=13\). The Lobatto rule
gives these very same pairings for \(K_\tau\), since the factor
\(1-X\) eliminates the endpoint one and the cardinal eliminates
the other six nodes. Positive definiteness for the weight \(1-X\)
identifies the polynomial. As \(A\mathbf e_s=0\) and grade-seven
defects vanish at \(r\), we obtain
\[
 (A\mathbf v)_r=JK_\tau(r)\ne0. \tag{15}
\]
Here (3) applies with the two proper roots exchanged; it proves
nonvanishing simultaneously at all other roots for every chosen root.

If \(p[\mathbf1]-[\mathbf f]\) were zero, some invariant vector would
match (14) on \(S\). By spectral localization under \(C\), choose it
supported entirely at \(\tau\). It then matches (14) on the entire initial
segment. Its image under \(A\) vanishes at \(r\) since it is in \(U_f\)
and grade-five defects vanish there. This contradicts (15) by lower
triangularity. Thus the quotient has dimension exactly one. In any
coordinate on this line, write \(\xi,\eta\) for the images of the
unit and quartic vector. Then \(p\xi-\eta\ne0\), and (13) forces
\(\eta\ne0\), still allowing \(\xi=0\).

## 3. Finish

The full quotient of the initial segment now has exactly the same
\(n+3\) coordinates as in standard-nonzero.md. This is not a statement
that \(A\) acts on the quotient. A relation in the quotient can always
be lifted by an actual element of \(U_f\) that cancels the input at
**every** earlier physical row. The small-\(n\) spectral-projection argument,
the large-\(n\) polynomial bound and (11)–(12) apply without change.
At \(n=7\) the sole use of the grade-eight band discards the term
supported at \(\tau\) only on the off-core signed rows. The original
zero-coupling case with a single nonzero \(\mathbf w|_Z\) entry is already
excluded. In all other cases the original localized grade-eight theorem
supplies the needed band. This proves the stated exclusion.

## Source map at 36ad56189fda821fb0972ff0d20b4e52755d668b

Use README.md under ai-generated/research/dirk14-width-twenty-marked-full-eleven-,
with these suffixes:

* m6-one-reverse-core-live-hard-tau-saturated-complete: “What this join leaves out”, third bullet. This is the previously open standard zero-coupling line, here restricted to \(z=3\).
* m5-m6-one-reverse-core-live-visible-anchored: lines 18–47, including the genuine trace, the characterization of \(U_f\), the orthogonal complement of \(M_7^0\), normalization and clean cardinal.
* m6-one-reverse-core-live-weighted-tau-triple: lines 12–26 and §2 for nonzero local head and multiplier, signed contrast, calibration and weighted zero-head type.
* m6-one-reverse-core-live-tau-grade-eight-tail: lines 29–39 for the local kernel and zero-coupling alternatives, lines 41–57 for the scalar separation.
* m6-one-reverse-core-live-standard-tau-order: the **cardinal idea only**, line 38. Equations (14)–(15) rederive it here without importing any nonzero-coupling chronology, support or tap assumption.

All statements are deductions from the specified written inputs and the shared determinant, not new Lean certificates.
