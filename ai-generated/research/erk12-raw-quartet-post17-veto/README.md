# The seventeen-stage raw-quartet inlet cannot be completed in nineteen stages

This is a scoped obstruction following the [rational quartet inlet](../erk12-raw-quartet-rational-seventeen). It applies to that fixed tableau and to a retune preserving the following earned properties of its last three rows. It does not exclude arbitrary nineteen-stage order-twelve tableaux.

Use \(\ell_m(f)=\int_0^1(1-X)^m f(X)\,dX/m!\). The seventeen-row prefix has a true Beta-two row \(q_2\) through size ten, with nonzero output mass at its unique unit stage. Its ten distinct honest clocks include \(e\) and 1. Its four old rough rows at \(e\) have affinity coordinates \(0,1,2,3\). Their actual size-three chain primitive discrepancy is a nonzero common factor times \(t-1/3\), and their actual size-five selected-child discrepancy is affine in \(t\), except for two added amplitudes \(\eta_2,\eta_3\) at parameters 2 and 3. The chosen fifth-child mode is nonzero and \(\eta_3-3\eta_2\ne0\). The old three other rough labels are distinct and nonunit, each with exactly one rough coordinate and nonzero size-three discrepancy. All old honest coordinates, other than possibly \(e,1\), have fifth-child amplitude \(\widehat G(c_i)\) for a nonzero polynomial \(\widehat G\) of degree at most five. The honest \(e\) coordinate is physically unique. Put \(B=(X-e)\widehat G\). Assume \(\ell_3 B=\ell_4 B=\ell_5 B=0\), as earned by the construction. The Beta-two row puts no mass on any old rough coordinate.

Suppose a strict nineteenth row can give order twelve. The row \(q_1=b^\top A\) must be true for \(\ell_1\) through eleven and is supported only through physical 18. Write \(d\) for that eighteenth clock; its primal row is arbitrary.

## Original tree marks localize every possible numerator correction

Use the actual chain discrepancy \(D=U_{[[\bullet]]}-c^3\) and the chosen size-five discrepancy \(H=(U_s-c^5)/\varepsilon_s\). The original roots with one chain child and \(j\) leaves give \(q_1 C^j D=0\) through \(j=7\); two chain children give \(q_1 C^jD^{\odot2}=0\) through \(j=4\); three give \(q_1 C^j D^{\odot3}=0\) through \(j=1\). On expanding each expression, every term is an original rooted condition of the same size. In the linear marks, Vandermonde separates all old rough groups, plus the new label if distinct. Thus an old rough singleton away from \(e,d\) has zero weight. The new label is the only other place (besides \(e\)) where a nonzero squared or cubic discrepancy can remain.

The original linear \(H\) marks and scalar moments imply
\[
 q_1 B(C)p(C)+\text{a correction at labels in }\{1,d\}=0
 \quad (\deg p\le4).
\]
Here \(q_1 B(C)p(C)\) denotes the literal scalar-weight sum, equal to \(\ell_1(Bp)\). Multiply the direct \(H\) mark by \(X-e\) to see this: every amplitude correction at \(e\), including the entire raw group, vanishes, and the only old honest non-e exception is the existing unit label. New and retained rough corrections can add a contribution at \(d\), regardless of their actual amplitudes.

The exact same reasoning at Beta two gives \(H_{17}=\widehat G(1)\) if \(\ell_2 B=0\): the old honest e exception is erased, every other old ordinary site has its nominal amplitude, and the only remaining correction has nonzero \(q_2\) coefficient at 1.

## If the early polynomial has a derivative signal or a unit signal

For \(\deg p\le4\), weighted orthogonality gives
\[
 \ell_1(Bp)=\ell_1 B\,p(1)-2\ell_2 B\,p'(1).
\]
Indeed \(p-p(1)-(X-1)p'(1)\) is divisible by \((X-1)^2\), with a quotient of degree at most two. The three higher orthogonal Beta moments kill it.

If \(\ell_2 B\ne0\), take \(p=(X-1)(X-d)\) for \(d\ne1\), and \(p=X-1\) for \(d=1\). The correction is zero and the derivative term is nonzero. This already applies to the fixed rational tableau.

If \(\ell_2B=0\) but \(\ell_1B\ne0\), the old unit stage has no \(H\) correction. Thus \(d=1\) is required to pay the nonzero evaluation at 1. This is impossible: on at most the same ten pooled clocks, the scalar row \(q_1(I-C)-2q_2\) is exact zero through degree nine and therefore vanishes identically by Vandermonde. Its pooled entry at 1 is \(-2q_{2,17}\ne0\).

## Even a fully contact-retuned polynomial does not rescue the quartet

Assume now \(\ell_1 B=\ell_2 B=0\). The old unit is honest on the selected fifth child. The correction at \(e\) from \(q_1\) must compensate the nominal \(\ell_1(\widehat Gp)=\ell_1(\widehat G)p(e)\) for all \(\deg p\le5\): subtract \(p(e)\) and use the full orthogonality of \(B\). The corresponding \(\ell_2\) statement through degree four also holds.

For \(d=e\) or any other already honest clock, the preceding pooled scalar contradiction applies at once because there remain at most ten effective clocks. Consider \(d\ne e\) otherwise. The marks of \(D,D^2,D^3\) separate the raw quartet at \(e\) from the possible new rough group at \(d\). Its four weights consequently are a scalar multiple of cubic interpolation at \(t=1/3\).

Now apply an actual mixed rooted mark. A root with the selected size-five child and the size-three chain child has size nine. Subtract the terms that use either or both nominal children. This gives \(q_1 D H=0\); adding one leaf gives \(q_1 C D H=0\). These two rows separate \(e\) from a distinct \(d\). In cubic interpolation the product of \(t-1/3\) with the affine part of \(H(t)\) vanishes. Its product with the two added amplitudes instead is a nonzero constant times \(\eta_3-3\eta_2\): for each interpolation coefficient \(w_i\), \(w_i(t_i-1/3)\) is a common nonzero multiple of the barycentric coefficient \(1/\prod_{j\ne i}(t_i-t_j)\) on \(0,1,2,3\). Thus the total raw weight at \(e\) must vanish. This argument uses the mixed tree, not just the fourth pure moment.

Only the unique honest site at \(e\) remains to pay the contact. Let \(\Delta_e=H_e-\widehat G(e)\). Then
\[
 q_{1,e}\Delta_e=-\ell_1\widehat G,\qquad
 q_{2,e}\Delta_e=-\ell_2\widehat G,\qquad
 2\ell_2\widehat G=(1-e)\ell_1\widehat G.
\]
The first right side is nonzero: otherwise \(\ell_1(\widehat Gp)=0\) for every \(p\) of degree at most five, contradicting positivity with \(p=\widehat G\). Consequently the pooled scalar row \(q_1(I-C)-2q_2\) also has zero entry at \(e\). On eleven distinct pooled sites any row killing scalar degrees zero through nine is proportional to the barycentric row, with all entries nonzero unless it is the zero row. Thus it would vanish everywhere, again contradicting its actual nonzero entry at the old unit. This completes the scoped exclusion.

The obstruction pinpoints the needed change: a grade-six control which does not also force elimination of the only physically available extra contact mass in the original \(D H\) mark, or enough independent physical rows at the contact to survive that mixed mark. Retuning only the scalar tail or the orthogonality of \(B\) cannot provide this.


## Replay

Use Python 3 and python-flint with RK_RESEARCH_DIR set to the published research directory. The checker pins the published quartet manifest, reconstructs both exact rooted replays through size ten, and verifies the four rough labels, actual normalized mixed-root expansion, nonzero cubic-interpolation mixed coefficient \(-32/14175\), and the fixed tableau's nonzero unit derivative coefficient \(48354805/9184105728\). The latter already settles the fixed packet; the mixed calculation is the independent guard for the structural retuned case.

    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log
