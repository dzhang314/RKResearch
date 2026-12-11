# No real width-twenty DIRK14 tableau has original ranks \((13,15,19)\)

**Theorem.** No real ordinary lower triangular twenty-stage Runge–Kutta tableau satisfying the order conditions through order fourteen has actual rooted stage-space ranks
\[
                             (e_6,e_7,e_{11})=(13,15,19).
\]
Grades are rooted order minus one. The diagonal can contain zeros. No sign restriction on weights or clocks, equal-clock restriction, final-clock condition, or stage-order premise is needed. The result is an exact join of independently scoped mathematical endpoints, not an unrestricted twenty-stage exclusion or a new Lean-native certificate.

## 1. Split at the original final clock

The actual final ordinary weight is nonzero. Otherwise remove the literal last row and column and final zero weight. Earlier rooted weights remain pointwise identical by lower triangularity and rooted recursion, so all original order conditions would hold on nineteen stages, contradicting the [complete real width-nineteen theorem](../dirk14-width-nineteen-original-complete-audit/README.md).

If the actual final clock is one, the [complete marked rank-six theorem](../dirk14-width-twenty-marked-rank-six-complete/README.md) excludes precisely these original ranks. It does not require original \(C(2)\) or nonzero original diagonal entries. In the rest take the **original** final clock different from one. The [complete non-\(C(2)\) endpoint](../dirk14-width-twenty-nonterminal-live-thirteen-final-algebraic-exclusion/README.md) applies to exactly this rank triple and makes \(C(2)\), \(A\mathbf c=\mathbf c^{\odot2}/2\), necessary.

## 2. The nonterminal \(C(2)\) support ledger

The [cyclic ingress](../dirk14-width-twenty-nonterminal-rank-thirteen-cyclic-ingress/README.md) gives the nonzero original second reflected defect \(d\) and the signed scalar moments through degree eleven. Let \(n\) be the number of distinct clocks among its nonzero **physical** entries. A numerical pool is the sum of those entries at one clock; in particular a label of physical support can have zero pool, even when other pools are live. The ingress gives \(n=7\) or \(8\) if all pools vanish. If they do not all vanish, the signed moments and Vandermonde force at least thirteen nonzero numerical pools, hence \(n\ge13\). The [high-label literal census](../dirk14-width-twenty-nonterminal-c2-high-live-and-pair-prefix/README.md), §1, bounds this physical label count by seventeen.

| Numerical pools | Physical support labels \(n\) | Exact exit |
|---|---:|---|
| All zero | 7 | The [seven-pool completion](../dirk14-width-twenty-nonterminal-zero-seven-nonc2-complete/README.md) includes the \(C(2)\) contradiction in its opening argument: the genuine \(L_7(\mathbf c)\in F_7\) cannot vanish at the literal first zero row. |
| All zero | 8 | The [eight-pool \(C(2)\) completion](../dirk14-width-twenty-nonterminal-zero-eight-c2-complete/README.md) applies including the actual triple reduction, not only a stipulated eight-pair array. |
| Not all zero | 13 | [Complete thirteen-label exclusion](../dirk14-thirteen-live-complete/README.md). |
| Not all zero | 14 | [Complete fourteen-label exclusion](../dirk14-fourteen-live-complete/README.md). |
| Not all zero | 15 | The [last noninvariant two-pair exclusion](../dirk14-fifteen-live-noninvariant-two-pair-complete/README.md) explicitly joins its prior allocations to exclude the entire count. |
| Not all zero | 16 | The [last noninvariant origin exclusion](../dirk14-sixteen-live-noninvariant-origin-complete/README.md) explicitly joins the proper-repeat, invariant-pair and four-mask endpoints to exclude the entire count. |
| Not all zero | 17 | The [generic three-dimensional sixth-head stop](../dirk14-three-head-generic-uninterrupted-six-stop/README.md) applies by the transfer below. |

To check the last transfer without implicitly imposing chronology, use the seventeen-label case of the literal census. There are exactly three literal joint-zero axes forming \(K\), no weighted clean row, and seventeen physical dirties, one per numerical label. The original first row is a dirty literal zero row at clock zero, and
\[
                   K\subset F_5,\qquad
                   F_6=K+h\mathcal P_2(C),\qquad
                   F_7=K+h\mathcal P_3(C)
\]
with \(h\) cleared on \(K\). Here \(\mathcal P_j\) denotes degree at most \(j\). In particular \(h\) is zero at the literal first row. Form the principal array \(T\) by deleting the three actual \(K\)-axes, leaving all other coordinates in their original physical order and retaining their original clocks. For scalar \(p\), the omitted scalar input is a vector in \(K\subset F_5\), so its actual image lies in \(F_6\). The original scalar primitive error lies in \(F_6\) for \(\deg p\le5\), and in \(F_7\) for \(\deg p\le6\). Thus the principal array satisfies, with \(Jp(X)=\int_0^X p(x)\,dx\),
\[
      Tp-Jp\in h\mathcal P_2\quad(\deg p\le5),\qquad
      Tp-Jp\in h\mathcal P_3\quad(\deg p\le6).
\]
For \(\deg q\le2\), \(hq(C)\) is a genuine \(F_6\) input and already has zero omitted coordinates, so \(T(hq(C))\in h\mathcal P_3\). Finally the first retained row is the literal original zero row, with zero head. All sixteen remaining retained rows have pairwise distinct nonzero clocks. In particular its physical prefix through the sixth nonzero clock has exactly the seven rows required by the generic stop; it has no extra origin or equal-clock interposition. The stop does not require any numerical ordering, head signs, or known head nonzero in the first four. It proves the needed contradiction on this array, without claiming the principal array is a new order-fourteen tableau.

Both final-clock cases are now exhausted.

## 3. What remains of the width-twenty rank problem

The [original rank ingress](../dirk14-width-twenty-original-terminal-rank-ingress/README.md) and [terminal normalization](../dirk14-width-twenty-terminal-one-cubic-normalization/README.md) give \(12\le e_6\le14,\ 14\le e_7\le15\) and the four strict later ordinary gains. At \(e_6=14\) the final clock would have to be nonterminal; the [tight nonterminal completion](../dirk14-width-twenty-tight-nonterminal-complete-exclusion/README.md) rules this out. At \(e_6=13,\ e_7=14\), all permissible \(e_{11}=18,19,20\) already have respectively [complete eighteen](../dirk14-width-twenty-unmarked-e11-eighteen-exclusion/README.md), [complete nineteen](../dirk14-width-twenty-original-ranks-thirteen-fourteen-nineteen-exclusion/README.md), and [complete twenty](../dirk14-width-twenty-original-ranks-thirteen-fourteen-twenty-exclusion/README.md) endpoints.

The following are the remaining rank **envelopes**, not assertions that every entry is feasible or that all subcases are open:

* \(e_6=12\), with \(e_7=14\) and \(18\le e_{11}\le20\), or \(e_7=15\) and \(19\le e_{11}\le20\). The original \(f_6=5\) and \(f_6\ge f_3+4\) force \(C(2)\), since a nonzero original quadratic defect would give \(f_3\ge2\). This join does not treat that incoming rank.
* \(e_6=13,e_7=15,e_{11}=20\). Exactly one of the four subsequent gains is two. The [complete \(M_3\) double](../dirk14-width-twenty-marked-full-eleven-m3-double-complete/README.md) and [complete \(M_4\) double](../dirk14-width-twenty-marked-full-eleven-m4-double-complete/README.md) leave the two later sequences \((13,15,16,18,19,20)\) and \((13,15,17,18,19,20)\). Their [common ingress](../dirk14-width-twenty-marked-full-eleven-m5-m6-reverse-ingress/README.md) caps the true reverse invariant dimension at two. Dimension zero is closed separately for [\(M_5\)](../dirk14-width-twenty-marked-full-eleven-m5-corefree-complete/README.md) and [\(M_6\)](../dirk14-width-twenty-marked-full-eleven-m6-corefree-complete/README.md). Dimension two is closed for [\(M_5\)](../dirk14-width-twenty-marked-full-eleven-m5-two-reverse-core-complete/README.md) and for \(M_6\) both [zero pool](../dirk14-width-twenty-marked-full-eleven-m6-two-reverse-core-zero-complete/README.md) and [live pool](../dirk14-width-twenty-marked-full-eleven-m6-two-reverse-core-live-nonc2-moving-third-missing-fourth-complete/README.md). At dimension one the [common zero-pool join](../dirk14-width-twenty-marked-full-eleven-m5-m6-one-reverse-core-zero-pools-complete/README.md) leaves only the two later live-pool flags, with further scoped exclusions not tabulated here.

The unrestricted real stage interval remains 20–21.

## Replay and provenance

The replay checks the exact direct mathematical inputs, including the independent width-nineteen endpoint. The two final-clock proofs and the support-count exits are already established at their own scopes. The new proof is the rank ledger and the explicit principal-array transfer in §2. The contextual rank envelope in §3 uses previous endpoints and is not an extra premise. Replay does not silently substitute a different version of a pinned input or claim a fresh replay of every historical transitive arithmetic component.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
