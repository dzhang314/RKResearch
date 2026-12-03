# Original real DIRK14 M6 (2,2): first actual headless proper clean and four visible heads

**Exact scope.** Original real ordinary width-19 order-14 lower triangular RK, full \(E_{11}\), actual M6 gain \(E_7\to E_8\), \(k=z=2\), nonzero numerical pools of \(q\) and \(bw\), and \(m=11\) actual head labels. There are exactly two proper formal clean labels. They **cannot both be unheaded**. If one is unheaded, its first physical clean mismatch can occur only after the other proper formal clock and at least three further distinct numerical heads have become visible to the real forward-core prefix test defined below. There is no assumption about fifth saturation, escaping \(F_4\), local coordinate algebra, raw signs, or disjoint support intervals. Both headed formal clean clocks and the whole width remain separate.

## 1. True lifts and the first headless proper clean test

Use the [original numerical spaces](../dirk14-m6-original-low-core-exits/README.md) and the [actual live Gram/formal clean source](../dirk14-m6-two-two-live-bw-gram-formal-clean-profile/README.md), in particular its two genuine grade-six cards, the true \(F_6=U_f+w\mathcal P_2\) and \(F_7=U_f+w\mathcal P_3\), and all 30 fixed ordered proper cross primitive guards. Write \(\rho\) for a headless proper formal clock and \(a\) for the other proper formal clock. The actual local cardinal is \(Z_\rho=1_\rho\), the indicator of the whole raw block. For each proper formal \(x\), the fixed polynomial \(P_x\) in the true lift \(Z_x+P_x(1)e_s=P_x(c)+F_6\) is the nonterminal Lobatto cardinal from the Gram source. We use the actual stage output \(e_s\) at the literal last row.

At the successive physical raw prefixes of \(\rho\) test whether \(1_\rho\) can still be matched on the seen rows by \(U_f|_\rho\). There must be a first failed match at a literal raw \(i\), since \(\rho\) is formal and the entire headless block unit is not in that actual core trace. Clock invariance gives true \(U_f\) matches with support just on the prescribed block. There is also a real linear detector on the seen \(\rho\) rows through \(i\) that kills all actual \(U_f\) restrictions and takes 1 on their unit: this is exactly the defining failed match. It kills every genuine \(F_7\) restriction there, because the \(\rho\) block is unheaded.

Choose a genuine local \(u_\rho\in U_f\) matching \(Z_\rho\) *strictly before* row \(i\). Actual
\[
 A(Z_\rho-u_\rho+P_\rho(1)e_s)
\]
is zero through that earlier raw prefix by lower triangularity; the input itself was zero throughout it. Its genuine scalar model is \(I P_\rho\) and its remainder is in the true \(F_7\), using no grade-eight expansion. Since \(a\ne\rho\), every \(a\) row seen through \(i\) was strictly earlier. The fixed nonzero \(I P_\rho(a)\) and the true \(F_7\) model therefore express the **unit on that seen \(a\) prefix** as an actual core restriction plus a scalar multiple of its actual \(w\) restriction. The original \(Z_a\) on its own block is \(1_a\) plus a fixed scalar multiple of its \(w\) (zero when unheaded), so on the seen \(a\) rows
\[
                  Z_a \equiv \kappa\,w\pmod{U_f|_{\mathrm{prefix},a}}
\]
for one real \(\kappa\). This economical prefix identity does not match a single selected stage in place of the physical rows.

## 2. Three other actual detectors are forced

Call a numeric label **visible in this prefix** if its raw \(w\) restriction through \(i\) is not the restriction of any member of its actual local forward core. Visibility belongs to the whole seen prefix at the clock, not to the first \(w_i\ne0\), not to a numerical pool, and not to a monotone ordering of clocks.

If \(Z_a\) itself matches the core in this prefix, there is a genuine \(u_a\in U_f\) supported on that block matching it. Then causality gives equality through \(i\) of the advances of \(u_a\) and \(Z_a+P_a(1)e_s\). The former is a pure \(F_7\) advance, while the latter has true scalar model \(I P_a\). The detector at \(\rho\) forces \(I P_a(\rho)=0\), impossible. In particular, when the other formal clock \(a\) is also unheaded, the previous prefix identity is already a core match, which excludes the entire both-headless configuration, however the original physical rows are interleaved. More generally the \(a\) clock itself is visible, with \(\kappa\ne0\).

Suppose now there were at most two visible numerical labels other than \(a\), collected in \(S\). They are distinct from \(a\) by definition. Choose the real polynomial
\[
      T(X)\coloneqq \kappa\prod_{s\in S}\frac{X-s}{a-s},
             \qquad \deg T\le2 .
\]
It matches the actual \(w\)-coefficient at \(a\), kills each other visible label, and costs only the original true \(wT(c)\in F_6\). At any nonvisible label any seen \(w\) is, by definition, matched by local \(U_f\); use a localized multiple to cancel that trace. At \(a\) use the earlier proved core difference to finish the match to \(Z_a\). Because the clock-local cores sit in the genuine invariant \(U_f\), these simultaneous corrections sum to one actual \(u\in U_f\). Thus the full chronological prefix through row \(i\) of \(wT(c)+u\) equals that of \(Z_a+P_a(1)e_s\); the literal terminal is later and has not been treated as an earlier row at numeric 1.

After \(A\), the former is again genuinely pure \(F_7\), the latter has scalar model \(I P_a\), and causality gives equality through row \(i\). The same true detector now forces \(I P_a(\rho)=0\), the forbidden other ordered proper primitive. Hence at least three distinct labels other than \(a\) are visible before or through that mismatch. In fact a distinct numerical label cannot occur at the mismatch row itself (\(c_i=\rho\)), so these other visible labels and \(a\) already occur before \(i\). This uses only the paid \(F_6\to F_7\) step, not an asserted scalar-free \(F_8\).

## 3. Replay

Both standard-library routes verify the two canonical mathematical source manifests. They then independently replay exact small clock-multiplier/root guards with negative and nonmonotone placements, and the raw signed future-versus-past matching controls. The general real chronology and grades are established in the written proof; the inputs and checks are not RK tableaux or a native Lean claim.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~
