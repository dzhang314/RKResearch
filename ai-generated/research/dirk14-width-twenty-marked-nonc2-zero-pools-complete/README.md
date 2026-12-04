# Marked non-full width-20 DIRK14: zero pooled quadratic adjoint forces C(2)

**Scoped theorem.** Suppose an original real ordinary lower triangular method of order 14 has 20 stages, \(b_s\ne0,\ c_s=1,\ e_6=13,\ e_7=15,\ e_{11}=19\). Let \(q\) be a nonzero generator of the true one-dimensional \(\operatorname{Ann}E_{11}\). If all numerical \(q\)-pools vanish, then the original method satisfies \(C(2)\). This covers both true grade-seven alternatives for a non-\(C(2)\) candidate. The \(C(2)\) unit pure branch and all live numerical \(q\)-pools remain separate. No global width-20 exclusion is asserted.

Use grade one below tree order and the notation of the [terminal-one normalization](../dirk14-width-twenty-terminal-one-cubic-normalization/README.md). That proof pins the actual terminal \(\mathbf e_s\in E_7\setminus E_6\), terminal-zero \(F_6\), the genuine \(M_j^0=q\mathcal P_{j-2}(1-C)\) through \(j=7\) and full \(E_{12}\) in the stated rank cell. Work with both leading adjoint defects corrected to zero; the entire original low data through grade twelve and the output order are preserved, and \(A\mathbf e_s=0\). No identity \(q=D_2\) is required.

If \(\delta=1\) in \(e_7=f_7+8-\delta\), the [complete marked zero-pool theorem](../dirk14-width-twenty-marked-delta-one-zero-pool-complete/README.md) already gives a contradiction, independently even of an extra stage-order premise. We treat the remaining \(\delta=0,\ f_7=7\) case assuming \(C(2)\) fails.

## 1. Transfer of the actual zero-pool census to the unit pure case

The unit pure advance is \(F_7=F_6+CF_6\), literally terminal-zero. All whole-clock indicators on the first nineteen coordinates belong to \(\bar E_6\), by the actual zero \(q\)-pools and \(M_7^0=q\mathcal P_5\); a bar is linear restriction only. The indicator argument of the [zero-pool mesh](../dirk14-width-twenty-marked-delta-one-zero-pool-mesh/README.md#1-the-seven-contributing-nonterminal-labels-have-an-exact-kernel-mesh) uses only \(F_6\) terminal-zero, the \(6+7=13\) scalar pairings and this whole-clock inclusion. It therefore applies unchanged up to the following facts:
\[
          S(x)=K_6^{(1)}(x,1)+(1/b_s-49)L_7(x)
\]
has seven distinct real roots which are exactly the seven contributing nonterminal ordinary \(b\)-pools, the pooled \(b\) at clock one is \(b_s\), and \(b_s\ne1/49\).

The last step of that mesh argument is replaced here by the true scalar representation of the terminal in \(E_7=\mathcal P_7(c)\oplus F_7\). If \(\mathbf e_s=H(c)+f_s\), its \(P_6\)-tests give \(H=b_sK_6^{(1)}(x,1)+\alpha L_7\). The actual \(F_7\) vanishes at the terminal, so \(\alpha=1-49b_s\ne0\). Consequently \(H=b_s S\) and after removing the terminal coordinate, \(\bar E_7=\mathcal P_6(\bar c)\oplus\bar F_7\) by its actual rank fourteen. These are exactly the retained bands used in the remaining mesh argument (replace the original \(F_7^0\) there by the genuine terminal-zero \(F_7\) here).

For clarity, the other low-rank and support conditions are also paid here: \(C(2)\) fails so \(f_3\ge2, f_4\ge3, f_5\ge4\). The symmetric one-exit clock compression has \(r=6-\dim U\ge1\) and gives the same forward \(F_6=U+w\mathcal P_{r-1}, F_7=U+w\mathcal P_r\). The unchanged true \(M_j^0\) ranks and full \(E_{12}\) propagate precisely the same retained unit ordinary bands through grade twelve. Product tests are in exactly the same \(q\)-bands, with terminal zero already paid by \(F_6\). The same physical count therefore excludes eight and nine dirty labels, and with seven it gives \(r=1,\ \dim U=5,\ f_5=4,\ f_4=3\), and the four remaining mask counts \(m=0,3,4,5\) (one and two are excluded as in the original census using the two-debut mask and invariant-fourth tests). No part of that count needs a terminal-nonzero pure vector in the present case.

## 2. Zero clean masks and the independent earlier-row test

If \(m=0\), \(U\) is the literal five-axis mask and \(F_5\) has codimension one there. The [prior zero-clean physical argument](../dirk14-width-twenty-marked-delta-one-zero-pool-complete/README.md#1-zero-clean-rows-the-first-three-proper-unmasked-clocks-give-excessive-rank) applies with a simpler origin case. Take the first three distinct nonzero unmasked clocks. If no unmasked origin occurs before their third debut, the degree-five three-root polynomial input can be refunded on \(F_5\) subject to one linear condition, giving at least two independent grade-six reads against the one-dimensional outside \(F_6\). If an unmasked origin occurs, the degree-six polynomial with the extra origin factor can be refunded on the entire actual \(U\subset F_6\), making three independent grade-seven primitive reads against the at-most-two-dimensional outside \(F_7\). In the latter case no terminal \(L_7\) vector or subtracting of an extra read is needed. Hence \(m=0\) is impossible.

If \(m\ge3\), let \(u\) be the latest actual weighted clean clock. Both of at least two earlier such clocks are distinct. For a clean column its retained cardinal reconstruction is exactly the one in the [moving norm proof](../dirk14-width-twenty-marked-zero-pool-four-clean-exclusion/README.md#1-actual-earlier-clean-rows-must-give-the-same-primitive-ratio). The difference here is that the entire genuine \(F_7\), not just its terminal-zero slice, vanishes at every clean row, since \(F_7=F_6+CF_6\) and \(bF_6\subset q\mathcal P_4(1-C)\). Therefore each earlier clean clock is a zero of the primitive of the cardinal at \(u\). In the notation of that proof, each is a zero of both
\[
             B_u(x)=\frac{K_6^{(1)}(x,1)L_7(u)-K_6^{(1)}(u,1)L_7(x)}{x-u},
                        \qquad J B_u(x) .
\]
In particular the two earlier ratios are equal (both zero), so \(Q(u)=0\) for the exact degree-120 polynomial established there. Its guards and degree are the same rational polynomial facts, independent of the direction that generated the zero-ratio condition.

For every irreducible factor of \(Q\) at the degree-preserving primes \(1009,1013,1019\), both exact replays show \(\gcd(B_u,JB_u)=1\) over the corresponding finite extension field. The normalized degree-six leading coefficient \(-3432K_6^{(1)}(u,1)\) is a verified unit in every case. The same integral root argument as for the [cross-column resultant](../dirk14-width-twenty-marked-delta-one-zero-pool-complete/README.md#3-exact-second-resultant) applies: \(u\) is integral in a place over the chosen prime by \(Q\)'s full leading unit, \(B_u\) becomes monic after division by a unit, and any earlier candidate root is integral. The primitive has only divisions by \(1,\ldots,7\). Thus its common zero would reduce to a common zero modulo the prime, impossible by the verified Bézout identities. This rules out all \(m\ge3\), not just an assumed arrangement of the clean clocks.

This closes the second grade-seven alternative under the non-\(C(2)\) and all-zero numerical \(q\)-pool hypotheses. No conditional chart is imported for the untouched \(C(2)\) case with \(f_3=1\).

## Replay

Fast uses the finite-field extended-gcd functions. Direct computes the Euclidean remainders and Bézout coefficients explicitly using the same finite field arithmetic. Exact factor products, full degrees, guards, and all resulting common-root obstructions are verified. This is a mathematical transfer with exact arithmetic, not a new native Lean whole-tableau certificate.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
