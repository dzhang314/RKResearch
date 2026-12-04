# The final nonliteral one-accessory branch has exactly three consecutive exterior raws

**Theorem.** In the [remaining protected neutral complementary four/four case](../erk12-nineteen-protected-four-four-neutral-complementary-one-accessory-nonliteral-first-ten/README.md) over the reals, original 10 is the first honest positive \(a\), original 11–13 are three raws at distinct exterior clocks, and original 14–18 are the four other honest positives and one raw at the defective positive \(Q\)-clock \(q\). The paired \(q\) sites have not been assumed adjacent, or the honest one first. The argument concerns the original width-nineteen tableau and transports only the indicated grades.

Use the calibrated four-site matrix \(N\) with **adjoint** convention as in the previous result: after zero inputs through \(a\), the grade-six input with four honest values \(\mathbf b\) and terminal value zero has truthful honest advance \(N^\top\mathbf b\). Write \(s_i\) for the honest reflections, \(B=\operatorname{diag}(s_i)\), and \(\ell\) for the nonzero row on the four original defective peers; every one of its four entries is nonzero. The signed tests are the actual \(h\mathcal P_3(s)\) at grade six and \(h\mathcal P_2(s)\) at seven, each supplemented by \(\ell\). There are four actual post-\(a\) nonterminal raws; one or two of them are at \(q\), and the other ones have distinct nonzero signed reads and exterior clocks different from all four later honest clocks. We allow an exterior equal to \(a\) or an endpoint.

## Two later q-raws would create a repeated-clock problem

First assume there are two later \(q\)-raws, and write \(C,R\) for them in physical order. The late \(q\) group also contains the honest \(q\). The [two-raw rank argument](../erk12-nineteen-protected-four-four-neutral-complementary-one-accessory-nonliteral-first-eleven/README.md#two-later-q-raws-with-at-most-one-other-later-raw) shows that \((\ell,h)\) is full rank on \(C,R\) unless all three late \(h\)'s at \(q\) vanish. In the latter case, take a selector with honest \(q\)-value one, raw \(C\)-value zero and raw \(R\)-value fixed by \(\ell\), zero elsewhere. It is grade six. If the honest site precedes \(C\), its advance there is zero; otherwise its advance at \(C\) is zero as well as at the earlier of \(R\) and the honest \(q\), and the grade-seven \(\ell\)-row forces zero at both. This contradicts its calibrated nonzero honest \(N_{qq}\). The full-rank case therefore applies. A grade-six selector supported just on the three sites with honest value one (choose raw values to cancel both \(\ell\) and \(h\)) also shows that the honest \(q\) cannot precede both raws, by the same calibrated advance. Hence \(C\) is physically the earliest of the three.

Keep the physical \(C\)-value and the honest \(q\)-value as coordinates, eliminating \(R\) by \(\ell\). The effective signed coefficients at \(q,C\) are
\[
 H_q\coloneqq h_q-h_R\ell_q/\ell_R,\qquad
 h_C^*\coloneqq h_C-h_R\ell_C/\ell_R .
 \tag{1}
\]
Here \(h_C^*\ne0\) by the two-raw rank. Also \(H_q\ne0\): otherwise the selector with \(C\)-value zero, honest \(q\)-value one and \(R\)-value fixed by \(\ell\) is grade six. Its advance vanishes at \(C\) and at the first other \(q\) site; \(\ell\) would then force its honest \(q\)-value to vanish, contradicting \(N_{qq}\). Set \(H_i=h_i\ne0\) at the three \(P\)-scores. All these replacements apply at both grade six and grade seven because both grades annihilate \(\ell\).

The resulting three raw coordinates have distinct reflections, but **one of them equals the honest reflection \(s_q\)**. Keep this coincidence. For a permutation \(z,v,w\) of the three raw reflections, put
\[
       \mu_i=H_i(s_i-z)(s_i-v)(s_i-w),\quad
       \nu_i=H_i(s_i-v)(s_i-w),\quad \xi_i=H_i(s_i-w).
 \tag{2}
\]
In particular \(\mu_q=0\) and the other three entries are nonzero. Every honest vector orthogonal to \(\boldsymbol\mu\) is genuinely attainable in grade six: solve for the three signed raw values using the zeroth through second moments at the **three raw clocks**, which are distinct; the cubic remainder leaves the single condition (2). Realize the physical \(R\) value using \(\ell\). If the \(z\)-input must be zero, the same two-raw completion gives instead the honest vectors annihilating \(\boldsymbol\nu,B\boldsymbol\nu\).

The first effective physical successor (count the earlier of \(R\) and honest \(q\) as their representative after \(C\)) cannot be an honest read \(i\). Its zero advance on the whole input space would require \(N\mathbf e_i\) proportional to \(\boldsymbol\mu\), but the former has nonzero \(q\)-entry. The actual \(C\) precedes its two peers. Thus the first site is a raw \(z\). Its advance vanishes on these selectors. Testing against \((s-v)(s-w)\) gives
\[
            N\boldsymbol\nu=\rho\boldsymbol\mu
                            =\rho(B-zI)\boldsymbol\nu .
 \tag{3}
\]
The matrix \(N\) is invertible here (also checked in the cited fixed-matrix proof); \(\rho\ne0\). If the second effective site is honest \(i\), set the \(z\)-input to zero; that honest advance is then zero, also when the representative is a \(q\)-raw (if \(z=C\), both the input and its first advance there vanish). This requires \(N\mathbf e_i\in\operatorname{span}(\boldsymbol\nu,B\boldsymbol\nu)\). If the second is another raw \(v\), both raw advances vanish after zeroing the first input. The signed test with \(s-w\) requires
\[
                 N\boldsymbol\xi\in
                     \operatorname{span}(\boldsymbol\nu,B\boldsymbol\nu).
 \tag{4}
\]

**If \(z=s_q\),** every \(\nu_i\ne0\). The determinant of \(N-\rho(B-s_qI)\) is cubic. All four cofactors of the first three rows are coprime to it, so they recover \(\boldsymbol\nu\) projectively at every candidate. An honest second site requires the four values \((N\mathbf e_i)_j/\nu_j\) affine at \(s_j\), which the exact cubic gcd excludes. For an exterior second site, \(\xi_i=\nu_i/(s_i-v)\). Condition (4) requires affine values \((N\boldsymbol\xi)_j/\nu_j\) on the four points. Clearing the common denominators gives two polynomials in \(v\) with cubic coefficient zero by (3). Their quadratic resultant is coprime to the same cubic in \(\rho\). This check makes no choice of \(v\).

**If \(z\ne s_q\),** \(\nu_q=0\) and the other three entries are nonzero. An honest second site is impossible: its fixed column has nonzero \(q\)-entry while both spanning vectors vanish there. On the three \(P\) indices, set \(\nu_1=1,\nu_2=t\) by scaling and solve \((N\nu)_q=0\) from (3) for \(\nu_3\). On these indices (3) requires that \((N\nu)_j/\nu_j\) be affine in \(s_j\), providing one univariate equation in \(t\).

* If the second raw is the \(q\)-raw \(C\), (2) fixes \(\xi_i=\nu_i/(s_i-s_q)\) on the three \(P\)'s. Equation (4) has zero \(q\)-entry and therefore fixes \(\xi_q\), since \(N_{qq}\ne0\). The three values \((N\xi)_i/\nu_i\) on \(P\) must be affine, giving an incompatible second equation in \(t\).
* If the second raw is the other exterior, then \(\xi_q=0\), \(\xi_i=\nu_i/(s_i-v)\) on \(P\). The \(q\)-entry of (4) says \(\sum_i \alpha_i/(s_i-v)=0\), \(\alpha_i=N_{qi}\nu_i\) on \(P\). Since \(\sum_i\alpha_i=0\), its numerator after clearing poles is affine in \(v\), not quadratic. It cannot be the zero polynomial: evaluation at each \(s_i\) gives a nonzero multiple of \(\alpha_i\). Thus a constant nonzero numerator already excludes \(v\); otherwise its unique root determines \(v\). Substitution into the three remaining affine values from (4) gives incompatible univariate equations in \(t\). The replay excludes only zeros of required \(\nu_i\), a zero linear coefficient in the just-separated case, and forbidden \(v=s_i\).

This excludes two late \(q\)-raws in every fixed orientation and for every \(q\) role, without assuming separate signed and invariant rows are always independent on a subset of a fibre.

## One later q-raw places all three exteriors before the other scores

There is now exactly one later \(q\)-raw and one later honest \(q\). Their values are proportional, with the same nonzero ratio for all the grade-six inputs and grade-seven advances supported after \(a\). As proved in the earlier cut, their effective signed weight \(H_q\ne0\). Count the earlier of these two physical sites as their one effective representative, and keep the other physical sites in order. This operation is valid for **this grade-six-to-seven argument**: lift an input by restoring the fixed ratio, project the true advance by taking the earlier member and dividing by its nonzero coefficient if necessary, and use the grade-seven \(\ell\)-relation to recover the honest advance. The resulting input-to-advance map is causal in that seven-site order; a later duplicate cannot contribute to an earlier read. We do not claim the merged tableau has order twelve or that a grade-eight vector satisfies the same pair relation.

There are four honest slots and three raws in the effective order. The three raw reflections are all distinct from the four honest reflected clocks, and all effective signed weights are nonzero. These are precisely the hypotheses for the degree-six-to-seven [three-exterior causal flag argument](../erk12-nineteen-protected-four-four-neutral-complementary-one-accessory-literal-complete/README.md#physical-11-and-12-must-both-be-raw). Its first-two-site exclusions use solely this causal order, compensated signed moment spaces, \(N^\top\) for the honest advance, and fixed-node calculations: the first two effective slots must be exterior. If the third effective site is honest, the [same argument, equations (2)–(5)](../erk12-nineteen-protected-four-four-neutral-complementary-one-accessory-literal-complete/README.md#the-first-two-raw-sites-force-two-quadratics-to-share-a-root) requires the two coefficient quadratics to have a common root *and* an affine eigenvector with a zero advance at that honest site. The published cubic gcd excludes it; relabel the other four honest nodes with this first one first, included among all fixed permutations checked there. Neither this cubic nor the preceding two-site checks use the special signed weights of the last two honest slots. Only the old, separate third-*raw* test used those weights; it is **not** transferred here.

Thus the first three effective sites are the three exterior raws. They are also the first three actual sites after \(a\): neither member of the \(q\)-pair can occur before its earliest effective representative. The only possible remaining chronology is the one stated. The new arithmetic for the two-late-\(q\) case is exact over the characteristic-zero fixed field (15 honest permutation orbits, four defective roles). This is a written and computational result, not a new Lean theorem or unrestricted stage bound.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B check.py | diff -u check.expected.txt -
