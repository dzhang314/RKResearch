# M4-double live core-free: complete forward invariant rank-three exclusion

**Scoped theorem.** There is no real ordinary width-twenty lower-triangular order-fourteen tableau in the original rank tuple
\[
                    (e_6,e_7,e_8,e_9,e_{10},e_{11})
                         =(13,15,16,17,19,20)
\]
with zero reverse invariant core, \(C(2)\), live numerical \(q\)-pools, and maximal forward clock-invariant part \(U\subset F_6\) of rank three. This includes the previously open genuinely visible fourth-space with two nonterminal weighted cleans.

The result strengthens the [invariant fourth-space missing-refund exclusion](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-three-missing-refund-complete/README.md) by removing its hypothesis \(F_4\subset U\). The key is that the numerical chronology does not actually require the scalar part of the genuine combined degree-five cut to be evaluation at one clock. A general linear cut suffices. Other forward invariant ranks, zero-pool and other rank-window cases remain separate; there is no unrestricted stage-count increase.

## 1. Re-earn a general linear cut for a visible fourth-space

Use the [M4 common flag](../dirk14-width-twenty-marked-full-eleven-m4-corefree-low-products-nine-zero-regular-singleton/README.md) and its genuine \(C(2)\) bands. In rank three,
\[
                F_6=U+h\mathcal P_2,\qquad F_7=U+h\mathcal P_3,\qquad
          F_4\subset U+\mathbb Rh,\qquad F_5\subset U+h\mathcal P_1.
\]
These are original true pure spaces. The numerical head powers through degree three are independent modulo \(U\). The literal first origin and marked terminal are retained. In the true earliest-pivot invariant projection along \(U\), write
\[
                    \pi,\quad E,\quad Q=I-E\pi,\quad T=\pi AE,\quad
                                   \beta=\pi\mathbf1,\quad g=\pi h
\]
as in the anchored-cut proof, with nonzero bases normalized to one by a clock-commuting diagonal similarity.

If \(U\subset F_5\), the [full-refund rank-three proof](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-three-full-refund-complete/README.md) already excludes the chart, without assuming its fourth-space form. If \(F_4\subset U\) but \(U\not\subset F_5\), then \(f_4\ge2\) and \(\dim U=3\) force \(\dim F_4=2\), and \(CF_4\subset F_5\) forces \(F_4\) invariant (otherwise \(F_4+CF_4=U\subset F_5\)). This is precisely the invariant fourth-space missing-refund exclusion already proved. Thus we need only \(F_4\not\subset U\).

By the visible quartic reduction in the common flag, this latter case requires two nonterminal weighted cleans, the literal origin and a fixed proper Lobatto root. Its rank-one nonzero projection \(\pi F_4\) spans \(g\). Choose a true \(f\in F_4\) with \(\pi f=g\), using the harmless common scaling of the head. Then \(f,Cf\in F_5\). Consequently for every affine polynomial \(R\) there is an actual lift
\[
                             f_R=fR(C)\in F_5,\qquad
                                  \pi f_R=gR(C).
\tag{1}
\]
In particular the whole two-dimensional numerical affine moving plane is available. We do **not** assume that \(F_5\cap U\) is invariant, that it has rank two, or that \(g\) has an untwisted literal zero reinsertion.

The true numerical scalar and marked laws are
\[
 \begin{aligned}
 T(\beta p)-\beta Jp&\in g\mathcal P_3,&\quad&\deg p\le6,\\
 T(g\mathcal P_2)&\subset g\mathcal P_3,&&Jp(x)=\int_0^x p(u)\,du .
 \end{aligned}
\tag{2}
\]
Indeed the omitted correction lies in \(AU\subset F_7\), and the scalar or marked original error lies in \(F_7\) at these degrees. For \(p\in x\mathcal P_4,\ R\in\mathcal P_1\), the true numerical input \(Y=\beta p-gR(C)\) satisfies the exact decomposition
\[
       TY-\beta Jp
       =\pi\big(Ap(\mathbf c)-(Jp)(\mathbf c)-Af_R\big)
                     -\pi A Q\big(p(\mathbf c)-f_R\big).
\tag{3}
\]
By (1) the first term lies in \(\pi F_6=g\mathcal P_2\); the second lies in \(\pi F_7=g\mathcal P_3\). Let \(\ell(p,R)\) be the cubic coefficient of the right side's unique numerical head polynomial (not a pointwise ratio at a head). This is a general real linear functional on the seven-dimensional parameter space \(x\mathcal P_4\oplus\mathcal P_1\). Its zero set is exactly the genuine improved combined primitive condition
\[
             TY-\beta Jp\in g\mathcal P_2 .
\tag{4}
\]
It may a priori vanish identically. No condition of the form \(p(\sigma)=\xi(R)\) is needed.

For every input on this cut, its actual commutator
\[
                                 (CT-TC-T^2)Y\in g\mathcal P_3
\tag{5}
\]
follows from (2)–(4): the first error is quadratic, \(CY\) has scalar degree at most six and marked degree at most two, and \(xJp-J(xp)=J^2p\). These are precisely the numerical hypotheses spent in the subsequent rank and pivot arguments.

All other necessary numerical data hold without the invariant-fourth hypothesis:
* The literal first origin has beta one and head zero. The retained terminal has beta one, head zero, clock one and zero last column. The local retained trace is full and spanned by \(\beta,g\), with at most two rows at any label, each zero-base row head-live, and unequal normalized heads at every base-live pair. These follow from the genuine \(E_7\) band and prohibition of a clock-local annihilator in \(q\mathcal P_4\), with the many distinct dirty \(q\)-pools.
* There are at least twelve distinct nonzero dirty base-live labels, hence all finite prefixes used below exist and precede the terminal where stipulated. In the two-clean case, fourteen retained dirty coordinates contain at least thirteen base-live dirty labels by the local nonzero \(q\)-pool pairing. This pays the at-most-one original zero-base residual count independently of \(F_4\).
* The true terminal card is \(gR_3=\beta xD\), \(\deg R_3\le3,\ D=L_7'/56\), on nonterminal dirties. At each actual weighted clean its head is zero, and the proper clean has a fixed proper \(D\)-root clock, so the same card holds there. The ordinary-zero dirty carrier with a zero-base residual forces any base-live peer to have dead head, by the anchored-cut argument using the true \(b\odot h\in q\mathcal P_4\); this argument does not require full refund or an invariant fourth-space.
* The genuine grade-eight projected strip \(g\mathcal P_4+\beta\mathbb R S_0,\ S_0=L_6+L_7\), is the same as in the anchored-cut proof: \(E_8=E_7+CE_7=\mathcal P_7(\mathbf c)+U+h\mathcal P_4\) after using the terminal scalar card, and \(U+h\mathcal P_4\subset F_8\). The remaining scalar pure components are zero at origin and orthogonal to \(\mathcal P_5\) by the true grade-thirteen pairing, yielding this one scalar line. At proper repeated labels the actual card or clean role gives \(D=0\), and \(S_0\ne0\) there. This is independent of the fourth-space or fifth-refund form.

The above re-earns every genuine flag, numerical bank, local role and scalar-card assumption needed below for the remaining visible-fourth chart. The argument also allows a general linear combined cut in the previous invariant-fourth chart.

## 2. Uninterrupted sextets require no evaluation cut

For clarity we audit the scope transfers, rather than asserting that a theorem about a special cut automatically applies.

The [one-cut interpolation proof, §3](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-three-one-cut-interpolation/README.md) starts from the seven measurements consisting of the six proper input values and the single linear cut. It is valid for any \(\ell\) as in (4): full rank gives pairs with prescribed fifth/sixth input values and cut zero, so (5) with four earlier distinct live heads forces both diagonals and their intervening tap zero. The five-dimensional degree-six scalar/marked family zero on first four then gives a scalar primitive rank exceeding the cubic head rank. If the seven measurements have rank deficiency, their kernel projects injectively to the affine mark plane. If it has dimension two, both constant and \(x\) marks occur, and their anchored scalar matches satisfy \(P_1=xP_0\) by the six proper roots and origin, making \(\deg P_0\le4\). The proof's constant-mark monomial and global commutator obstruction uses only the actual match \(\ell(P_0,1)=0\), full laws (2), and true positive scalar/pure pairing. These premises hold by (3)–(5), and rule out the two-dimensional kernel. Thus the unique matching \(P,R\) is earned for our arbitrary linear cut. No special early-rooted-cut assertion of that packet's §2 is imported.

The [degree-five matching restriction](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-three-degree-five-match/README.md) uses this actual compensated match, the genuine quadratic and cubic primitive comparisons and the fixed terminal card at the first six witnesses. Its monomial-head obstruction, low-degree matching scalar restrictions and nonzero affine common-root mismatch use no scalar cut-clock position or later evaluation relation. In particular its §§1–3 force \(\deg P=5\). Its §4 forces any nonzero common affine root of \(P,R\) to be one of the six donors with actual exceptional mismatch \(g_\rho\ne(P/R)(\rho)\); the additional sentence there about a later equal-profile peer is not needed.

Now apply §§1–4 of the [uninterrupted arbitrary-cut dispatch](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-three-uninterrupted-cut-dispatch/README.md). Its decisive identities are
\[
 R JP-P Q_2=\alpha xV_6,\quad
 R J(xP)-P Q_3=(\delta x+\epsilon)xV_6,\quad
 P R_3-xDR=(\gamma x+\zeta)xV_6 .
\]
They follow by six proper roots, origin, and actual zero-prefix primitive images and terminal card, not by any seventh cut-peer root. Its zero-residual exclusions, common-root recovery by exceptional actual head, affine-root-at-zero recurrence, finite \(P=xF_j\) shapes, and explicit-fifth obstruction therefore all apply. When first five plus cut has rank six, the fifth is made explicit by its true compensated commutator; this uses only linear rank, not the scalar cut form. Since an explicit fifth is impossible by the finite shape/moment proof, that first-five+cut rank is five. The already earned first-six+cut rank six then gives a true pivot making sixth explicit. The optional equal-profile localization of that packet's §5 is not imported.

Finally the [uninterrupted complete proof](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-three-uninterrupted-complete/README.md) uses precisely this fixed shape, actual match, true explicit sixth, (2)–(5), and actual first-six prefix. Its six-node moment argument is independent of the cut form. The resulting absolute sixth clock one and global first-nonzero matching residual contradiction use the exact primitive identities and actual terminal/clock-local trace already earned. It excludes every uninterrupted sextet for the general linear cut.

## 3. First-four-uninterrupted prefixes: the one place where an evaluation argument is replaced

The [first-four interposition rank test](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-three-first-four-interpositions/README.md), §1, uses the dimension-three parameter subspace \(\mathcal K\) zero at the first four proper witnesses, its onto affine mark projection, and its one-dimensional scalar-only line \((xV_4,0)\). It proves that the first two subsequent evaluations, when independent on \(\mathcal K\) and at distinct clocks in the specified extra/normal roles, cannot have rank two on \(\mathcal K\cap\ker\ell\). The proof is (5)'s two explicit pivots and zero direct tap, followed by the five-dimensional degree-six scalar rank contradiction with the extra-root reductions of the cubic multiplier. It uses only that \(\ell\) is linear and imposes at most one condition. Thus \(\ell|_{\mathcal K}\) is nonzero and must vanish on the common kernel of those two evaluations.

When there is an earlier proper duplicate and a fifth debut, its §2 uses the nonzero compensated match from this common kernel, the duplicate affine root, actual zero primitive values and terminal card, and canceled identities on five proper nodes to give the finite shape/common-root gcd contradiction. No evaluation form of the cut is used. Likewise the [sole distinct extra/fifth completion](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-three-distinct-extra-fifth-complete/README.md) uses that same common-kernel consequence in the origin/new head-only roles. Its five/six-selected-node moment derivations, explicit pivot, monomial/finite shapes and global endpoint contradiction use only actual matching, (2)–(5), and the scalar support and local trace already paid here. The [own-fifth pair completion](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-three-own-fifth-pair-complete/README.md) splits by the pair evaluation rank on the cut, giving either its canceled finite shape gcd contradiction or both true explicit rows and the actual two physical taps. Its mixed-pair moment/terminal determinant and live-pair grade-eight/refunded comparisons depend only on (2)–(5), local roles, true terminal/grade-eight strip and selected pivots. All transfer unchanged.

For the two-extra case the rank restriction has a particularly useful form. Both extra evaluations on \(\mathcal K\) are nonzero affine evaluations at their distinct clocks, so their common kernel on \(\mathcal K\) is precisely the scalar-only line \((xV_4,0)\). Hence we obtain directly
\[
                              \ell(xV_4,0)=0.
\tag{6}
\]
The old first-four complete proof inferred from this an early scalar cut-clock position, then used that position to choose a nonzero affine mark whose matching scalar interpolants pass the combined cut. We replace that step as follows.

By (6), \(\ell|_{\mathcal K}\) factors through the onto affine mark projection, since its scalar-only kernel is exactly that one line. This gives an actual linear functional \(\zeta\) on the two-dimensional affine mark space, so choose a nonzero affine \(R_*\) with \(\zeta(R_*)=0\). For every anchored scalar polynomial \(p\) of degree at most five interpolating \(gR_*(C)\) at all four proper witnesses, its pair \((p,R_*)\) belongs to \(\mathcal K\), and therefore
\[
                                \ell(p,R_*)=0 .
\tag{7}
\]
This is precisely the selected compensated law used in that proof, now earned for a general linear cut.

Use the [first-four complete proof, §§1–3](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-three-first-four-complete/README.md) with (6) instead of the early cut-clock statement and (7) instead of the early evaluation choice of \(R_*\). Its genuine scalar commutator for \(xV_4\), actual fifth explicitness, two-root grade-six effective-head kernel, fixed Jacobi profile and actual fifth clock one use (6) and the full degree-six/marked laws alone. Its two visible/silent compensated mark comparisons use precisely (7). All fixed-card moment/determinant premises, support restrictions, and the at-most-one zero-base count are paid in §1. Thus its two-extra exclusion also holds for arbitrary \(\ell\).

These cases exhaust the first two retained rows after an uninterrupted first four: two further proper debuts, one extra and one proper debut at distinct clocks, their same-clock pair, or two extras. Therefore all first-four-uninterrupted prefixes are impossible.

## 4. Early prefixes and the last same-clock fourth pair

The [early distinct interpositions proof](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-three-early-distinct-interpositions-complete/README.md), §1, earns its initial first-three live proper witnesses and the at-most-one early extra, with distinct live head, before fourth, using only the full cubic law (2) and actual local trace. It uses no improved scalar cut. In its early \(\mathcal K\), defined by zero inputs at the strict fourth prefix, the generic linear combined cut leaves the zero commutator property (5) on the four earlier distinct live-head clocks.

For fourth and fifth with no second extra, the rank-two case of its §2 is again the distinct-clock two-pivot/tap argument, and the lower rank gives an actual affine match on the cut. The canceled finite identities, actual proper head liveness, selected explicit pivot and barycentric moment/global residual contradiction use no scalar evaluation geometry. Thus this early sole-extra case transfers unchanged.

For a second extra immediately after fourth at a different clock, its §3 directly proves the common kernel scalar input \(p_0=xV_4,\ R=0\) is on the cut, by the same rank test. The subsequently stated early cut clock is not used: its entire two-extra Jacobi profile relies only on this actual scalar cut, its commutator, and the genuine effective-head degree-six kernel. Its §4 chooses a nonzero actual compensated pivot on the two-row evaluation span by linear rank; its one/two-row barycentric moments give the explicit pivot clock one contradiction. None of these comparisons uses a scalar cut evaluation. Therefore the early second distinct extra case is excluded.

The sole remaining chronology is an early extra followed by the fourth's own immediate same-clock pair. The [missing-refund completion, §§1–3](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-three-missing-refund-complete/README.md) requires only its actual linear cut in the rank argument. If the common kernel scalar \(p_0=xV_4\) lies on that cut, its scalar commutator and two-extra effective-head kernel immediately contradict the copied proper clock. Otherwise the rank-two map on the cut makes both pair rows explicit, and the full scalar primitive rank argument forces the direct tap nonzero and the first proper head live. Their true local trace, dead-peer property and terminal card then give its two base-live unequal-head rows at a proper \(D\)-root. Its exact affine moment reweighting and fixed Radau terminal remainder contradiction need no cut form after those actual pivots. These premises have all been paid in §1. Thus this last same-clock branch transfers unchanged.

Every retained prefix in the visible-fourth rank-three chart is now excluded with the actual arbitrary linear cut. Together with the already excluded full-refund and invariant-fourth missing-refund cases, this proves the stated complete forward invariant rank-three exclusion.

## Replay

This final transfer adds no new large arithmetic. It reconstructs the general combined cubic-coefficient cut from true original grades, verifies the precise numerical hypotheses and replaces the only used scalar-evaluation inference by linear descent through the affine mark plane. All named exact finite endpoint computations are inherited with their explicit guards, and the shared verifier checks their pinned manifest entries. No whole-tableau Lean certificate or unrestricted bound upgrade is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
~~~
