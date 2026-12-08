# M6-double live rank two with invariant fourth: complete exclusion using only the actual sixth and seventh degree banks

**Theorem.** There is no real ordinary lower triangular twenty-stage Runge–Kutta tableau of order fourteen with original rank tuple
\[
                 (e_6,e_7,e_8,e_9,e_{10},e_{11})=(13,15,17,18,19,20),
\]
zero reverse invariant core, live numerical \(q\)-pools, \(C(2)\), forward invariant dimension two, and invisible fourth \(F_4\subset U\). No restriction on the actual clean count inside this cell is imposed.

Together with the independent visible-fourth and non-\(C(2)\) rank-two exclusions, this closes the entire zero-reverse-core live rank-two cell of the M6 double. It does not exclude the remaining rank-three or nonzero-reverse-core cells, nor change the unrestricted real DIRK14 bound.

The adjacent M4-double invisible-fourth proof contains exact finite scalar/marked chronological arguments, but two particular monomial cases therein use a grade-eight scalar line which is not earned in the present tuple. Also a local grade-nine signed pairing used to find a mark at two early extras is unavailable. We replace all three dependencies below. In particular the proof here never assumes that \(q\) annihilates the whole of grade eight or nine, or that the grade-eight space is the clock closure of grade seven.

## 1. The common actual numerical interface, including its degree-four law

Use [the invariant-fourth structure and terminal card](../dirk14-width-twenty-marked-full-eleven-m6-corefree-live-rank-two-invariant-fourth-terminal-residue/README.md), in particular its first section and the actual card in §2. We have
\[
 F_4=U,\quad F_5=U+h\mathcal W(C),\quad
 \dim U=2,\quad \dim\mathcal W=2,\quad \mathcal W\subset\mathcal P_2,\quad
 F_6=U+h\mathcal P_3,\quad F_7=U+h\mathcal P_4 .
\]
Here \(\mathcal P_j\) consists of real polynomials of degree at most \(j\), \(C\) is the clock diagonal, and grades are rooted order minus one. Project along the earliest actual independent local pivots of \(U\) with \(\pi,E,\beta=\pi\mathbf1,g=\pi h,T=\pi AE\). This is a causal lower triangular numerical operator; \(\pi\) commutes with \(C\) and nonzero scalar bases are normalized one. The actual original first zero row is retained, with clock zero, base one and head zero; terminal is retained last, at clock one, base one, head zero. The actual local trace is full and spanned by \(\beta,g\), hence at most two peers at one clock. There are at least thirteen distinct live signed pools, each with a base-live representative; in particular enough distinct nonzero base-live labels precede the terminal for every prefix below.

The new physical mask characterization shows that \(U\) has exactly two distinct nonzero support clocks. Its literal joint-zero axis count is at least one. The only possible head-only retained residual is the chronological quotient of the genuine two-row ordinary-zero nonliteral signed kernel, with opposite nonzero signed weights, at the nonzero affine root of \(L\) in \(d=qL(C)\). There can be at most one such residual. Any base-live peer at this same clock must have nonzero raw ordinary weight: another joint-zero axis or another ordinary-zero dirty member would increase the local invariant rank beyond its earned count. But \(bh=qB(C)\) vanishes pointwise on the two original ordinary-zero dirty members with nonzero \(q\), so \(B\) vanishes at that clock. The true ordinary weight of the peer forces its head zero (also when it is an ordinary weighted clean). Thus a head-only residual's base-live peer is head-dead. An origin copy has base one, nonzero head by the full trace, and there is at most one origin copy.

For \(Jp(x)=\int_0^x p(t)\,dt\), the original degree-\(j\) scalar primitive error belongs to \(F_{j+1}\). The omitted \(U\)-correction belongs to \(AU\subset F_5\). Thus the following **actual** scalar and marked primitive laws hold:
\[
\begin{aligned}
 T(\beta p)-\beta Jp&\in g\mathcal W &&(\deg p\le4),\\
 T(\beta p)-\beta Jp&\in g\mathcal P_3 &&(\deg p\le5),\\
 T(\beta p)-\beta Jp&\in g\mathcal P_4 &&(\deg p\le6),\\
 T(g\mathcal W)&\subset g\mathcal P_3,\qquad T(g\mathcal P_3)\subset g\mathcal P_4.
\end{aligned}
\tag{1}
\]
For both marked laws take their actual grade-five or grade-six lifts; the omitted advance still lies in \(F_5\). The first, stronger degree-four law is important below. For any compensated input \(Y=\beta p-gR,\ p\in x\mathcal P_4,R\in\mathcal W\), the actual commutator \(\mathcal D Y=(CT-TC-T^2)Y\) belongs to \(g\mathcal P_4\) by (1), since \(xJ-Jx=J^2\). The actual terminal card on all nonterminal rows is
\[
                         gR_4=\beta xD,\qquad \deg R_4\le4,\qquad D=L_7'/56 .
\tag{2}
\]
At the actual weighted cleans it also holds because their clocks are fixed card roots and their heads zero. No ratio of individual head or signed weights is presumed at a paired label.

The numerical portions of the [old uninterrupted residual proof](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-two-uninterrupted-seven-nonzero-residual/README.md), [old first-five distinct-extras proof](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-two-first-five-distinct-extras/README.md), [old own-pair proof](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-two-first-five-complete/README.md), and [old one-early-extra proof](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-two-one-early-distinct-extra-complete/README.md) have exactly this interface, except the now stronger first law of (1). Their at-most-one-clean premise was used for attaining \(F_4=U\), not in their subsequent actual scalar/marked rank, card and moment comparisons. We use their exact numerical deductions, not the older tuple's grade-eight or grade-nine conclusions.

## 2. Replace every degree-five monomial scalar-line check by actual prefix moments

We first give the replacements independent of where the extras occur. A proper debut is the first retained base-live representative of a distinct nonzero clock. An extra is any other retained row besides the literal origin. In the distinct-next-clocks arguments of the cited proofs, the initial compensated cut has five distinct live-head witnesses besides origin. Full rank of the next two evaluations is impossible by the full degree-six scalar/marked rank test; hence there is a nonzero actual common-kernel match
\[
                         Y=\beta P-gR,\qquad P\in x\mathcal P_4,\quad
                           0\ne R\in\mathcal W
\]
zero through the full two-current-row prefix (seven selected rows besides origin). Its first two actual primitive comparisons are \(TY=\beta JP-gQ_3,\ T(CY)=\beta J(xP)-gQ_4\) with multiplier degrees three and four. \(\mathcal DY=0\) because its first five live witnesses have zero inputs and outputs. All extra clocks are roots of \(R,Q_3,Q_4,R_4\) by actual direct zero comparison or same-clock full local trace. A repeated nonzero proper label also forces \(P,JP,J(xP),D\) zero at that label.

The exact nonzero-residual finite-shape exclusions, after canceling the actual extra factors, use only (1),(2), including the original fixed quintic recurrence, the guard excluding an alleged dead proper head and the actual six/seven-selected-node moment argument. They therefore transfer unchanged. The same is true of the [old uninterrupted zero-residual root classification](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-two-uninterrupted-seven-complete/README.md) §1 and the distinct-extra proof's zero-residual reduced-affine root classification, excluding nonmonomial matches. Their nonmonomial and reduced-polynomial-head subcases use only scalar input degree at most six and marked degree at most three for the third clocked input when needed; no grade-eight scalar line is used there.

A rank-zero map on the initial two-dimensional cut in the uninterrupted-seven prefix gives a common affine factor \(G\) of the entire mark plane, \(\mathcal W=G\mathcal P_1\), and a scalar match \(H,G\) with \(\deg H\le4\), by §3 of the old nonzero-residual proof. That match has zero first residual. It is excluded by its affine nonmonomial classification or the full third primitive law with scalar degree at most six and marked degree at most three. For one extra after first five, the rank-zero map gives the same lower-degree reduction with \(G=x-\rho\), the actual extra factor; its effective monomial and third clocked comparison in the old distinct-extra proof similarly use only (1). When the earlier cut has four proper witnesses and one extra, the actual map has rank at least one whenever a further new proper debut is present (the scalar-only anchored hull). In the two-extra branch after first five, rank zero would force the whole mark plane to have two distinct roots, impossible in its dimension two. The remaining monomials therefore all have an actual rank-one pivot: the earliest current nonzero input of another compensated cut vector is actually explicit because that vector has zero quartic commutator. It is the sixth or seventh selected row after the literal origin.

Suppose now \(P=\kappa x^m,\ 1\le m\le5\), \(\kappa\ne0\), with zero first residual (including after canceling a paid extra factor). The first global primitive identity and zero commutator give
\[
                      TY=CY/(m+1),\qquad T(CY)=C^2Y/(m+2).
\tag{3}
\]
The terminal input is \(Y_s=\kappa\ne0\). At its first nonzero input the diagonal is zero by the actual commutator, so the first identity forces its clock zero. Thus \(R(0)\ne0\). No extra can be an earlier nonzero proper repeat, since that would make the nonzero-clock \(P\) vanish; no extra can be at origin. There can be at most one extra, a new nonzero head-only residual with \(R\) zero there. All proper heads are live by the actual monomial match, and all seven selected clocks are distinct and nonzero, with at most one head-only zero scalar summand. The actual explicit pivot is therefore nonzero-clock. This earns all the following moment support and normalization guards before dividing.

Normalize the pivot clock \(d\ne0\) to one and \(T\) by \(d\), write \(u_i\) for the normalized clocks through the explicit pivot, \(N=6\) or \(7\), \(H_N=\prod_{i=1}^N(x-u_i)\), and
\[
 n_k=\sum_{i=1}^N \frac{\beta_i u_i^{k+1}}{g_iH_N'(u_i)}
     =\frac1{\kappa d^m}\sum_{i=1}^N
                    \frac{u_i^{k+1-m}R(du_i)}{H_N'(u_i)} .
\tag{4}
\]
The equality includes a possible actual selected head-only row since its matched \(R\) is zero there. The literal origin is excluded with head and positive scalar inputs zero. Every scalar support weight at a proper label is nonzero. For \(N=6\) the barycentric row \(\ell_6\) with coefficients \(1/(g_i H_6'(u_i))\) annihilates \(g\mathcal P_4\); its image by \(T\) is supported on the strict earlier five selected nodes plus literal origin and annihilates \(g\mathcal P_3\). Thus its coefficients there are a scalar multiple of the prior five-node barycentric row. Testing exactly the positive scalar powers through six gives
\[
                        n_k/(k+1)=\theta(n_k-n_{k-1}),\quad1\le k\le6.
\tag{5}
\]
Here \(\theta\ne0\) by the at most six nonzero scalar support labels and their nonzero distinct-clock weights (six consecutive zero moments would be impossible by Vandermonde). For \(N=7\) the two barycentric rows \(\ell_7,\ell_7C\) have images supported on the prior six selected nodes plus literal origin. Their images annihilate \(g\mathcal P_3\); the two-dimensional nullspace on the six prior distinct labels gives, with no determinant assumption,
\[
\begin{aligned}
 n_k/(k+1)&=a(n_k-n_{k-1})+b(n_{k+1}-n_k),\\
 n_{k+1}/(k+1)&=c(n_k-n_{k-1})+e(n_{k+1}-n_k)
                         &&(1\le k\le6).
\end{aligned}
\tag{6}
\]
These are the original genuine low-bank moment arguments and do not require any other row to be explicit.

In particular every \(m=5\) monomial, for **any** mark degree at most two, is impossible already by (4)–(6). The partial fraction identity of \(1/H_N\) at zero gives
\[
                 n_3=-R(0)/(\kappa d^5 H_N(0))\ne0,\qquad n_4=n_5=0 .
\]
The two latter zeros are exact barycentric annihilation of the polynomial multipliers of degrees at most two and three. Equation (5) at \(k=4\) contradicts nonzero \(\theta n_3\). For (6) the index \(k=4\) gives \(a=c=0\); the second equation at \(k=3\) gives \(e=0\); the second equation at \(k=2\) now gives \(n_3=0\). Both alternatives are impossible. This replaces every use of the earlier grade-eight Taylor scalar-line check for \(m=5\).

For \(m\le4\) with affine or constant mark, the old third clocked law is in the full actual degree-six bank of (1); any extra root is paid by its actual zero output. It contradicts the two different diagonals at the first nonzero-clock \(Y\)-input, from (3) and the third identity. For a genuine quadratic mark and \(2\le m\le4\), the consecutive-zero moments and nonzero initial/leading moments of (4), as in §3 of the old uninterrupted zero-residual proof, exclude (5),(6), including an actual extra summand of zero. For the quadratic \(m=1,N=7\) branch that same proof obtains the derivative moment at one from (6), and the adjacent pair of terminal derivative moments of \(xD(dx)\) contradict strict Rolle. Its terminal sums use the same actual card (2) on all seven nodes; at an extra both matched multiplier and scalar summand are zero. These arguments also use no grade-eight primitive.

## 3. Replace the last quadratic monomial case by the actual implicit seventh row

It remains \(P=\kappa x\), genuine quadratic \(R\), with the sixth selected row explicit and normalized to clock one. The seventh selected row need not be explicit. The actual six-node (4) has
\[
              n^{(6)}_0=n^{(6)}_1=n^{(6)}_2=0,\qquad n^{(6)}_3=\eta\ne0 .
\]
By (5), \(\theta=1/4\) and \(n^{(6)}_4=5\eta,\ n^{(6)}_5=15\eta,\ n^{(6)}_6=35\eta\). Let \(z\) be the seventh actual normalized clock, distinct from all previous six, and \(H_7=(x-z)H_6\). The true monomial match is available on all seven selected live-head rows by the original cut. Thus (4) on the expanded hull is the sequence of partial fractions of \(R(dx)/(\kappa d H_7)\), which is the previous rational function divided by \(x-z\). Exact expansion at infinity gives
\[
 n^{(7)}_0=\cdots=n^{(7)}_3=0,\quad
 n^{(7)}_4=\eta,\quad n^{(7)}_5=(5+z)\eta,\quad
 n^{(7)}_6=(15+5z+z^2)\eta .
\tag{7}
\]
This includes an extra head-only row at its nonzero distinct clock with \(R=0\); if that row is seventh, the rational identity equally applies.

Instead of an unpaid third primitive, use the actual full seven-node barycentric row \(\ell_7\). It annihilates \(g\mathcal P_4\), so \(\ell_7 T\) annihilates \(g\mathcal P_3\) by (1). Causality, without any seventh explicitness, supports this image on the seven actual selected inputs plus literal origin. Its marked coefficient vector on the seven distinct clocks has the ordinary three-dimensional barycentric nullspace form
\[
                          (\ell_7T)_i g_i=\frac{A+B u_i+F u_i^2}{H_7'(u_i)}.
\]
The literal origin contributes no marked value and no positive scalar input. The actual scalar comparisons in (1) through degree six therefore give
\[
           n^{(7)}_k/(k+1)=A n^{(7)}_{k-1}+B n^{(7)}_k+F n^{(7)}_{k+1}
                                          \quad(1\le k\le6).
\tag{8}
\]
At \(k=3\), (7),(8) yield \(F=0\), and \(k=4\) gives \(B=1/5\). The \(k=5\) equation yields \(A=-n^{(7)}_5/(30\eta)\); \(k=6\) then requires \(n^{(7)}_6/\eta=(7/12)(n^{(7)}_5/\eta)^2\). Substituting the actual expanded moments (7) yields
\[
                              5(z-1)^2=0 .
\]
This contradicts \(z\ne1\), as the sixth selected clock is one and seventh is distinct. No inversion of \(5+z\), no scalar-line quotient, and no seventh-diagonal assumption was required. All conditions in this new argument are the actual sixth/seventh scalar and marked banks.

Consequently every distinct-current-clock monomial branch of the original uninterrupted-seven, first-five-distinct-extras and one-early-distinct-extra proofs is excluded in the present tuple.

## 4. The actual pair and single-extra chronologies

We record the unchanged parts of those numerical arguments to specify the full transfer.

* With the literal origin and first five proper debuts uninterrupted, all their heads are live by the four marked powers \(g\mathcal P_3\): at a first dead proper row, all its at most four earlier live-head taps vanish by the true Vandermonde read, and its two scalar powers \(x,x^2\) would give incompatible diagonals. Their compensated cut has dimension two (five independent anchored scalar matches). Each cut input has zero quartic commutator. If the next two retained rows have distinct clocks, the actual rank-two evaluation contradiction is exactly §2 of the old nonzero-residual proof (two proper debuts), or §1 of the old distinct-extras proof (one or two extras): two independent evaluation directions force both diagonals and their distinct-clock direct tap zero. The five-dimensional full degree-six scalar/marked family then has zero output there. Its primitive comparisons in the quartic marked space are incompatible with the respective proper interpolation rank and extra roots. In the two-proper case this forces an anchored polynomial head of degree at most three by successive clock multiplication and seven proper matches, impossible by the full degree-six law. When evaluation rank is at most one the resulting match and all actual residual/monomial alternatives have been excluded in §§2–3 above (two extra roots make zero-residual monomial impossible by the actual extra count).
* If instead the two next rows share a clock \(d\), they are the own-new-debut pair by full local trace and the at-most-one-head-only count. Section 1 of the old own-pair proof uses only the paid degree-five/six banks: if evaluation rank at the pair is at most one, the pair supplies a common nonzero root of \(P,JP,J(xP),D,R\). The affine effective residual identity, either zero (ordinary-root multiplicity and positive interval argument) or nonzero (fixed quintic with coprime primitive), excludes it. Otherwise both rows are actually explicit, and a zero direct tap contradicts the full degree-six primitive rank with the same-clock root. The two physical terminal-card consequences are \(D(d)=R_4(d)=0\). The exact pair terminal moment checks, §§2–4 of that proof, now apply with the same five earlier distinct live heads and actual scalar support: a dead base-live first peer gives the degree-five terminal quotient moment and its fixed polynomial coprime to \(D\); a live first peer gives the six-node barycentric one-row law and the actual head-cancelled exact scalar row on the six inputs, with affine mark reweight. Its normalized moments \(2/(k+2)\) through six force the fixed nonzero terminal integral at the \(D\)-root. The same algebra applies to a mixed head-only and dead base-live pair. These checks use no grade-eight information.
* With exactly one early distinct extra and first four proper debuts (the extra can be anywhere in this prefix), all four proper heads are live by the same at-most-four earlier live-head Vandermonde. The first five distinct live-head witnesses thus give the actual cut of the old one-early-extra proof. The degree-six full family zero through this prefix has dimension five (four proper checks and one genuine cubic mark root), injective scalar projection. When at least one of its next two distinct-clock rows is a new proper debut, the scalar-only hull makes evaluation rank at least one; rank two contradicts the five scalar dimensions by the extra-root primitive rank. The resulting finite-shape and zero-residual arguments have precisely the bank and moments of §§2–3. An own-fifth same-clock pair instead gives the same two-extra-root scalar/primitive common-root obstruction, hence both diagonals zero and nonzero direct tap, as in §3 of the old one-early-extra proof; its five earlier distinct heads (four proper and extra) pay the exact same pair terminal moment tests with zero scalar summand at the extra. Finally if both next rows are further extras, §4 of that proof uses only the zero commutator of the scalar-only hull, the cubic primitive law and full-degree-six interpolation. Three distinct extra roots bound the quartic multiplier rank to two, and a nonzero scalar kernel of the projected three-dimensional primitive comparisons must have \(Jp=\kappa x^2V_5\). Then \(p\) is nonzero at every first-four proper label, so none of the three extras can be a proper repeat; the at-most-one origin copy and at-most-one head-only residual permit only two. This also transfers without grade eight.

All stated numerical root, rank and finite arithmetic subarguments are the cited already checked portions. Their selected chronology, exact scalar input degrees, marked read degrees and live/head-only flags have been earned by §1. The only previous parts using an unavailable grade-eight scalar line were replaced in §§2–3.

## 5. Complete early chronological dispatch with a new actual two-extra mark

It remains to show that these numerical prefixes are exhaustive, and to handle two extras before fourth without the unearned \(q\)-pairing of a grade-nine product.

Use §§1–2 of the [old complete invisible-fourth chronology](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-two-invisible-fourth-complete/README.md). They use only the three scalar primitive detectors and causal full local trace in (1). In detail, before the fourth distinct proper debut, \(p\in xV_3\mathcal P_2\) is a three-dimensional scalar family with zero inputs on the entire strict prefix. Its three scalar primitive values at the first three proper clocks are independent by their double-root test, so all three proper heads are live. Any extra distinct clock supplies a root to every quartic scalar primitive multiplier. Thus there are at most two extra clocks before fourth. A completed proper same-clock pair before fourth is impossible: combine the actual two rows to base one, head zero; the exact full scalar functional at their shared nonzero clock \(d\) uses at most three accessible nonzero proper labels. The polynomial \(x(x-d)\prod_{\eta\ne d}(x-\eta)^2\) over the other accessible proper labels has degree at most six, vanishes at all accessible scalar inputs, and has nonzero integral from zero to \(d\) by fixed sign on that interval. Contradiction. Hence any extras there are an origin copy and/or a new head-only clock. If none occurs before fourth, a first proper repeat before fifth is also impossible by the old §2 marked pooling proof: the actual repeated-clock pair supplies an exact scalar row and kills four marked powers; the four live-head labels imply singleton taps off the repeated clock zero, making the two positive scalar primitive powers incompatible.

Thus either the first five proper debuts are uninterrupted, or there is one distinct extra up to the first-four-debut prefix, or there are two distinct extras before fourth. In the one-extra case all first four proper heads are live by the four-marker Vandermonde, in particular fourth cannot be a dead base-live peer of the earlier head-only residual. Section 4 has already excluded the first two possibilities.

In the last possibility the extras before fourth are exactly an origin copy and an actual new head-only residual at \(\rho\ne0\), distinct from the first three proper clocks. The strict fourth prefix has five distinct live head clocks, besides literal origin. The old proof obtained \(\mathcal W=(x-\rho)\mathcal P_1\) by a grade-nine \(q\)-pairing. This is **not** used here. Instead take the actual scalar degree-four polynomial \(p=xV_3\). Its actual input vanishes throughout this prefix, so its actual output vanishes too. The first law of (1), at this precise degree, gives a true \(R_*\in\mathcal W\) with \(-\beta Jp=gR_*\) on the prefix. At the two extras the scalar primitive term is zero, hence \(R_*(0)=R_*(\rho)=0\) by their live heads. The mark is nonzero: otherwise \(Jp\) would have double roots at zero and each proper clock (its derivative \(p\) vanishes there), impossible in degree five. Thus the true mark plane contains the entire line
\[
                              \mathbb R x(x-\rho).
\tag{9}
\]
This is exactly its intersection with polynomials vanishing at both actual extra clocks. We need no common root for the rest of the mark plane.

The compensated degree-five cut zero throughout the strict fourth prefix now has dimension three, with its scalar-only plane \(xV_3\mathcal P_1\) and onto mark line (9) by anchored scalar interpolation at three proper clocks. Every such cut vector has zero quartic commutator by the five distinct earlier live heads. The full degree-six scalar/marked family zero on that prefix has dimension five (three proper checks and two genuine cubic mark roots) and injective scalar projection because a cubic mark vanishing at all five distinct live-head clocks is zero.

The next row is fourth proper, and no third extra can precede it. If the following row is a distinct fifth proper, the two evaluations on the cut have rank two by the scalar-only plane. If it is a distinct-clock repeat of a first-three proper label, its unequal-head comparison detects the nonzero mark \(x(x-\rho)\) there, independent of the fourth proper scalar evaluation. These are the only distinct-next-clock possibilities: the one origin copy and one head-only residual are already present (a new base-live peer of the head-only label counts as its first proper debut). Rank two forces both diagonals and the distinct-clock tap zero. The true five-dimensional full family therefore has zero primitive outputs through both next rows. In the two-proper case scalar primitive interpolation at five nonzero labels has kernel dimension one, whereas the quartic mark has the two earlier roots, hence rank at most three. In the repeat case scalar interpolation has kernel dimension two on four proper labels, and the extra repeat makes the quartic mark have three distinct roots, rank at most two. Both give rank plus kernel at most four, contradiction. If fourth itself is the dead base-live peer of the earlier head-only extra, the full local trace gives the same zero scalar and marked evaluations without dividing its head.

The only remaining two-extra chronology is fourth immediately followed by its own same-clock pair. Their new clock \(d\) is distinct from the first three labels, zero and \(\rho\), since a third row at a label violates local trace. Both bases one, unequal heads. The two cut evaluations have full rank by the nonzero scalar-only value at \(d\) and the mark (9)'s nonzero value there. Both actual diagonals zero; if direct tap zero, the full degree-six five-dimensional family again has zero primitive outputs through both. The quartic multiplier would have the three roots \(0,\rho,d\), rank at most two, while primitive evaluation on the four distinct proper labels has kernel dimension two. Contradiction. Thus the actual tap is nonzero. The two peer card yields \(D(d)=R_4(d)=0\). There are exactly five strict earlier distinct live-head inputs besides literal origin, namely three proper and the two actual extras. The fixed-terminal pair tests of the old own-pair proof apply precisely as in §5 of the old complete invisible chronology: a dead first peer has the exact scalar degree-six bank and five-node marked nullspace, with its nonzero coefficient guarded by the nonzero scalar primitive on \(x\); a live first peer has the actual six selected live-head inputs with at most four nonzero scalar weights, so its one-row coefficient is nonzero by six-test Vandermonde and the exact head-cancelled pair row yields the affine reweight. Both extras are included in the true terminal sums with their zero scalar weights; their matched terminal multiplier on the card is zero. This gives the same fixed \(D\) versus terminal-polynomial coprimality contradiction, not an assumed pair cardinal or unearned graded advance.

Every possible early chronology is therefore excluded. The proof used only previously checked scalar/marked finite and pair calculations, the actual low physical mask/head-only ledger, the replacement implicit-seventh relation (8), and the actual degree-four mark in (9). In particular it is valid regardless of the additional independent grade-eight direction in the M6 double. This completes the scoped invariant-fourth exclusion.

## Replay

The shared verifier checks the two actual low/terminal structural and inherited numerical banks and their directly invoked endpoint manifests. The replacement moment identities and degree-four mark recovery are exact mathematical arguments, with no new floating-point or Lean-native whole-tableau certificate. No unrestricted stage lower bound is changed.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
