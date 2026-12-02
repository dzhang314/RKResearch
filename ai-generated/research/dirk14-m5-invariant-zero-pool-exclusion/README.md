# Real DIRK14 width 19: no invariant \(k=1,z=2\) chart with all numeric \(q\) pools zero

Use the real width-19, terminal-one C(2) ordinary DIRK \(M_5\) chart
\[
  (\dim E_7,\ldots,\dim E_{11})=(14,15,17,18,19),\qquad
  (\dim U_r,\dim U_f)=(1,2),\qquad F_4=U_f .
\]
The common genuine low bands and literal endpoints are as in the [reverse normal form](../dirk14-m5-reverse-core-zero-pools/README.md). Suppose the **nonzero actual head** \(q\) has zero physical sum at **each** numeric clock. No such tableau exists. Both initially visible and invisible reflected cubics are covered. This does not treat escaping \(F_4\), a different rank opening, or the unrestricted real stage bound.

## 1. True invariant masks and the saturation of \(F_5\)

Write \(G=xD,\ D=L'_7/56\), and let \(A\) and \(C\) be the original chronological matrix and clock diagonal. The common bands here give the genuine
\[
 \begin{gathered}
 F_6=U_f\oplus w\mathcal P_2,\quad F_7=U_f\oplus w\mathcal P_3,\quad
 E_8=\mathcal P_7(c)\oplus U_f\oplus w\mathcal P_4(c),\\
 M_4\subset U_r+q\mathcal P_1,\quad M_5=U_r\oplus q\mathcal P_2,\quad
 M_7^0=U_r\oplus q\mathcal P_4,\quad
 B_\infty=\operatorname{Ann}U_r=\mathcal P_7(c)\oplus U_f\oplus w\mathcal P_7(c).
 \end{gathered}
\]
Here \(B_\infty\) is initially the numerical clock closure, not yet a claimed true \(E_{10}\). Its direct band has at least eight \(w\)-supported labels. The genuine pure components vanish at both literal endpoints through \(F_7\). The actual terminal relation is \(e_s=G(c)+u_s+wS(c),\ u_s\in U_f,\ \deg S\le3,\ c_s=1,\ Ae_s=0\), and \(q_s=0\).

First, \(U_f\) is a coordinatewise algebra. Split it into its clock-local summands by \(C\)-invariance. The product of two same-clock local members is genuine \(F_8\) from \(F_4=U_f\), and is endpoint-zero. Its sole possible scalar leak in \(E_8\) is \(H_8=L_6+L_7\) (the real scalar moments through degree five and the original origin value); its terminal zero kills that coefficient. A remaining \(w\mathcal P_4\) term vanishes on at least seven other head labels by the local \(w\perp U_f\), so the product lies in \(U_f\). Distinct-clock products are zero. A finite real coordinate algebra of dimension two of this form has two disjoint nonzero literal indicators \(H_1,H_2\) supported at their respective clocks: interpolate the distinct nonzero evaluation characters of the algebra with zero constant term (clock locality follows from the invariant decomposition). Neither contains a literal endpoint.

The zero-pool argument also gives the raw necessary support without assuming any local ordinary positivity. For a clock \(r\) with raw \(q|_r\ne0\), if its \(qw\) pool vanished, the local \(q|_r\) would kill \(1,w,U_f\) and hence all of \(B_\infty\), making it a member of \(U_r\); it is locally orthogonal to \(U_r\), a contradiction. The true \(q\mathcal P_4\) pairings with \(w\mathcal P_2\subset F_6\) kill the \(qw\) moments through degree six. Vandermonde gives **at least eight** distinct genuinely raw \(q\)-supported clocks, each with nonzero \(qw\) pool. Pair the terminal equation on each such clock: its raw \(q\)-pool is zero, it kills the local \(U_f\) term, and \(q_s=0\); thus \(S(r)(qw)_r=0\). With \(\deg S\le3\) this proves
\[
                                 S=0.                               \tag{1}
\]

Both true \(bH_i\) lie in \(M_4\). Their support is one clock, so their \(q\)-part in \(U_r+q\mathcal P_1\) must vanish on at least seven other raw \(q\) clocks (local orthogonality), hence is zero. Thus \(bH_i\in U_r\) and both mask ordinary sums are zero. There is an unmasked nonterminal nonzero clock, and indeed at least two distinct nonzero unmasked clocks with the literal terminal allowed: otherwise a square \(x^2\) or \(x^2(x-a)^2\) on the at most one nonzero unmasked clock contradicts the exact real scalar moment (mask sums zero). At the first actual nonzero clock \(a\), C(2) gives \(h=a^3/6\ne0\) for \(h=Ac^2-c^3/3\in F_3\), so that row is on a mask. At the first unmasked nonzero row both \(h\) and \(Ah\) vanish, since \(F_3\subset F_4=U_f\) and \(Ah\in F_4\). If only one nonzero clock \(a\) had occurred earlier, every previous row at \(a\) has that same \(h=a^3/6\), and all previous zero rows have \(h=0\) (use the same two scalar tests). The equation \(Ah=0\) kills the tap sum to those earlier \(a\)-rows. With its own nonzero clock, the unmasked row would then require its diagonal to be both \(c_i/2\) and \(c_i/3\). Hence the two masks have both appeared, on **distinct nonzero clocks**, before any unmasked nonzero row.

For clarity, the invariant-quartic outgoing gain here needs no numeric \(q\)-visibility. Let \(a,b\) be the first two distinct nonzero unmasked debuts and set \(p=x(x-a)(x-b)T(x)\), \(\deg T\le1\). The actual vector \(p(c)(H_1+H_2)\) lies in \(F_4\), and agrees with \(p(c)\) through both debuts inclusive. Subtract the true pure degree-five error from its \(A\)-image: the resulting \(F_5\) reads at the two unmasked rows are \(Jp(a),Jp(b)\), where \(Jp(x)=\int_0^x p\). If both vanish, \(Jp\) has double zeros at \(0,a,b\) and degree at most five, so \(T=0\). Thus \(F_5/U_f\) has rank at least two, and the genuine backward cap \(F_5\subset U_f+w\mathcal P_1\) gives equality:
\[
                  f_5=4,\qquad w,Cw\in F_5 .                         \tag{2}
\]
No sign was imposed on any individual physical \(b_i\).

## 2. Off-grid overlap, literal count, and the two ordinary zeros

By (1), every preterminal row at a clock not in \(G^{-1}(0)\) lies on one of the two masks: \(u_s=-G(c)\) there. At clock \(1\) this speaks only about the preterminal rows; the literal terminal stays separate. All ordinary numeric pools off the eight-node Lobatto grid therefore vanish by the actual mask sums, and the true exact scalar quadrature gives the fixed positive **numeric** pools \(\beta\) there. There are only seven \(G\)-roots, so some raw \(q\)-supported \(\tau\notin G^{-1}(0)\) exists. Let \(H\) be its full nonterminal mask and \(K\) the other mask, at clock \(\sigma\ne\tau\). The actual \((qw)_\tau=q(Hw)\ne0\), with no contribution from the literal terminal if \(\tau=1\). In particular \(H\) really overlaps \(w\).

The vector \(Hw\) is genuine \(F_9\) by (2). Also \(Hw\in B_\infty\) even before identifying \(E_{10}\): numerically it is the \(C\)-clock selector of \(\tau\) times \(w\), since only the potential literal terminal is omitted and its \(w\) is zero. Thus it kills \(U_r\). If the genuine \(d\in M_3\subset U_r+\mathbb Rq\) were visible, its true \(M_3\)-pairing would force \(q(Hw)=0\), contradiction. Therefore \(0\ne d\in U_r\), so
\[
                       E_{10}=\operatorname{Ann}d=B_\infty .
\]
It is a literal class algebra: it is \(C\)-invariant and generated in its displayed linear band by \(1,c,U_f,w\); the only new products \(H_iw,w^2\) are actual \(E_9,E_{10}\) by (2), and the masks are already an algebra. Thus any product remains in \(B_\infty\). Interpolation in a unital finite coordinate algebra makes it precisely the values constant on its equality classes. It has dimension eighteen, so exactly eighteen such literal classes, one extra physical copy. At fixed numerical clock and fixed mask membership, different classes are precisely different \(w\)-values, and the local restriction lies in the two-dimensional trace \(\operatorname{span}(1,w)\). In particular it has at most two classes of that type (their literal indicators are in the class algebra).

The actual \(M_4\) now has the form \(U_r+\mathbb R(qL)\) for nonzero affine-or-constant \(L\). On \(Hw\in E_9\) its coefficient satisfies \(L(\tau)q(Hw)=0\), so \(L\) is affine with sole root \(\tau\). On the other genuine grade-nine mask product this similarly gives \(q(Kw)=0\), since \(L(\sigma)\ne0\). If \(\sigma\notin G^{-1}(0)\), it cannot be raw \(q\)-supported: all its nonterminal rows then lie on \(K\), so its \(qw\) pool would be zero, also for \(\sigma=1\) with the literal terminal split off. Hence the raw \(q\)-supported clocks are **exactly** the seven \(G\)-roots and \(\tau\).

At each fixed \(G\)-root \(r\) the unmasked \(q\)-pool is zero and its \(qw\) pool nonzero. This is immediate if there is no mask there. At \(r=\sigma\) subtract the actual masked reads \(q(K)=0\) and \(q(Kw)=0\); the first is a genuine \(q\) read of a true \(F_4\) indicator. Thus there must be at least two unmasked amplitude classes at every \(G\)-root. At \(\tau\), the entire mask \(H\) has zero \(q\)-pool but nonzero \(qw\)-pool, so it too uses at least two classes. The other mask uses at least one more, and the literal terminal one more, even if it shares an off-grid numeric clock. These are disjoint counting categories, giving
\[
                    7\cdot2+2+1+1=18
\]
slots, all saturated. Consequently there are exactly two unmasked classes at each \(G\)-root, exactly two on \(H\), and exactly one on \(K\), no other classes. The two \(H\)-amplitudes are nonzero by \(w\perp H\) and their distinctness; their two signed class \(W\)'s are opposite and nonzero by their exact pool reads. On the single \(K\)-class \(w\) is constant and hence zero by \(w\perp K\). This proves actual overlap at just one mask, using counts rather than a nonzero numeric \(q\)-residue.

From \(w,Cw\in F_5\), both \(bw,bCw\in M_5=U_r\oplus q\mathcal P_2\). Comparing \(C(bw)\) in this band, modulo \(U_r\), on the at least eight actual raw \(q\)-clocks shows \(bw\in U_r+qB(c)\) with \(\deg B\le1\): the polynomial \(cB\) must already have degree at most two. Sum separately over every **literal class**, using that \(U_r\) kills its indicator, to get
\[
                     \bar b_i w_i=W_i B(c_i).                        \tag{3}
\]
Each masked class has \(\bar b_i=0\) by the already-paid \(bH,bK\in U_r\), so at either actual \(H\)-class \(W_i\ne0\) forces \(B(\tau)=0\). At \(0\) the fixed original origin has \(w=0\) off both masks. Its clean class is one of exactly two unmasked classes there, the other with a distinct nonzero amplitude. The actual two \(q\)-class sums at zero are opposite and nonzero, as their \(qw\) pool is nonzero. In particular \(W_{\rm clean}(0)\ne0\), despite the **numeric** pool being zero. Equation (3) on this actual origin class forces \(B(0)=0\). Since \(\tau\ne0\), \(B=0\).

It follows from (3) that every nonzero \(w\)-class has ordinary class sum zero. At each of the seven \(G\)-roots the fixed positive numeric \(\beta_r\) is therefore carried by a clean class: any mask there already has zero class sum, and the two unmasked amplitudes are distinct, so exactly one is clean and the other head-active. The eighth clean is the literal terminal. There are exactly seven unmasked heads at all seven \(G\)-root labels including the true active zero, plus the two overlap amplitudes at \(\tau\). The actual ordinary \(\beta\) and signed \(W\) conclusions were reached without identifying or deleting physical weights of the one duplicate.

## 3. Audit of the compensated bank and a shorter fixed-grid finish

The literal data now pay the forward part of the [compensated zero-\(B\) overlap proof](../dirk14-m5-invariant-invisible-zero-B-overlap-exclusion/README.md), not its nonzero-numeric-pool ingress. Both masks have appeared by the first nonzero unmasked physical row, but only the **earlier** amplitude of \(H\) can have appeared by then. To see this in the zero-pool case, before that debut every \(E_4=\mathcal P_4(c)+U_f\) value is constant on each of the two preceding nonzero mask-clock blocks and the zero block. The read at any earlier member of \(H\) of \(A1,Ac,Ac^2\) fixes its total taps to those three clocks; these totals are unique by the distinct nonzero mask clocks and the constant \(h\) on \(H\). Hence \(A\)-images of the \(E_4\) inputs agree on such \(H\)-members. Every new grade-five elementary weight is a product of such lower \(A\)-images, so \(w\in F_5\) agrees there, even with an earlier active zero.

As in the old bank, keep the later amplitude marked at \(\tau\) and remove the earlier \(H\) amplitude and the other mask. Replace \(w\) by \(w'=w-w_0H\) on the compensated bank, and clear the actual scalar ideal \(p(c)\) on both whole masks. Subtract the two removed mask output values times their true \(F_4\) indicators **before** every new application of the same lower-triangular matrix \(N\). The actual compensated error on the retained mark is \(w'P(\tau)\), not an ordinary scalar evaluation. All elementary arrays used through the old grades seven and eight lie in \(E_{10}\), so merely replacing identical tested values by earlier literal representatives is valid; it is not a fold of the complete tableau. Clock \(C\) commutes with compensation, so the true commutator is that of this same \(N\), pure by \(xJ-Jx=J^2\). The scalar \(\mathbb R(L_6+L_7)\) grade-eight leak, were it needed, is cleared on the mark and zero at the original or active zero. There is no new use of an unproved \(E_9\) band.

The true head and scalar caps through \(F_7\) are the same \(w'\mathcal P_1,w'\mathcal P_2,w'\mathcal P_3\) primitive caps and \(w'\mathcal P_2,w'\mathcal P_3\) grade-four/five commutator caps. The first four retained active clocks are distinct, the two scalar-silent active sites are \(0,\tau\), and the only unequal ordinary repeats are one head and one clean at a fixed proper \(D\)-root. No unmasked preterminal row shares the mark’s off-\(G\) clock. The eight active head labels ensure first five are nonterminal. Thus the precise prefix lemma of the old proof, §2 (the four-site derivative cut and five-site two-silent cut), applies unchanged:
1. ordinary fourth forces first four ordinary and fifth the repeated clean at the fourth clock;
2. silent fourth forces the three earlier donors ordinary, the only silent stage through fifth in position four, and a fresh ordinary fifth, active or clean.

This lemma’s proof uses only the stated true primitive/commutator caps, the two silent profiles, class distinction, and the nonzero ordinary clock evaluations on its proper active sites; it uses neither numeric \(q\) nor a reverse residue. The old terminal fits would have the identically zero \(\Sigma\) (or repeated-clock \(Q_t\)) because \(S=0\); a transfer must not infer a nonzero such polynomial from the nonzero-pool setting. Instead we finish **at fifth**, independently of the older sixth/seventh arithmetic.

All ordinary nonzero preterminal clocks are fixed \(D\)-roots by (1). Write \(V_3=(x-a)(x-b)(x-c)\) for the first three ordinary active clocks; they are distinct. The exact fixed guards below then give:
* In case 1, with \(t=x_4=x_5\) different from \(a,b,c\), the true anchored polynomial \(p=x(x-t)V_3\) has actual zero input through fifth, so its advance is zero there by causality. The class is ordinary clean, hence its exact degree-five-input primitive requires \(J[x(x-t)V_3](t)=0\), contrary to the fixed guard.
* In case 2 with clean fifth at \(t\), the true anchored \(xV_3\) is zero at all earlier physical inputs including the mark. The prefix’s paid fifth diagonal is zero (the grade-four commutator and its previous active zeros). The exact scalar model on this ordinary clean requires \(J[xV_3](t)=0\), also excluded.
* In case 2 with active fifth, both causal advances of \(\widetilde{xV_3}\) and \(\widetilde{x^2V_3}\) are zero through fifth, including the zero fifth diagonal. Their pure head errors have degree one and two and share the actual factor \(x-\xi\) from their zero values at the silent fourth \(\xi\in\{0,\tau\}\). Thus at the four ordinary sites \(J[xV_3]=\gamma(x-\xi)w'\) and \(J[x^2V_3]=(\alpha+\beta x)(x-\xi)w'\), with appropriate signs absorbed. If \(\gamma=0\), the nonzero degree-five primitive \(J[xV_3]\) vanishes at four distinct nonzero points and has a double zero at zero, impossible. The three columns \(J[xV_3](r),\ rJ[xV_3](r),\ J[x^2V_3](r)\) at \(r=a,b,c\) are therefore linearly dependent, contrary to the fixed collinearity guard.

## Replay

Run `bash replay.sh`, `lean -j1 InvariantZeroPool.lean` and `sha256sum -c SHA256SUMS`. The standalone Python uses the standard library and tests every fixed root assignment: twenty triples for the affine determinant, and sixty triple/fifth choices for each scalar integral (with the extra degree-six moment \(J[x^2(x-t)V_3](t)\) checked as a diagnostic). Ordered first-three rows only permute the determinant sign. At the two primes the products, in that order, are
\[
 (151411,166167,73438,186293)\bmod 202751,\quad
 (15831,167497,78163,70379)\bmod 202987 .
\]
Both prime reductions have the six distinct \(D\)-roots, leading \(429\) and all primitive denominators are units. In the fixed splitting field the six roots are integral at each such place and reduce bijectively to those six distinct residues, so any real vanishing fixed contact would force a zero among the enumerated reductions. No unknown moving stage clock is reduced. The Lean module checks the two affine zeros, integer class saturation and cleared collinearity identity; it is not a kernel proof of the physical geometry or full real tableau exclusion.
