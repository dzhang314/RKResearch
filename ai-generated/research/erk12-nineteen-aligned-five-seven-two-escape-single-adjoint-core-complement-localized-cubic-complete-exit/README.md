# The complementary localized cubic is impossible

**Theorem.** In the real width-nineteen aligned full-spread \((f_5,f_6)=(5,7)\) single-clock two-escape core with \(\alpha=0\), the entire complementary rank-\(\delta=1\) localized cubic is impossible. This includes \(\beta=0\), both physical placements of the second living \(h\)-peer for \(\beta\ne0\), and both fresh and clean-echo forward inlets. The dense \(\delta=0\) chart is separate. The unrestricted real ERK12 interval remains **19–20**. Written exact original-tableau proof with a small finite characteristic-zero replay; not native Lean.

## 1. What was previously needed from the raw coordinates

Use the [interior census](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-complement-interior/README.md), [literal tail](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-complement-literal-tail/README.md) and [first forward inlet](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-complement-sixth-and-shared-host/README.md). Write \(a\) for the single forward clock of \(h\), \(\sigma=1-a\ne0\), \(\omega=b+h/\sigma^2\), \(g=hA\), \(R=gA^2\). The true marker multiplier \(N_1\) is nonzero affine and shares the interior host \(\xi\) of \(D_5\). On the true clean nonterminal nonhost sites the forward fifth feature is \(J_5(c)\), where \(J_5=XD_5/N_1\). The actual \(g\)-row vanishes at every nonclean site and has nonzero pooled reads at the ten clean nonterminal labels.

For \(\beta=0\), the [both-fresh early-pair exit](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-complement-two-fresh-early-pair-complete-exit/README.md), together with the [late-pair exit](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-complement-inlet-late-pair-exit/README.md), excludes the two-fresh choice. The rank-three and shifted echo exits, and the [central](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-complement-echo-extremal-finite-center-exit/README.md) and [off-center](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-complement-echo-extremal-offcenter-complete-exit/README.md) extremal exits exclude the echo. The earlier proofs use actual rows, not an inverse ordinary weight matrix. We check exactly when their raw-coordinate hypotheses transfer.

In the nonzero \(\beta\) branch the two living \(h\)-active \(v\)-peers have the same numerical clock \(a\) and the same nonzero \(v\)- and \(w\)-reads. Their \(h_i/b_i=-\sigma^2\) (calibrated at literal18) gives \(\omega_i=0\) at both. In addition there are four off-\(a\) singleton raw cubic sites \(D\) with individually nonzero \(R_i v_i\), and literal2 is the sole nonzero \(d\)-site. It has zero \(b,h,g\), since \(Bd=h\odot d=g\odot d=0\). There is no other \(d\)-site. All three clean-to-harmonic primitive identities in the following arguments come from the genuine flags, so compensation by \(h\) is a signed row operation, not a new tableau.

Any true grade-five reverse suffix-zero row has a representative of the form
\[
                        \omega\psi(c)+gP_2(c)+\gamma R ,
\]
where \(\psi(1)=0\) and \(P_2\) has degree at most two. Start with \(b\psi(c)+\eta h+gP_2(c)+\gamma R\) from the exact grade-five pure row flag. Its zero read at literal18, where \(h_{18}=-\sigma^2 b_{18}\), \(b_{18}\ne0\), \(g_{18}=R_{18}=0\), fixes \(\eta=\psi(a)/\sigma^2\). This gives the compensated form on every physical coordinate. In particular signs or nonzero values of ordinary weights at other stages play no role in the rank arguments.

## 2. The noninserted living peer gives the same five raw reads

Suppose the second \(h\)-active peer comes **before the break in forward order**. Then the true last five stages, from the literal tail, are physical15–19 as in the earlier proofs. In this case define the effective raw list to consist of the four original off-\(a\) raw cubic stages and the earlier of the two \(h\)-active \(v\)-peers. They have five distinct labels. On that earlier peer \(g=\omega=0\); its true \(R\)-read is nonzero. In fact \(R\) annihilates \(vP_3(c)\), and \(R_{18}=0\) by strictness of \(hA^3\). If its read at the earlier peer vanished, the four off-\(a\) nonzero \(R_i v_i\)-pools would have four zero moments, impossible by Vandermonde. Thus all five effective raw positions have \(\omega=g=0\) and \(R_i v_i\ne0\). All five precede the break, and their products give exactly the five-residue \(R v\) law of the earlier chart, since the extra literal18 contributes zero.

The following audit establishes the transfer of the five-site proofs, not just of their clock counts.

| Earlier argument | Exact condition in this placement |
|---|---|
| Forward first five and true sixth/seventh | The literal quadratic support is a singleton, and all cubic-active predecessors below physical18 have distinct raw labels. The exact \(d,v,w\) flags and all compensated primitive calculations through the first seven are unchanged; literal18 is not a predecessor. |
| Reverse genuine sixth/seventh and raw cutoff | Every effective raw has \(\omega=V=0,\ W_b\ne0\) in the weighted reverse primitives (\(V,W_b\) are nonzero scalings of \(g,R\)). The two-tap contradiction at 14, the advance contradiction at 13, and its strict cutoff at 12 apply without an ordinary weight assumption. All clean nonterminal repeats are at the shared host in this orientation. |
| True grade-six suffix-zero space | The last five sites are unchanged; \(h\)-coefficient is fixed at literal18, the two \(g\)-scores at \(x,\xi\) give their two roots, and \(R\) first reads at 15. Thus the same three-dimensional space and \(R_iv_i\) nonzero leading moment occur. The additional \(v_{18}\) gives no \(R\)-contribution because \(R_{18}=0\). |
| Scalar ordinary calibration on clean sites | The two living nonclean ordinary weights are proportional to the two \(h\)-reads and cancel in the numerical pool. Their common \(w\)-read makes the same cancellation for \(Bw\). The clean measure identity, the affine multiplier \(T_2=XL_1\), and the harmonic quartic remain exactly the literal-tail identities. |
| Actual middle row and column supports | Any suffix-zero row with zero fifth coefficient reads zero on the earlier living \(a\)-peer by its compensated form. Thus all ordinary clean-axis and one-atom support arguments hold on the actual physical stages. Any possible extra \(v\)-read at literal18 in a pure forward column is outside the middle and killed by the actual reverse suffix-zero rows. |

For completeness the \(J_5\) and \(w\) calculations at a raw peer use the genuine marker there, independent of its ordinary weight. The five-site echo rank calculation uses the two raw \(R\)-reads, the pure forward marked vector and the genuine grade-six suffix-zero row; their pairing is the nonzero leading \(R v\) moment on the five effective labels just proved. When two raw-middle peers share the relevant clocks with clean peers, those clocks still differ from the host by the actual clean census. The remaining finite arithmetic uses only these five-site rank/support conclusions, the actual seed models, and fixed-host scalar integrals. With these hypotheses verified, both choices are excluded by the previously listed two-fresh and echo proofs.

## 3. The inserted living peer gives only four middle sites

Now suppose the second \(h\)-active peer is inserted between literal18 and the break in reverse order. The true break is physical14. First prove that the inserted peer has **all three** effective primitive reads \(\omega,g,R\) zero. Write \(Y=I-C\) and use the transpose in reversed physical order, denoted \(N\), with row vectors interpreted as reversed columns. The two exact primitive identities have the forms
\[
            N(Y\omega)=Y^2\omega/2+g/\sigma,\qquad
            N(Y^2\omega)=Y^3\omega/3+\kappa g.
\]
For the first use \(2N(Yb)-Y^2b=h\) and \(Yh=\sigma h\). For the second \(N(Y^2b)-Y^3b/3\) is a true third-grade pure row, hence a linear combination of \(h,g\); at the first \(h\)-score its \(h\)-coefficient is \(\sigma/3\) because the only prior site is literal19 with \(Y=0\). Adding \(N(Y^2h)/\sigma^2\) gives the second identity. These are identities on the original reversed coordinates.

The inserted peer has \(\omega=g=0\). Its prior nonzero effective nonterminal scores can only be the half and first host score of the exact literal tail, at two distinct nonzero reflected clocks. At either of these actual score sites \(\omega\ne0\) and \(g\) is a nonzero known multiple of it, by the three original resonance profiles (and there is at most one earlier scored site per such label before the break). The two displayed identities force both incoming weighted tap sums at those clocks zero, including the cases with only one or no such donor. Thus \(N((Y-uI)g)\) is zero at the inserted peer, where \(u=(1-\xi)/2\) is the reflected half. This is a nonzero scaling or sign of \(R\), since \(gA=g(C-xI)\), \(x=1-u\). Hence \(R=0\) as claimed. This proof does not merely assign zero to an unmeasured fifth feature.

In the actual ordered reverse primitive systems the inserted peer consequently imposes zero on all suffix-zero grade-five models and contributes zero to the calibrated \(\omega,V,W_b\) advances. Removing its zero terms from those sums leaves exactly the same first five effective score positions, with the two distinct half/host score profiles and the genuine break. The next two physical sites, 13 and 12, are the two genuine fresh harmonic receivers: the first two weighted tap equations force a raw candidate at 13 to have zero fifth feature just as at the sixth receiver of the five-site proof (the half group has one \(V/\omega\) ratio, and \(NV=(1-Z)V\) kills the other group). At 12 a raw candidate would violate the same exact grade-four seed-advance equation \(15A_0K_1=(3Z^2+3Z-14)V+12W_b+\omega(3Z^5-15Z^4+20Z^3)\). A new clean score is forced at both sites; no clean repeats of the half or earlier harmonic scores are available, and the two clean host peers are already in the tail. The normalized harmonic equalities therefore apply at both. All those equations are calibrated by the same genuine earlier feature values; the inserted peer was shown to have zero on each feature used in them.

There are now seven physical forward inlet sites and eight physical reverse inlet sites. Their middle is physical8–11. The same genuine grade-four reverse seed vanishes throughout the last eight physical sites, because it vanishes at the inserted peer and at both fresh harmonic receivers. Its strict right advance is therefore zero at physical11; its genuine fifth read on any raw cubic is nonzero by the same primitive equation. Thus physical11 is clean.

The anchored injectivity argument restricts both true grade-five zero-inlet spaces injectively to this four-site middle. In brief an annihilating model would give a nonzero multiple of the forward hyperplane row both before and after multiplication by the diagonal \(\operatorname{diag}(2,3,4,5,6)\), impossible because that row has at least two nonzero components. The reverse argument is the same with roles interchanged. Hence these restrictions fill both four-dimensional middle spaces. The strict middle matrix has rank at least three from the invertible anchored once-advanced matrix restricted to two hyperplanes, and at most three by strictness. All three subdiagonal taps are therefore nonzero. The two grade-four seed commutators are exact on this middle, because their paid pure pairing vanishes against the whole opposite four-dimensional space.

If the forward inlet is fresh, it already uses all four off-\(a\) raw cubic sites. Thus all four middle clocks are distinct clean clocks. The first nonzero forward seed read is among the first two middle sites, since the seed, its clock mark and its advance are independent actual grade-five inputs; they cannot all be supported on the remaining two sites. At the immediate successor its commutator forces an equal-clock pair, a contradiction.

If the forward inlet is the clean echo, it uses three off-\(a\) raw sites, leaving exactly one raw middle site. The clean clocks are distinct, so there is at most one complete equal-clock pair. The first nonzero forward seed is among the first two, and the last nonzero reverse seed among the last two, by the same independent three-model count. Their commutators and the nonzero taps each force an adjacent pair at those support boundaries. The only possibility is the same central middle pair \((2,3)\) in the four-site block. Thus the forward seed is zero at the first middle read and the reverse seed zero at the last one. It follows by strictness that the paid two-step and three-step pairings both vanish:
\[
      H_2=\int_0^1 (1-X)^2(X-\xi)^2 J^2 f(X)\,dX=0,\qquad
      H_3=\int_0^1 (1-X)^2(X-\xi)^2 J^3 f(X)\,dX=0,
\]
where \(f(X)=X(X-t)(X-2t)(X-tz)\) is the true echo seed. Indeed two forward steps can now reach only the last middle site, and three reach none.

At the actual clean echo there is also the earlier polynomial \(E(t,z)=0\), with \(J_5^*(X)=X(D_5(X)-D_5(\xi))/(X-\xi)\) and
\[
     E(t,z)=\frac{16J_5^*(tz)-z^3(3z^2-15z+20)J_5^*(2t)}{tz(z-2)} .
\]
The removed factors are earned nonzero. The three pairwise exact integer \(z\)-resultants of \(E,H_2,H_3\) have \(t\)-degrees 11,11,5. At every simple split host residue modulo 491 they retain all three degrees and have constant common gcd. This contradicts every actual characteristic-zero root, without reducing the unknown \(z\). Hence the inserted echo is also impossible, completing the complementary \(\delta=1\) chart.

## Replay

Python with SymPy and python-flint constructs the true inserted-echo polynomial gates and the three exact projections, and checks all five good-place coprimality statements. Cold exact runtime 0.936s, exit zero. The five-site reductions are the exact pinned inputs reused at the audited hypotheses above.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
