# Nonterminal live-pool rank restrictions from four, five, and seven literal ghosts

**Scoped theorem.** Work in the original real ordinary width-20 order-fourteen lower triangular nonterminal rank window \(b_s\ne0,\ c_s\ne1,\ (e_6,e_7,e_{11})=(13,15,19)\), with \(C(2)\) failing. Let \(k\) be the number of physical literal joint-zero rows (\(b_i=d_i=0\)), and \(\ell\) the number of distinct numerical clocks of weighted clean rows (\(d_i=0,b_i\ne0\)), where \(d\) is the genuine quadratic adjoint defect.

The configurations
\[
                  (k=4,\ \ell\le2),\qquad
                  (k=5,\ \ell\le1),\qquad k\ge7
\tag{1}
\]
are impossible. In particular the entire fifteen-label non-\(C(2)\) live-pool case is excluded, independently of repeated rows or canceled numerical pools. Combined with the [extreme four-ghost exclusion](../dirk14-width-twenty-nonterminal-extreme-four-ghost-closure/README.md), the only remaining non-\(C(2)\) live-pool numerical dirty counts in this rank window are thirteen and fourteen. The \(C(2)\) chart and the unresolved smaller live counts are not excluded here.

We use the actual forward pure spaces \(F_j\), ordinary spaces \(E_j\), and reflected annihilators \(M_j=\operatorname{Ann}E_{13-j}\) in forward coordinates. The [cyclic ingress](../dirk14-width-twenty-nonterminal-rank-thirteen-cyclic-ingress/README.md) pays \(f_3=2,\ f_6=6,\ M_j=d\mathcal P_{j-2}(C)\) for \(2\le j\le6\), and \(d\mathcal P_5(C)\subset M_7\) has codimension one. Also \(F_6\) is not clock-invariant and \(f_7=7+\delta\), with \(\delta\in\{0,1\}\) and \(\delta=1\) implying \(L_7(\mathbf c)\in F_7\). Denote the literal joint-zero coordinate space by \(K\).

## 1. The two-detector invariant cuts and a broader two-direction origin restriction

The genuine grade advances include \(AF_j,CF_j\subset F_{j+1}\), and the scalar primitive error at degree at most \(j\) belongs to \(F_{j+1}\). We will use two related invariant cuts. If \(F_j\) is invariant under \(C\), its causal same-clock pivot projection preserves ordinary scalar moments because every removed vector is pure. For degree-\(\le j\) scalar inputs, its principal projected error belongs to the image of \(F_{j+1}\), since both the original discrepancy and the correction from removed \(F_j\) inputs lie there. At degrees \(j\ge4\), the rank of this error is at least two: at the first two distinct nonzero retained base-live labels \(a,t\), use \(p=X(X-a)(X-t)q\), \(\deg q\le1\). Its entire projected input prefix vanishes, and the two primitive evaluations have rank two, by the root-count argument (a kernel primitive of degree at most five would have double roots at \(0,a,t\)). The nonzero retained scalar base values simply scale these evaluations. Positive ordinary scalar moments guarantee the two proper labels. Thus an invariant \(F_j\) requires \(f_{j+1}-f_j\ge2\) for these \(j\).

If instead \(F_{j+1}\) is invariant and \(f_{j+1}=f_j+1\), project that actual \(F_{j+1}\). For scalar degrees at most \(j\), the original error now projects to zero; the correction \(-\pi A Qp(\mathbf c)\) has rank at most one because \(Q\) takes values in \(F_{j+1}\) and \(\pi A|_{F_{j+1}}\) kills \(F_j\). This contradicts exactly the same two-detector test for \(j\ge4\). Both invariant cut mechanisms are the genuine projected scalar arguments of §1 of the [invariant-cubic proof](../dirk14-width-twenty-tight-five-ghost-invariant-cubic-exclusion/README.md); no assumption on the other rank window of that proof is used here.

The origin restriction of §1 of the [extreme four-ghost exclusion](../dirk14-width-twenty-nonterminal-extreme-four-ghost-closure/README.md#1-a-general-restriction-from-two-exterior-pure-directions) admits a slight generalization. For any literal mask \(K\) (not assumed contained in \(F_5\)), set
\[
 \mathcal R=(F_6+AK)|_{\mathrm{exterior}},
\]
where exterior means all actual rows outside the mask. If \(\dim\mathcal R\le2\) and at least three distinct nonzero exterior clocks exist, then an actual exterior origin has zero value for every \(F_7\) vector; in particular \(L_7(\mathbf c)\in F_7\) is impossible.

Here is why the same proof applies. For the actual principal exterior array \(T\), every scalar degree-\(\le5\) discrepancy \(Tp-Jp\) is in \(\mathcal R\): the full original error belongs to \(F_6\), and all omitted scalar inputs are in the literal \(K\). At the first three distinct nonzero exterior debuts, write their hull as \(V_3\). In the absence of an exterior origin through that prefix, the input \(V_3\mathcal P_2\) gives rank-three primitive evaluations, contradicting \(\dim\mathcal R\le2\). Hence there is an origin; the inputs \(XV_3\mathcal P_1\) give rank two on those debuts as before. Their two discrepancy vectors now span the **whole** \(\mathcal R\). They are constant at equal clocks and zero at origins throughout this prefix, so all vectors of \(\mathcal R\), including the traces of both \(F_6\) and \(AK\), have those properties. At the first exterior origin, therefore, all actual mask taps vanish, and the principal exterior row kills all scalar polynomials of degree at most five. Its preceding exterior clocks and its own label comprise at most three distinct labels, so cardinal interpolation shows its grouped scalar taps at each label sum to zero. Every \(E_6=\mathcal P_6(\mathbf c)+F_6\) vector is constant on these preceding exterior clock blocks. The original row consequently kills every \(E_6\) input. Applying this to each child of every nonleaf rooted tree through order eight shows every \(F_7\) vector vanishes there. This is exactly the earlier rooted argument, now paying the entire correction \(AK\) by the rank bound on \(\mathcal R\).

## 2. Four literal ghosts, at most two clean labels

The quartic joint-silence gate of the ingress gives \(F_4\subset K\). If \(f_4=4\), then \(F_4=K\) is invariant and needs two new directions at grade five, impossible since \(f_5<f_6=6\). Therefore \(f_4=3\). If \(f_5=4\), its unit gain makes \(F_4\) noninvariant and \(F_5=F_4+CF_4\subset K\). It equals \(K\) and is itself invariant, prohibited by the second cut in §1 at \(j=4\). Thus \(f_5=5\).

We claim \(K\subset F_5\). Use the genuine map from the ingress
\[
             \Gamma:F_5\longrightarrow M_7/(d\mathcal P_5(C)),
                         \qquad f\longmapsto[d\odot f].
\]
Its rank is at most one. For \(f\in\ker\Gamma\), the actual products \(d\odot f=dP_5(C)\), \(b\odot f=dQ_3(C)\) have degree caps five and three. The contrast \(b\odot P_5(C)-d\odot Q_3(C)\) is supported on weighted clean rows. The masked-square argument in the ingress shows directly that \(P_5=0\) with at most one distinct clean label. With two distinct clean labels, their quadratic hull \(S\) satisfies \(SP_5\) orthogonal to every polynomial through degree six by the scalar moments; hence \(SP_5\) is a multiple of \(L_7\). The possible \(P_5\)'s occupy at most one dimension, and a nonzero one forces both clean labels to be distinct Gauss roots.

If \(\Gamma=0\), the map to these \(P_5\)'s is defined on all \(F_5\) and has rank at most one. Its kernel consists of jointly silent vectors, hence lies in \(K\). Its rank is at least four, so this forces \(K\subset F_5\).

If \(\Gamma\ne0\), the entire \(M_7\) is supported on dirty rows (the known cyclic part and one added \(d\odot f\) span it). Therefore each weighted clean axis is in \(E_6\), and every \(F_7\) vector vanishes at that row because \(b\odot F_7\subset M_7\). If a nonzero \(P_5\) above occurred, the two distinct actual Gauss clean labels would force two nonzero cross taps, by the clean-cardinal argument in §4 of the cyclic ingress. Explicitly the scalar profile of a clean axis in \(E_6\) is its true Gauss cardinal, identified by the positive degree-six Gram and the fact its own pure value is zero. Its actual \(A\)-image on the other clean row is the primitive of that cardinal since the pure remainder is in \(F_7\) and vanishes there. Both directions are nonzero by the inherited 42-role exact Gauss norm. This contradicts physical lower triangularity. Thus every \(f\in\ker\Gamma\) is jointly silent. The kernel has rank four, so again it equals \(K\).

In either alternative \(F_5=K+\mathbb R w\), with genuine grade-five \(w\) cleared on \(K\). The unit grade-six gain and §1 imply \(F_5\) is noninvariant, so \(F_6=K+w\mathcal P_1(C)\). This is precisely the complete forward geometry of the extreme four-ghost exclusion. It uses no assumption about the number or multiplicity of dirty labels: for \(\delta=1\) the two-direction origin argument applies, and for \(\delta=0\) the actual noninvariant unit clock advance gives \(F_7=K+w\mathcal P_2\) and the inherited refunded five-debut obstruction applies. The requisite five distinct nonzero exterior clocks are supplied by real scalar exactness, since ordinary weights vanish on \(K\) (the degree-nine positive square test \(XV^2\) for a hull of at most four nonzero labels suffices). Thus this configuration is impossible.

## 3. Five literal ghosts, at most one clean label

Suppose first \(\Gamma\ne0\). Then as in §2 all of \(M_7\) is supported on dirties, so \(K\subset E_6\). It in fact lies in \(F_6\): for any member of \(K\cap E_6\), its pairing with \(bq(\mathbf c)\), \(\deg q\le6\), is zero, so its scalar degree-at-most-six profile has zero positive square integral and is zero. This argument uses only the joint ordinary zero weights. As \(k=5,\ f_6=6\), the exterior \(F_6\) trace has rank one. A genuine \(w\in F_5\) with \(\Gamma(w)\ne0\) is outside \(K\). We have \(F_6=K+\mathbb R w\) and \(Cw\in F_6\), so \(F_6\) is invariant, contrary to the actual ingress.

Therefore \(\Gamma=0\). With at most one clean label, the earlier masked-square argument makes all \(F_5\) jointly silent: \(F_5\subset K\). Also \(F_4\subset K\) by the quartic gate. If \(f_5=5\), then \(F_5=K\) is invariant and the unit next gain to \(f_6=6\) contradicts the first invariant cut at \(j=5\). Consequently \(f_4=3,\ f_5=4\). By the second invariant cut with \(j=4\), \(F_5\) itself cannot be invariant. Since \(F_5\subset K\), it follows that \(F_5+CF_5=K\), so \(K\subset F_6\).

If \(\delta=0\), then \(f_7=7\). For scalar inputs \(p\) of degree at most six on the principal exterior array, \(Tp-Jp\) belongs to \(F_7|_{\mathrm{exterior}}\), since the omitted literal mask input is in \(K\subset F_6\). This trace has rank \(7-5=2\). But at the first three distinct nonzero exterior witnesses the three-dimensional input \(XV_3\mathcal P_2\) vanishes throughout their prefix, and its primitive evaluations have rank three by degree-seven versus eight root multiplicities (the double roots at zero and at the three nonzero witnesses). Contradiction.

If \(\delta=1\), the generalized origin restriction in §1 applies: the exterior \(F_6\) trace has rank one, and \(A F_5\subset F_6\) while \(K/F_5\) has rank one. Hence
\[
                   \dim((F_6+AK)|_{\mathrm{exterior}})
                                  \le 1+(5-4)=2.
\]
This makes \(L_7(\mathbf c)\in F_7\) impossible. Both grade-seven allocations are therefore excluded.

## 4. Seven or more literal ghosts

The genuine \(M_7\) contains a six-dimensional \(d\)-supported subspace of codimension one. Consequently \(\dim(K\cap E_6)\ge k-1\). As in §3 this intersection is entirely pure by the ordinary square Gram. Since \(f_6=6\), we get \(k\le7\). Suppose \(k=7\). Then \(F_6=K\cap E_6\subset K\) of dimension six. Its actual noninvariance implies \(F_6+CF_6=K\), so \(K\subset F_7\) and the exterior trace of \(F_7\) has rank at most one.

For the principal exterior array, the degree-at-most-six scalar error range lies in \((F_7+AK)|_{\mathrm{exterior}}\). Because \(AF_6\subset F_7\) and \(F_6\) has codimension one inside \(K\), this range has rank at most \(1+1=2\). The same three-detector argument with \(XV_3\mathcal P_2\) forces rank at least three. This is impossible, completing (1).

## 5. Live numerical support census

If the total number of distinct actual dirty labels is fifteen, then the number \(m\) of physical weighted clean rows satisfies \(k+m\le5\). The genuine cubic joint silence gives \(k\ge2\), so \(m\le3\) and the quartic gate applies, giving \(k\ge f_4\ge3\). If \(k=3\), then \(F_4=K\) is invariant. Its outgoing two-detector bound gives \(f_5\ge5\), but the at-most-two-clean fifth bound is \(f_5\le k+1=4\) because \(m\le2\). If \(k=4\), we have \(m\le1\), covered by §2; if \(k=5\), no weighted clean, covered by §3. This excludes every fifteen-label live-pool candidate.

At fourteen dirty labels the same census \(k+m\le6\) leaves only the following physical alternatives in the non-\(C(2)\) lane:
* \(k=2,m=4\), with four distinct clean labels (otherwise the quartic gate demands \(k\ge3\));
* \(k=3,m=3\), with three distinct clean labels (otherwise the invariant quartic and at-most-two-clean fifth bound conflict);
* \(k=6,m=0\).

In each listed case \(k+m=6\), so the fourteen dirty physical rows have distinct labels. These three actual fourteen-label cases remain open here. At thirteen labels further allocations are still open; no extrapolation from the fourteen-label census is made.

## Replay

The compact replay verifies direct mathematical parent manifests using the shared verifier and checks the new degree and rank transfers. The proofs above are mathematical, not native Lean certificates or an unrestricted lower-bound increase.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
