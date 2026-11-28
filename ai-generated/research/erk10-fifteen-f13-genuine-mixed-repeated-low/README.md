# Low visible counts with repeated endpoints in the genuinely mixed F13 chart

No width-fifteen order-ten continuation exists in the regular [genuine full-mark mixed rank-one size-five chart](../erk10-fifteen-f13-genuine-mixed-opening/README.md) over \(\mathbb F_{13}\) with repeated high endpoints and at most seven distinct nonzero high labels. All physical scores and high zeros are allowed. The endpoint need not repeat contiguously. This completes the repeated-endpoint coverage alongside the [higher visible covers](../erk10-fifteen-f13-genuine-mixed-repeated-high/README.md); the [unique-endpoint covers](../erk10-fifteen-f13-genuine-mixed-low-visible/COVERAGE.md) are logically separate. Combining the covers excludes the regular genuine full-mark width-fifteen chart, not unrestricted ERK10 over F13.

## First endpoint versus later copies

The paid full-mark rank result in F13 (where \(6\) is nonsquare) gives \(K\boldsymbol w=Y\boldsymbol w\), actual \(D_4\) rank three and two dual dimensions. Equality in either previous grade step would give an invariant silent subspace containing the nonzero true grade-two defect; thus \(D_2,D_3\) have ranks one and two. True zero-score trailing high rows could be deleted by strictness, contradicting the same ten-high floor whether the retained rows are mixed or pure. Thus the physical first reverse endpoint \(F\) has nonzero score \(w_F\); all positive-grade defects vanish at **that one physical endpoint**, by strictness and \(Y_F=0\). We never assume that later endpoint copies have zero \(D_3\) or \(D_4\) coordinates.

Let \(m\) count distinct nonzero high labels, with grouped weights \(W_x\). The scalar total weight at 0 includes the low origin and all actual high zeros. The [330 anchored hull cuts](../erk10-fifteen-f13-genuine-mixed-low-visible/README.md) exclude \(m\le5\) by padding with zero weights, independently of endpoint repetitions. Use \(Z_+\) for the raw space of vectors with zero visible group sums. Set
\[
                   Z_* = Z_+\cap\{v_F=0\}.
\]
The second condition is independent because an actual endpoint within-label difference can have nonzero first coordinate. Accordingly \(\dim Z_*=9-m\). Its eigenspace decomposition under \(C\) retains each real high-zero coordinate (\(x=0\)), all ordinary within-group differences, and the endpoint differences **only among the copies other than \(F\)**. For the hull \(H(X)\) of the nonzero labels put \(\rho_x=1/(xH'(x))\), with no factor \(x-1\). Positive probes see the entire actual endpoint group.

The mixed dual space \(V\) annihilates the five weighted nominal observers and \(D_4\); the actual \(\boldsymbol\delta,C\boldsymbol\delta\in V\). The true order-nine and order-ten square tests are \(\sum_i w_i\delta_i^2=\sum_i w_i x_i\delta_i^2=0\).

## Six nonzero labels

All \(D_2,D_3\) visible sums vanish by the positive probes on six nonzero labels. Grade four pools either to zero or to the \(\boldsymbol\rho\) line. The scalar mesh is the one exact six-label mesh, with every \(W_x\ne0\).

### Invisible fourth grade

Then \(D_4=Z_*\). Dirt is zero at all actual high zeros, constant on each ordinary group, and constant on all endpoint copies other than \(F\). Denote the last value by \(d_E\), and \(d_F\) at \(F\). The six nominal dirt moments (including the marked fifth) are imposed on the weighted **actual totals** \(A_x=W_x\delta_x\) at ordinary \(x\) and \(A_1=w_Fd_F+(W_1-w_F)d_E\). Thus \(A_x=\kappa/H'(x)\). Subtract the two square tests; endpoint terms cancel exactly. The ordinary coefficient \(\sum_{x\ne1}(x-1)/(W_x H'(x)^2)\) is 1 modulo 13, so \(\kappa=0\). Now both weighted equations at endpoint are
\[
     w_Fd_F+(W_1-w_F)d_E=0,\qquad
     w_Fd_F^2+(W_1-w_F)d_E^2=0.
\]
Since \(w_F,W_1\ne0\), a genuine nonzero dirt implies \(d_F=0,\ d_E\ne0,\ W_1-w_F=0\): two different nonzero dirt values would force both scores to vanish, equal nonzero values require \(W_1=0\), and only \(d_F\ne0\) contradicts \(w_F\ne0\).

The dual space is thus spanned by \(\boldsymbol\delta\) and the usual six-label nominal cofactor \(\boldsymbol\lambda\), now supported at the five ordinary groups and the first physical endpoint (with \(w_F=W_1\)); give it zero coordinates at all other endpoints and high zeros. All the early endpoint copies supply the one common tilted donor \(E_1+d_E\ell\); all actual high-zero input functionals vanish. The ordinary forward reads have the required \(J_x+\lambda_x B_*\) form. Their first three distinct ordinary labels therefore obey the same two early span gates with one common donor as in the [six-label determinant](../erk10-fifteen-f13-genuine-mixed-low-visible/README.md). The 60 exact nonzero determinants contradict those gates. No endpoint is removed from the ordinary order equations.

### Visible fourth-grade line and a hidden receiver of arbitrary size

Now \(D_4\cap Z_+=D_3=Z_*\cap\boldsymbol\delta^\perp\), a plane. The actual subspace \(V_0^\star=V\cap Z_*^\perp\) is a line. Its coordinates are \(\lambda_x\) for ordinary constants, \(\lambda_E\) for endpoints other than \(F\), and \(\mu=w_F\lambda_F+(W_1-w_F)\lambda_E\). The five weighted nominal rows and one \(\boldsymbol\rho\) row have rank six on seven coordinates, exactly checked, with normalization \(\mu=1\) and every \(\lambda_E,\lambda_x\ne0\). In particular \(\lambda_F\) is recovered using the genuine nonzero \(w_F\); no vanishing total score is used as pivot.

The restrictions of \(\boldsymbol\delta,C\boldsymbol\delta\) to \(Z_*\) have joint rank at most one (both kill \(D_3\)), and cannot both vanish since a nonzero vector in \(V_0^\star\) is not a \(C\) eigenvector. Hence their nonzero restriction is on one eigenvalue. If that eigenvalue is \(h\ne0\), apply \(C-hI\): it lies in \(V_0^\star\) and is zero at \(h\); the nonzero \(\lambda_h\) (or \(\lambda_E\) at endpoints) forces zero. Therefore the true dirt is supported on that group. If the varying eigenvalue is 0, dirt is constant on each ordinary positive group, but it may have nonzero values elsewhere; do not suppress its actual hidden score contribution.

Project onto **ordinary** representatives \(x\notin\{0,1\}\). The endpoint receivers' contributions vanish identically in positive \(Y\) powers regardless of their physical scores or defects. For dirt supported at one ordinary group, use the [causal affine representative](../erk10-fifteen-f13-mixed-projected-terminal/README.md) with its actual \(B\boldsymbol\delta\) adjustment, taking first physical representatives elsewhere. The adjustment preserves all weighted moments by the actual \(\boldsymbol\delta^T K(Y^j\boldsymbol w)=0,\ 0\le j\le3\); its proof uses both a score sum and grade four on the physical profile. The affine dirt slope cancels in the weighted score sum. Every row difference after killing the dirt is in \(D_3\) and so maps into the visible \(\boldsymbol\rho\) line. If dirt is supported on endpoints, its receiver terms still vanish for these positive powers, so unadjusted ordinary representatives suffice. In either case all hidden axes are in \(D_3\), so their actual weighted contribution also lies in the line; the universal two-terminal-column cut applies.

If the varying eigenvalue is 0, ordinary group differences are all in \(D_3\), so take first ordinary representatives \(M\); they are strict. Allow an arbitrary physical hidden receiver sum \(\boldsymbol T\) in the ordinary columns. It is **the same at every positive power** because all high zeros have \(y=1\); no individual hidden score or tap is assumed zero. Ordinary row corrections still lie along \(\boldsymbol\rho\), so for \(k=1,2,3\) the projected equations have the form
\[
  \sum_s W_s y_s^k M_{s,x} =
       W_x\frac{y_x^{k+1}}{k+1}+\rho_x t_k-T_x .
\]
Subtract \(k=1\) from 2 and 2 from 3 to eliminate the entire actual hidden receiver sum. Put \(A(y)=y^3/3-y^2/2,\ B(y)=y^4/4-y^3/3,\ R_x=W_x/\rho_x\). At the last scored ordinary column \(z\) both differenced left sides are zero. At the preceding scored ordinary \(x\), the only possible nonzero receiver of the differenced reads is at reflected label \(Z=y_z\), since endpoint receiver terms are already zero. Thus \(X=y_x\) must satisfy
\[
    R_x(B(X)-ZA(X))=R_z(B(Z)-ZA(Z)).
\]
The exact twenty ordered pairs of distinct ordinary reflected values on the six-label mesh all fail. The new native scalar theorem checks this differenced terminal cut without imposing a zero hidden score.

## Seven nonzero labels

Grade two is pure visible. Grade three can leak only along \(\boldsymbol\rho\), and grade four along the plane \(\boldsymbol\rho,\boldsymbol x\odot\boldsymbol\rho\).

* **Invisible \(D_3\).** Then \(D_3=Z_*\), and \(D_4\)'s visible pool is a line. Each actual ordinary within-label difference and each real high-zero coordinate belongs to \(D_3\). Their \(K\) images therefore have the common visible pool line. Endpoint receiver terms are zero at positive powers regardless of scores. First actual ordinary representatives give a strict matrix with only that one common offset for all positive powers, so the universal two-terminal-column contradiction applies.
* **Leaking \(D_3\), one visible \(D_4\) line.** The line must be \(\boldsymbol\rho\), and \(D_4\cap Z_+=Z_*\). Thus actual dirt vanishes at all high zeros, is constant on ordinary groups, and constant on the endpoint copies other than \(F\) (allow an independent \(\delta_F\)). The six nominal probes give actual weighted totals \(A_x=\kappa/H'(x)\) across the seven nonzero labels, using literal scores at the two endpoint types. If an ordinary pooled score is zero, this forces \(\kappa=0\). Otherwise the difference of square tests pays \(\kappa^2\sum_{x\ne1}(x-1)/(W_xH'(x)^2)=0\), and the three relevant nonzero coefficients are \(2,6,1\). Thus dirt vanishes on the live ordinary groups. There is at most one zero-mass ordinary group \(g\). The two actual \(\boldsymbol\rho\) pairings by \(\boldsymbol\delta,C\boldsymbol\delta\) kill the possible \(\delta_g\) and the other endpoint's constant dirt, since \(g\ne1\). In their absence the same equation kills the other endpoint. This uses the actual first defect coordinate zero, so \(\delta_F\) does not enter the \(\boldsymbol\rho\) pairings. Finally weighted total \(A_1=0\) gives \(\delta_F=0\) since \(w_F\ne0\), contradiction.

### The last two-line fourth grade

Here \(D_3\) leaks and \(D_4\cap Z_+=D_2\) is a line in \(Z_*\), with \(\dim Z_*=2\). The \(V_0^\star\) line is proved by the five nominal rows and both visible cofactor rows on eight constants, using \(\mu=w_F\lambda_F+(W_1-w_F)\lambda_E\) as above. Its exact rank is seven on each of the nine meshes and every ordinary \(\lambda_x\) and \(\lambda_E\) is nonzero. The two actual dirt restrictions have joint rank at most one on \(Z_*\), so just as above one eigenvalue carries all variation. Consequently \(D_2=Z_*\cap\boldsymbol\delta^\perp\) is supported at one color (the two raw axes either have one eigenvalue or split into two distinct eigenspaces). It cannot be supported at reflected \(y=0\): there is a scored nonzero-\(y\) ordinary row and the first of those has nonzero true \(u=-y^2w/2\).

For nonzero variation eigenvalue \(h\), \((C-hI)\boldsymbol\delta\in V_0^\star\) forces dirt to live only at \(h\) (also for \(h=1\), since \(\lambda_E\ne0\)). For hidden variation, actual visible dirt is \(\alpha\lambda_x/x\), with both endpoint types retained and the first using its true \(\lambda_F\). The actual marked square coefficient
\[
 w_F\lambda_F^2+(W_1-w_F)\lambda_E^2
           +\sum_{x\ne0,1} W_x\lambda_x^2/x
\]
can vanish only when \(w_F=10,\lambda_F=0\), on each of the nine meshes; this is checked in Lean with the normalized \(\mu=1\). Thus all nonzero-\(\alpha\) hidden branches have true first endpoint score 10 and dirt zero there, *not* zero raw scores at any other endpoint.

The constructive search first takes the common-cofactor modes: visible-type dirt, or hidden-type with \(\alpha=0\). To justify its scalar narrowing, the actual ordinary differences after killing dirt lie in \(D_2\), so \(K D_2\subset D_3\) pays the correction in just \(\boldsymbol\rho\). In a varying ordinary group use the causal \(B\boldsymbol\delta\) adjustment and weighted affine intercept; for endpoint-type dirt all endpoint receiver terms are absent in positive powers. When dirt is visible, each true high-zero axis lies in \(D_2\) (if it occurs), and when dirt is hidden with \(\alpha=0\), the true hidden score vector lies in \(D_2\) by \(\boldsymbol w^T\boldsymbol\delta=0\). Thus the hidden weighted receiver sum is paid on the same line in either case. The strict ordinary representative offsets are along \(\boldsymbol\rho\) at \(k=1,2\), and affine in \(y\) times \(\boldsymbol\rho\) at \(k=3\). The actual last three scored ordinary columns (one-node and two-node moment recurrences after elimination of the last) give exactly one scalar triple: mesh 3, \((Z,X,T,L)=(12,3,6,6)\), checked in the portable module. The literal construction attempt below tests a **superset** of that survivor, namely every actual chronology of mesh 3 with these dual modes. It does not assume extra readiness of the physical endpoint.

The exceptional hidden modes \(\alpha\ne0\) are searched on all nine meshes and first actual score \(10\), leaving all other physical endpoint scores unrestricted except the true total. No cofactor-offset projection is used for this family.

## Literal constructive search on both remaining families

At \(m=7\), start with the seven nonzero labels and a second physical endpoint. Insert the remaining two physical labels (unordered multiset) from zero or any of these visible labels, representing every multiplicity, including a third or fourth endpoint. For each, the two exact independent basis axes of \(Z_*\) are its actual added coordinate if zero, or its raw difference with a fixed visible same-label representative (the endpoint representative for these differences is **other** than \(F\)). Label these \(\boldsymbol z_1,\boldsymbol z_2\). Enumerate all projective dirt values on the single varying eigenspace, including literal \(F\)-dirt when it belongs to the chosen positive support. For the hidden nonzero-\(\alpha\) family also enumerate all 12 visible line scales \(\alpha\); its first dirt is forced zero but no other copies are merged.

For each allowed \(w_F\ne0\), all physical scores have the form
\(\boldsymbol w^0+s\boldsymbol z_1+t\boldsymbol z_2\), where the remaining same-label masses go initially on fixed representatives and all true high-zero scores are initially zero. The low origin is then the scalar total at 0 minus the actual high-zero sum. Since dirt restricts nontrivially to this plane, its true linear score equation solves one coordinate with a nonzero pivot. Enumerate the other freely and check both literal squares (plus the weighted marked nominal receipts). This covers all actual splits, both for repeated endpoints and for zeros.

The rare nonzero \(\boldsymbol u\) line is determined as the kernel of dirt in \(Z_*\); it is supported at one nonzero reflected ordinate \(a\). Choose every possible first scored ordinary \(r\) in this support and normalize \(u_r=-a^2w_r/2\). Set \(\boldsymbol v=K\boldsymbol u\). It cannot be zero: after the first such score, vanishing \(K\boldsymbol u\) would force the prefix identity \(\boldsymbol u=-aY\boldsymbol w/2\) to persist at all rows, contradicting a scored ordinate distinct from \(0,a\). The same prefix induction uses the true next primitive \(K(Y\boldsymbol w)_i=0\) when \(v_i=0\). If \(\boldsymbol v\) had zero visible pool it would be in \(D_3\cap Z_*=D_2\), impossible since \(v_r=0\ne u_r\). Thus its pool is a nonzero multiple of \(\boldsymbol\rho\), **including** the actual later endpoint total.

The projective \(\boldsymbol v\) is now unique: use the visible pool \(\boldsymbol\rho\), first endpoint \(v_F=0\), actual \(v_r=0\) and \(\boldsymbol\delta^T\boldsymbol v=0\). The last two equations fix the two \(Z_*\) degrees of freedom because the kernel of dirt has nonzero \(u_r\). The two marked \(v\) probes are also checked. At a genuine first nonzero \(\boldsymbol v\) ordinate \(b\) the actual value must be
\[
                    v_b=-\tfrac a2(y_b^2w_b/2+u_b)\ne0 ;
\]
this works equally at a collision \(b=a\) and never allows \(b=0\). Normalize \(\boldsymbol v\) by the actual selected value. Every one of the seven visible groups has nonzero \(v\) pool. Besides \(F,r\), at most one physical slot can therefore have \(v=0\); before \(r\) it must be unscored or \(y=0\) with \(u=0\), and before \(b\) it must satisfy \(\boldsymbol u=-aY\boldsymbol w/2\). Both possible gaps are tested using actual raw data. All later physical orders are tried.

The true \(D_3,D_4\) bases are \(\boldsymbol u,\boldsymbol v\) and \(\boldsymbol u,\boldsymbol v,Y\boldsymbol v\). The six actual predecessor readouts use the earlier cleared identities, with \((2a/3)\boldsymbol u+(-2+4b/(3a))\boldsymbol v\), \((a^2/2)\boldsymbol u+(b^2/a-2a+d(Y-b))\boldsymbol v\), and \(K\boldsymbol v=f(Y-b)\boldsymbol v\). At each strict row exact elimination intersects all 169 potential common slope pairs \((d,f)\), retaining all physical endpoint and hidden columns. This is an actual constructive feasibility test, not a weakened argument that counts symbolic score profiles.

* Common-cofactor case (mesh 3): 44,059 literal weighted-square survivors, 531,216 genuine first-\(K\boldsymbol u\) calibrations, 177,336 physical prefixes of length five, and none reaching six.
* Nonzero visible hidden-type exception (all nine meshes, first endpoint score 10): 2,241 true score splits, 24,738 first-\(K\boldsymbol u\) calibrations, and no prefix of length five.

Neither trial yields a literal order-ten or Hensel witness. The failure is in the six actual lower-order readouts before any model-space or order-ten completion assumption.

## Independent row-basis audit and actual prefixes

The row search is independently implemented both as augmented row elimination
and as reduction of the three affine right-hand-side components against a
basis of literal predecessor columns. The cross audit compares their full
common-slope masks on **every** tested row, not only survivor counts.
Both modes passed this audit with UBSan halt-on-error. The boxed scope does
not use the earlier, superseded development manifest.

Two saved prefixes exhibit genuine passing raw reads before failure:
five physical reverse rows in the charged cofactor mode and four in the
exceptional first-score-10 mode. The independent Python checker constructs
strict triangular K prefix rows and verifies all six readouts exactly,
not merely rank membership. These are only low-graded prefixes.

## Replay and native scope

    sha256sum -c sources.sha256
    python3 -B low_data.py | diff -u scalar.log -
    python3 -B emit_low_native.py | diff -u ERK10MixedRepeatedLowResidues.lean -
    tmp=$(mktemp -d)
    bin="$tmp/m7"
    g++ -O2 -fsanitize=undefined -DCROSS_AUDIT -DSAMPLE_WITNESS -std=c++17 m7-plane.cpp -o "$bin"
    UBSAN_OPTIONS=halt_on_error=1 "$bin" mesh7.txt 0 2> "$tmp/cofactor.json" | diff -u m7-cofactor-tail.log -
    UBSAN_OPTIONS=halt_on_error=1 "$bin" mesh7.txt 1 2> "$tmp/hidden.json" | diff -u m7-hidden-exception.log -
    cmp "$tmp/cofactor.json" m7-cofactor-prefix.json
    cmp "$tmp/hidden.json" m7-hidden-prefix.json
    python3 -B verify-prefix.py | diff -u prefix-witnesses.json -
    rm -f "$tmp/cofactor.json" "$tmp/hidden.json" "$bin"
    rmdir "$tmp"
    lean --threads=1 ERK10MixedRepeatedLowResidues.lean

Native bounded arithmetic: exact constant-visible ranks (by nonzero pivots), the exceptional first-endpoint score and compensation for all nine seven-label meshes, unmarked-minus-marked square difference residues, the differenced six-label terminal obstruction, and the sole seven-label common-mode tail. The structural projections and complete literal residue replays are mathematical and computational; this is not a native global order floor.
