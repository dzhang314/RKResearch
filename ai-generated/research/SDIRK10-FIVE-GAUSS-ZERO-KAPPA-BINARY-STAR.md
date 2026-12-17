# Binary zero-parameter uncoupled openings

## Binary zero-kappa STAR: at most two dirty stages

**Theorem.** In the same real strict width-fifteen, ordinary rooted order-at-least-ten chart as the zero-kappa STAR nonbinary exclusion, suppose exactly five numerical clocks have nonzero pooled output weight, precisely two physical stages lie off them at distinct clocks in rows 2 and 3, and \(L_{32}=\kappa=0\). If the normalized quadratic defect is binary (\(g_i\in\{0,1/2\}\)), at most two physical stages have \(g_i\ne0\). This leaves the one- and two-dirty binary cases and all progression cases outside the result. No unrestricted bound changes.

### Actual phase and the fifth tap

Use \(L=A/\gamma,\ N=L-I,\ x=L\mathbf1,\ X=\operatorname{diag}x,\ M=XL-LX-L^2,\ g=Lx-x^2/2,\ h=Lg,\ d=Lx^2-x^3/3\), and \(\mu=J-I\) on scalar polynomials. The paid first-three chart of the nonbinary proof remains valid: \((X-I)g=0\), \(d=2(g+h)/3\), the normalized first clocks are \(1,y,z\) with \(y,z=2\pm\sqrt2\), and \(h_2=(y-1)/2,h_3=(z-1)/2\). They have zero defects \(g_2=g_3=0\), whereas \(g_1=h_1=1/2\). All later clocks are Gaussian and \(\gamma\) is itself a Gaussian node by the active last-column argument. Keep signed individual weights.

Write \(U=2X-1-X^2/2,\ T=(X-1)(X^2-4X+2),\ m=\mu U,\ f=g-U(X)\mathbf1\) and \(r=h-g-(x-\mathbf1)/2\). The actual \(f,r\) vanish at the first three rows. The fourth clock \(v\) has \(g_4=0\): if it had \(g_4=1/2\), then \(v=1\), and the literal \(Nf\) read zero would give \(h_4=1/2\) from \(Nf=-m(X)\mathbf1+4h/3-8g/3\). Its \(d\) and its three strict moment targets would then copy row 1 in the first-three Vandermonde solve, a true padded duplicate. Literal contraction contradicts the unconditional fifteen-stage floor. Thus \(f_4=-U(v)\ne0\), as \(U\)'s two roots are the outsiders. The actual \(V=(\mathbf1,x,x^2,g)\) is invertible on the first four. In particular \(F_4=ME_2\) restricts injectively there, since the actual leading block of \(M\) has diagonal \(-1\). This includes a fourth Gaussian clock equal to \(1\).

Put \(j=N^2g\), a genuine grade-four zero-model column. At row 4, the first-three identity \(h_i=g_i+(x_i-1)/2\) gives
\[
 (Lh)_4=2h_4-(g_4+U(v))/2,\qquad
 j_4=f_4/2.
\]
Indeed \(N(x-\mathbf1)=g-U(X)\mathbf1=f\), so \(N h_4=N g_4+f_4/2\). Both \(Mf\) and \(j\) belong to \(F_4\) and vanish at the first three; \((Mf)_4=-f_4\). Therefore \(Mf=-2j\) globally. The independent first-three reads of \(g,h,Xh\), and \(j_4\ne0\), also give \(F_4=\operatorname{span}(g,h,Xh,j)\).

The exact scalar identity \(m=2(X-1)/3+(X-5)U/3\) converts the true \(Nf\) read into
\[
 Nf=(X-5I)f/3+4r/3,\qquad
 Nr=j-f/2,\qquad Xf=f+T(X)\mathbf1/2.
\]
Apply \(N\) to the first relation and use \(Mf=-2j\) and \(M=[X,N]-I-2N-N^2\). This yields the actual, undivided phase identity
\[
 N^2 f=-2(X-I)Nf+\tfrac32 NT(X)\mathbf1.
\]
At the fifth clock \(w\), \(N^2 f\) is zero (the earlier \(Nf\) reads through row 4 are zero), \(Nf_5=L_{54}f_4\), and \((NT(X)\mathbf1)_5=L_{54}T(v)\). Since \(T(v)=2(v-1)f_4\), the literal tap must satisfy
\[
                      L_{54}(3v-2w-1)=0.             \tag{1}
\]
We will use (1) only after earning \(v\ne1\). Then the affine factor never vanishes for Gaussian \(v,w\): for \(w=1,v\) this is immediate, and for the other cases the existing sixty Gaussian-ratio units in the STAR replay prove it. Thus \(L_{54}=0\), giving \(Nf_5=0\).

### Signed terminal capacity and the last chronological cut

Write \(n_d\) for the number of dirty physical sites, all at the Gaussian clock \(1\). The two outsiders are dead singleton stages; the five positive Gaussian pools are exactly the labels with individually weighted sites. By the previously paid dirty five-active exclusion, \(qG=0\). The last four physical stages are Gaussian; the already audited terminal argument gives their active distinct labels and nonzero \(K_i\), for \(K=qM\). That argument also gives \(KG=0\), \(K=0\) individually at the two outsiders, and zero \(K\)-pool at every Gaussian label. Thus there are at least \(2+2+2+2+1=9\) clean Gaussian stages: a pair at each of the four terminal \(K\)-labels, plus a clean site at the fifth positive Gaussian pool. Among thirteen Gaussian stages this gives \(n_d\le4\).

Suppose \(n_d\ge3\), leaving at most ten clean Gaussian stages. The previously paid signed terminal \(h\) argument is unchanged: \(q\,\operatorname{diag}h\) belongs to \(\operatorname{span}(K,KY)\) and pooled \(K h=0\) on every Gaussian label, so the pooled \(q h\) and \(q h^2\) are zero. At a label with at most two individually weighted sites and positive pooled mass these two moments force the active \(h\)'s to be zero, even with signed weights. At least two of the four terminal \(K\)-labels have at most two individually weighted sites (three high counts alone would already require \(9+2+1\) clean Gaussian stages). The affine coefficient multiplying \(K\) in \(q\,\operatorname{diag}h\) has two distinct zeros there, proving \(q\,\operatorname{diag}h=0\). In a two-clean-site \(K\)-label, both clean \(h\)'s are now zero by the terminal active read and pooled \(K h=0\); a fifth-label single clean read has zero \(h\) by its positive pool. A clean Gaussian label with nonzero \(h\) therefore needs an extra clean site beyond the baseline nine.

The fourth stage is clean and satisfies \(h_4=3m(v)/4\ne0\) by the true \(Nf\) relation. Indeed \(-6m=X^3-9X^2+18X-6\) is Eisenstein at 3 and every Gaussian ratio lies in a field of 2-power degree (the centered quintic is odd, with nonzero roots obtained by solving a quadratic in the squared deviation and taking square roots). Thus \(n_d=4\) is impossible: there is no extra clean Gaussian site. If \(n_d=3\), there is precisely one extra clean Gaussian site, and the only Gaussian clean label with nonzero \(h\) is \(\alpha=v\).

In this last case the genuine \(j\) gives a further signed moment without a new scan. The row \(K\,\operatorname{diag}j\) annihilates \(E_3\), because \(jE_3\subset E_7\); it is supported on the clean Gaussian sites. Its pool at the fifth (nonterminal) Gaussian label is zero. If that label has one clean site then the \(K\)-pool makes its single coefficient zero. Otherwise it is \(\alpha\) and has two clean sites; one has \(h_4\ne0\), is dead by \(q\,\operatorname{diag}h=0\), and the other is active by the positive pool and has \(h=0\). Then the pooled \(Kh=0\) makes the fourth \(K\)-coefficient zero, and the pooled \(K=0\) makes its partner zero. Thus at most four Gaussian pools of \(K\,\operatorname{diag}j\) remain, and the paid pure marks of degrees \(0,1,2,3\) force them all zero. At every terminal label with exactly two clean sites their opposite nonzero \(K\)'s force equal clean \(j\)'s; pooled \(qj=0\) (the genuine grade-four zero-model column with degree-four Gaussian cardinals) and positive mass force both to vanish. The fifth label if singleton clean also has \(j=0\) by its positive mass. It follows that nonzero clean Gaussian \(j\)-reads, like those of \(h\), occur only at \(\alpha\).

If \(\alpha=1\), take the first physical stage at a Gaussian clock \(\beta\ne1\); all previous \(T\)-reads are zero and \(F_4=\operatorname{span}(g,h,Xh,j)\) is zero there. The genuine primitive of \(T\) has literal diagonal \(T(\beta)\) there and zero-model defect in \(F_4\), forcing \(\mu T(\beta)=0\). The existing twenty Gaussian-ratio units exclude that. Hence \(v=\alpha\ne1\), and (1) gives \(L_{54}=0\) and \(h_5=2g_5+3m(w)/4\). If \(w\ne1\), then \(g_5=0\) and \(h_5\ne0\), hence \(w=\alpha=v\). The fifth clock, \(g,h,d\), and thus the four true strict moment targets \(N\mathbf1,Nx,Nx^2,Ng\), are precisely row 4's. The invertible first-four \(V\) gives a padded duplicate of row 4. If \(w=1\) and \(g_5=1/2\), the same comparison with row 1 gives a padded duplicate, since \(m(1)=-2/3\) yields \(h_5=1/2\). If \(w=1,g_5=0\), it gives \(h_5=-1/2\) at the second clean visible label \(1\ne\alpha\), impossible. This excludes \(n_d=3\) and proves the claimed bound.

**Existing exact evidence only.** The terminal and first-four payments are those in [the nonbinary case](SDIRK10-FIVE-GAUSS-ZERO-KAPPA-NONBINARY-STAR.md). The unchanged shared source [replay](sdirk10-five-gauss-width15.py) already checks \(3v-2w-1\ne0\) in `--star-two-early-outsiders` (all sixty distinct non-\(1\) ordered Gaussian ratios), and \(\mu T(\beta)\ne0\) in `--zero-kappa-star-rank-three` (twenty non-\(1\) ratios); the scalar products over the exact \(p=211\) place are respectively \(103,172\). The first scalar is independent of \(\kappa\); its old selector name does not assume a physical nonzero \(\kappa\) in this use. There is no new runnable arithmetic, no claim for \(n_d=1,2\), and no progression conclusion.

## Binary zero-kappa STAR: two dirty rows cannot have unequal cubic defect

**Result.** In the real strict width-fifteen order-ten zero-\(\kappa\) STAR chart with exactly five nonzero Gaussian pools and the two distinct singleton outsiders in physical rows 2 and 3, suppose \(g_i\in\{0,1/2\}\) and there are exactly two dirty rows. Both dirty cubic reads are \(h_i=1/2\). Equivalently, the unequal-\(h\) two-dirty chart is impossible. One dirty row, two equal-\(h\) dirty rows, and all progression charts remain open in this result; no unrestricted 15–17 change.

Use the preceding binary proof's \(L,N,x,X,M,g,h,d,j=N^2g,U,T,m\), the actual \(F_4=\operatorname{span}(g,h,Xh,j)\), and the paid phase \(L_{54}(3v-2w-1)=0\) at the fourth and fifth clocks \(v,w\). In particular \(g\) is supported on clock \(1\), \(g_1=h_1=1/2\), the fourth is clean with \(h_4=3m(v)/4\ne0\), and the two literal outsider roots \(y,z\) satisfy \(X^2-4X+2=(X-y)(X-z)\). The signed terminal argument giving \(q\,\operatorname{diag}h=0\) applies unchanged: there are eleven clean Gaussian sites, whereas three large terminal active counts would require twelve clean sites. Each Gaussian label with a nonzero clean \(h\)-read costs one extra clean Gaussian site above the baseline nine. Thus there are one or two such labels, and any outside site with nonzero \(h\) is irrelevant to this count.

Assume the two dirty \(h\)-reads differ. The actual \(g\) and \(g h\) are independent on those two rows, so \(GE_3\) has dimension two and is supported on the dirty sites. It is contained in \(F_5\); hence the restriction of \(F_5\) to all clean sites has dimension at most four. In particular, a bank of four independent clean restrictions fills that restriction.

### Two visible clean Gaussian labels

Let \(\alpha,\beta\) be the two clean Gaussian labels with nonzero \(h\). The columns \(h,Xh,X^2h\) are independent on the clean sites (use the two distinct outsider values with nonzero \(h\) and either Gaussian label). The actual Gaussian nodal column \(P_{\rm G}(X)\mathbf1\) is in \(F_5=ME_3\) by the paid degree-four pure marks. Its restriction is independent of the three \(h\)-columns: otherwise their quadratic coefficient has roots \(\alpha,\beta\), and the two literal outside reads give exactly the forbidden signed ratio from the existing fifty comparisons. Thus \(F_5\) is zero at every clean Gaussian label outside \(\{\alpha,\beta\}\).

Take the first physical **clean** stage \(t\) at any other Gaussian label. It exists by the positive Gaussian pools and \(qG=0\); there is no assumed numerical order. The actual grade-four column
\[
 S(X)\mathbf1-2S(1)g,\qquad
 S(X)=(X^2-4X+2)(X-\alpha)(X-\beta),
\]
vanishes on all earlier physical sites. On earlier clean sites this follows from their clocks in \(\{y,z,\alpha,\beta\}\); on earlier dirty sites \(x=1,g=1/2\). Its true strict \(N\)-read at \(t\) is therefore zero, and its first primitive model for \(N\) is \(\mu S(t)\). The difference belongs to \(F_5\), whose \(t\)-read is zero. Hence \(\mu S(t)=0\). No projected or order-\(>10\) tree substitutes for this physical comparison. The exact 150 scalar units below contradict it.

### One visible clean Gaussian label

First the sole such label is \(1\). Indeed, unless \(v=w=1\), the factor \(3v-2w-1\) is nonzero: use the preceding sixty Gaussian-ratio guards when \(v\ne1\) and the literal \(2(1-w)\) when \(v=1,w\ne1\). Thus \(L_{54}=0\), so \(N(g-U(X)\mathbf1)_5=0\) and \(h_5=2g_5+3m(w)/4\). If \(g_5=1/2\), then \(w=1,h_5=1/2\), and the actual four strict moment rows duplicate row 1 through the invertible first-four \(V\). Otherwise \(g_5=0,h_5\ne0\), and \(w=v\) would duplicate row 4 by the same strict comparison. Thus \(v,w\) would give two distinct clean \(h\)-visible Gaussian labels. It follows \(v=w=1\), and \(h_4\ne0\) makes \(1\) the sole visible Gaussian label.

Let \(\beta\) be the first physical Gaussian clock different from \(1\). It is clean and has \(h_\beta=0\); all earlier \(T\)-reads are zero. The nonzero existing \(\mu T(\beta)\) guard and the true \(F_4\) primitive error force \(j_\beta\ne0\): otherwise all of \(g,h,Xh,j\) vanish there and the literal strict \(NT\)-read would require \(\mu T(\beta)=0\). Then \(h,Xh,X^2h,j\) are independent on the clean sites (use \(y,z,1\) and \(\beta\)) and fill the clean \(F_5\) restriction. As \(Xj\in F_5\), its clean restriction differs from \(\lambda j\) by a quadratic multiple of \(h\) for some real \(\lambda\). The read at \(\beta\) gives \(\lambda=\beta\). At any clean Gaussian label other than \(1,\beta\), \(h=0\) and \(x-\beta\ne0\), so \(j=0\) also. Hence all of \(F_5\) is zero there. At the first such physical label \(t\), the true grade-four \((X-\beta)T(X)\mathbf1\) vanishes on all earlier rows, and its strict primitive gives the forbidden \(\mu((X-\beta)T)(t)=0\) from the existing sixty guards. This completes the unequal-\(h\) proof.

### Exact replay, compatibility, and scope

The preceding binary bound applies. The two-visible-label test is only one pure scalar probe per choice: the fixed Gaussian quintic splits into five simple nonzero roots at 211, so every Gaussian ratio and the coefficients of \(S,\mu S\) have integral reductions at the same place, with monic degree four and degree-five leading term \(1/5\) respectively. The normalized roots are distinct at this place. Iterate over the five possible \(\gamma\)'s, the unordered pair \(\{\alpha,\beta\}\), and three other \(t\)'s; the counts are \(60,30,60\) according as \(1\) is absent, is \(t\), or is in the pair. Each actual ratio triple belongs to one of these residue cases; the products \(58,165,92\) are all nonzero. No actual tap, pooled weight, or outside stage value is specialized.

Run `python -B sdirk10-five-gauss-width15.py --zero-kappa-star-binary-two-dirty`. The assertion-enabled replay exits zero with stdout SHA256 `6be5ce147fd80917e952550d0746f6eb86eef4f1d871ffb9584906d4d502b00e`. All earlier mode outputs are byte-identical. This does not claim that a one-dirty row or two dirty rows with equal \(h=1/2\) can be excluded.
