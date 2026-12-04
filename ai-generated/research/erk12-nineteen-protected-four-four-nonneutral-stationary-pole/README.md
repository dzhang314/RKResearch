# A genuine reverse pole and the last fixed score in the stationary nonneutral four/four case

**Result.** Assume the stationary alternative in the [original nonneutral rank theorem](../erk12-nineteen-protected-four-four-nonneutral-rank/README.md): real strict original width nineteen, ordinary order twelve, all protected nonneutral four/four flags, and \(K\operatorname{diag}(\mathbf w)\subset K\). Let \(a\) be the later positive \(Q\)-root failure and \(j\) its original physical index. Then \(j\le16\). It is the **last nonterminal nonzero adjusted ordinary weight of amplitude zero** and **last actual nonzero \(\rho\)-read on the \(a\)-fibre**, with the normalization below. At least one adjusted nonunit score after \(j\) has a genuine nonzero tap from \(j\). The ten distinct numerical clocks carrying \(\boldsymbol\omega^\top\) satisfy a further chronology cut: at most six of them occur after \(j\), all roots of one nonzero sextic. Every nonzero \(\rho_i\) at \(a\) with \(\widehat b_i=0\) has a genuine direct outgoing tap to a later adjusted zero-amplitude \(Q\)-score no later than \(j\).

The two apparent simple poles in the reverse advances \(\boldsymbol\omega^\top A\) and \(\widehat{\mathbf b}^\top Y^3A-\widehat{\mathbf b}^\top Y^4/4\) cannot **both** cancel. This gives the actual distinct-successor alternatives below. This is a condition on original \(A\) with specified adjusted rows, **not** an ordinary ERK12 tableau with new weights or an unrestricted width exclusion.

Use the preceding theorem's \(Y=I-C\), \(Y_i=1-c_i\), cubic \(P,Q\) with \(F=QP\), \(\mathbf w=A\mathbf d\), \(W_d=\operatorname{diag}(\mathbf w)\), and single-clock single-amplitude \(\mathbf h^\top\). Write
\[
 \begin{gathered}
 \eta\coloneqq Y_{18}\ne0,\quad y_*\coloneqq1-a,\quad
 \widehat{\mathbf b}^\top\coloneqq\mathbf b^\top+\mathbf h^\top/\eta^2,\quad
 \boldsymbol\omega^\top\coloneqq\widehat{\mathbf b}^\top W_d,\quad
 \boldsymbol\rho^\top\coloneqq\mathbf s^\top-(s_{18}/h_{18})\mathbf h^\top,\\
 t(y)\coloneqq T(1-y),\qquad p(y)\coloneqq P(1-y).
 \end{gathered} \tag{1}
\]
Here \(t\) is a nonzero multiple of \(y-y_*\), \(\boldsymbol\omega^\top=\boldsymbol\rho^\top t(Y)\) at every coordinate, and \(\widehat b_{18}=\omega_{18}=\rho_{18}=\omega_{19}=\rho_{19}=0\). For the last \(\rho_{19}=0\), the terminal indicator belongs to \(E_6\). The original Cauchy formula in forward abscissae is \(S=\nu/B_{11}\): \(T\)'s only zero is already a \(Q\)-root, so the shared fixed polynomial is proportional to \(Q\). All eleven effective abscissae have nonzero pooled \(\rho\)-weights, including \(a\), and no other clock has any nonzero \(\rho\)-entry. Indeed on any other clock the constant and mixed \(\mathbf s^\top\)-pools vanish and the row kills local \(U\), hence its restriction lies in \(K\). This makes the \(\rho\)-restriction zero also if the clock is \(c_{18}\), by normalization at 18. Thus \(\boldsymbol\omega^\top\) has exactly the other ten numerical clocks. Pooling is not used on causal advances.

## The final adjusted zero-amplitude score is a known physical failure

On every individual adjusted-scored nonterminal row,
\[
       w_i=p(Y_i)\quad\hbox{or}\quad Q(c_i)=0,\quad w_i=0.
 \tag{2}
\]
To verify this, the true square \(w^2-P(c)w\) and the original marker \(F(c)-\mathbf e_{19}-Q(c)w\) are both actual columns of \(U\). For either column \(\mathbf v\), \(B\mathbf v\) is a multiple of the single-clock row \(\mathbf h^\top\). Its \(v_i\) is constant on the support of \(\mathbf h^\top\), where both \(c_i,w_i\) are constant and the terminal is absent. The 18-normalization thus gives \(\widehat b_i v_i=0\) at every individual original site. The square and marker give (2). The only additional apparent zeros in (2) would be roots of \(P\); none carries an adjusted score. At such a root the [nonshared-fibre census](../erk12-nineteen-nonneutral-cauchy-fixed-roots/README.md#3-exact-rank-saturation-and-supported-comparison-row) gives \(\mathbf1^\xi\in U^\xi\) since \(TQ\ne0\) there. Its localized ordinary row is thus in \(K\), and its adjusted version vanishes, including at \(c_{18}\) by the same normalization. The true terminal is the only adjusted-scored zero-amplitude unit (the marker excludes all other such units).

On any of the three fixed \(Q\)-root fibres \(\xi\), the localized row
\[
 \boldsymbol\delta_\xi^\top
 \coloneqq
 [\,\widehat{\mathbf b}^\top(p(Y)-W_d)\,]^\xi/
                 [P(\xi)\omega_\xi]                                      \tag{3}
\]
is the normalized constant-failure detector; \(\omega_\xi>0\) here is the fixed **ordinary Lobatto weight**, not an entry of the row \(\boldsymbol\omega^\top\). Indeed the original Cauchy residues give \(P(\xi)b^\xi\mathbf1-b^\xi w=P(\xi)\omega_\xi\), unchanged by adjusting with \(\mathbf h^\top\) since its localized constant and \(w\)-pools vanish. The row in (3) kills local \(w\) by the square. It kills \(U^\xi\) by \(BU^\xi\subset K\), which annihilates both \(1,w\), and by \(\mathbf h^\top W_d=w_{18}\mathbf h^\top\). It vanishes at 18.

Why does that determine its physical support? Drop index 18 **only from the local feature evaluations** in \(K^\perp\). Those evaluations are now the full coordinate space at every fibre, since \(K=\mathbb R\mathbf h^\top\) with \(h_{18}\ne0\). Dropping 18 cannot change the first failure to represent the constant on a prefix by local pure features: its own feature row, including its constant value, was already a linear combination of physically earlier ones at the same clock, since \(h_{19}=0\). On the remaining full coordinate block there is exactly one row sending the independent constant to one and the pure room to zero. At the first failing prefix such a row exists supported on that prefix, and its newest coefficient must be nonzero. By uniqueness it is (3). This is an argument about features; neither \(A\) nor any Butcher weight is folded.

By (2) the support of (3) is exactly the adjusted nonzero zero-amplitude scores at that fibre. The three fixed failures are physical 1 at the origin, the earlier positive \(Q\)-failure, and finally \(j\) at the later root \(a\). Consequently \(j\) is the last nonterminal adjusted score of amplitude zero, \(\widehat b_j\ne0\), \(w_j=0\).

## A single row gives a sextic and a true outgoing path

The original adjusted marked primitives, obtained as in the [two last clocks calculation](../erk12-nineteen-nonneutral-four-three-four-peer-reverse-inlet/README.md), have exact identities
\[
 \widehat{\mathbf b}^\top YA=\widehat{\mathbf b}^\top Y^2/2+\alpha\boldsymbol\omega^\top,\qquad
 \widehat{\mathbf b}^\top Y^2A=\widehat{\mathbf b}^\top Y^3/3+\beta\boldsymbol\omega^\top,\quad\alpha\ne0 . \tag{4}
\]
The first is equation (6) of the preceding rank theorem, using its nonzero \(\mathbf h^\top A\). The genuine second defect is in \(\operatorname{Ann}E_8=\langle\mathbf h^\top,\boldsymbol\omega^\top\rangle\) also after the adjustment (only \(\mathbf h^\top,\mathbf h^\top A\) terms are added). Its zero 18 entry clears any independent \(\mathbf h^\top\)-term. In particular the first equation at \(j\) gives a genuine outgoing tap to a later adjusted nonunit marked score. That score is before 18 and has nonzero amplitude by the previous section, so \(j\le16\).

Let \(Jf(y)=\int_0^y f(v)\,dv\). Set
\[
  \mathbf r^\top\coloneqq\widehat{\mathbf b}^\top Y(p(Y)-W_d),\qquad
  I(y)\coloneqq J[yp(y)](y).
 \tag{5}
\]
The support of \(\mathbf r^\top\) is exactly the adjusted zero-amplitude scores at the three fixed \(Q\)-roots, so its advance vanishes at and after \(j\). On the other hand its entire original advance has the form
\[
           \mathbf r^\top A=\widehat{\mathbf b}^\top I(Y)
                           +\boldsymbol\rho^\top R_3(Y),\qquad \deg R_3\le3 .
 \tag{6}
\]
In fact the marked primitive discrepancy for the degree-four \(yp(y)\) lies in \(L_5\); the terms from adjusting the single-clock \(\mathbf h^\top\) remain in \(L_5\). The other advance \(\boldsymbol\omega^\top YA\) is genuine in \(L_5\) because \(\boldsymbol\omega^\top\) is a nonzero multiple of \(\mathbf h^\top A\), a third-grade adjoint. All terms of (6) have zero read at 18, since \(I(0)=0\), \(\widehat b_{18}=\rho_{18}=\widehat b_{19}Y_{19}=\omega_{19}=0\). The zero-at-18 part of \(L_5\) is precisely \(\boldsymbol\rho^\top\mathcal P_3(Y)\) by (1) and the rank theorem. This proves (6).

The fixed-field replay checks \(I(y_*)\ne0\) at **all twenty ordered** choices of the two positive \(Q\)-roots. Thus (6) at \(j\) gives \(\rho_jR_3(y_*)=-\widehat b_jI(y_*)\ne0\). At a later actual \(a\)-read \(\widehat b_i=0\) (any adjusted score there would have \(\omega_i=0\), hence \(w_i=0\)). Equation (6) now forces \(\rho_i=0\). At every unscored \(a\)-read with \(\rho_i\ne0\), (6) gives \((\mathbf r^\top A)_i=\rho_iR_3(y_*)\ne0\), the asserted direct actual tap to some later adjusted zero-amplitude \(Q\)-score by physical \(j\). There is at least one such unscored read because the mixed \(\rho\)-pool on \(a\) is nonzero while \(\widehat b_iw_i=0\) throughout that fibre.

For any \(\omega_i\ne0\) after \(j\), use \(w_i=p(Y_i)\), \(t(Y_i)\ne0\) and \(\rho_i=\widehat b_i p(Y_i)/t(Y_i)\) in (6). All such reflections satisfy the same equation
\[
                 t(y)I(y)+p(y)R_3(y)=0 .                       \tag{7}
\]
Its degree is at most six and its value at \(y_*\) is \(p(y_*)R_3(y_*)\ne0\). Thus at most six distinct \(\omega\)-clocks can occur after \(j\), without assuming that later rows have distinct clocks. At least four of the ten actual \(\omega\)-labels have occurred by \(j\) with no occurrence after it.

## The two reverse residues cannot both vanish

The genuine third and fourth adjoint advances, and the cubic ordinary marked discrepancy, give on the original tableau
\[
 \begin{aligned}
 \boldsymbol\omega^\top A&=\boldsymbol\rho^\top U_2(Y),\\
 \widehat{\mathbf b}^\top Y^3A-\widehat{\mathbf b}^\top Y^4/4
                          &=\boldsymbol\rho^\top V_2(Y),\\
 \boldsymbol\omega^\top YA&=\boldsymbol\rho^\top W_3(Y),
 \end{aligned}                                                  \tag{8}
\]
where the subscripts bound degrees. The first two are in \(L_4\), the last in \(L_5\); evaluating at 18 removes the invariant coefficient exactly as in (6). Suppose \(U_2(y_*)=V_2(y_*)=0\). Dividing these **polynomials** by the nonzero affine \(t\) makes the first two right sides ordinary affine multiples of \(\boldsymbol\omega^\top\) everywhere, not just off \(a\).

We spell out why the [previous three-distinct-clock determinant](../erk12-nineteen-nonneutral-four-three-last-three/README.md#2-the-two-latest-distinct-nonzero-marked-scores) now applies even though the last row in (8) need not be divisible by \(t\). There are at least six distinct nonzero adjusted marked clocks: adjustment by \(\mathbf h^\top\) preserves all scalar moments, and otherwise the ordinary positive integral of \(y\) times the square of their degree-at-most-five vanishing polynomial would be zero. Let \(u,v,x\) be the latest three distinct nonzero adjusted marked reflections in decreasing physical order. Equations (4) calibrate \(\beta/\alpha=2u/3\) and \(w_v/w_u=(v/u)^2(3-2v/u)\). As in that exact calculation, an \(\omega\)-active unit cannot intervene after the latest \(v\), by the two marked primitive equations. If \(w_v=0\), the actual \((\boldsymbol\omega^\top A)_{i(v)}\ne0\) from the later \(u\) taps, contradicting its affine \(\omega\)-multiple. Thus \(w_u,w_v\ne0\), and in particular neither \(u\) nor \(v\) is \(y_*\).

The first two affine multipliers in (8) are now fixed by the two latest reads, as in [equations (3)–(5) of the contact proof](../erk12-nineteen-nonneutral-four-three-last-three/README.md#3-third-clock-contact-and-every-late-interruption), with no exceptional invariant row at *any* index. The two equations alone exclude the unit and zero-amplitude repeat-\(u\) interruptions. The sole use of a third, marked \(\omega\)-advance in that proof is at a zero-amplitude repeat at the calibrated \(v\) (ratio \(v/u=2\)). Here \(\omega_i=0,\ Y_i=v\ne y_*\), hence \(\rho_i=0\), so the true last right side of (8) is zero exactly as required. The normalized left side is \(-4/3\). All nonzero-amplitude \(u,v\) aliases are uniform by (2). The subsequent third-clock determinant is \(9s^2(r-s)^2(2r-3)(s-1)\ne0\), \(r=v/u,\ s=x/u\). No assumption on whether \(x=y_*\) is needed. This contradiction proves
\[
                  (U_2(y_*),V_2(y_*))\ne(0,0).                 \tag{9}
\]

There is a useful physical consequence of (9). Fix any unscored \(\rho_i\ne0\) on \(a\), and pool the outgoing taps of its actual column by later nonzero reflections with coefficient \(\widehat b_kY_k A_{ki}\). The zeroth and first moments of these pools vanish by (4), because \(\widehat b_i=\omega_i=0\).

* If \(V_2(y_*)\ne0\), their second moment is nonzero by (8); at least **three distinct later nonzero reflected clocks** have nonzero pooled taps.
* If \(V_2(y_*)=0\), all three moments vanish but \((\boldsymbol\omega^\top A)_i\ne0\). Either at least **four** distinct nonzero reflected clock pools are nonzero, or the nonzero \(\omega\)-advance requires an actual \(\omega\)-active unit tap or a nonzero amplitude-weighted tap sum on a later nonunit clock with zero total ordinary marked tap there. With at most three nonzero pools the Vandermonde matrix forces all ordinary marked pools to be zero. Such a nonuniform nonunit group must contain, with actual nonzero contributions, both \(w=0\) and \(w=P(c)\ne0\) by (2). Its forward label is either the origin or the **earlier positive \(Q\)-root**: \(a\) has no \(\omega\) anywhere. These exceptions name actual original weighted taps, not merely an available clock.

If \(j=16\), only physical 17 can contribute to the nonzero marked advances in (4). Its reflection is \(2y_*/3\), and its amplitude \(p(2y_*/3)\ne0\). At \(j\) the two original left sides in (8) respectively give \((w_{17}/Y_{17})\widehat b_j y_*^2/2\ne0\) and \(-\widehat b_j y_*^4/36\ne0\). Both residues are therefore nonzero in this extremal case, so every active unscored \(a\)-read has the three distinct successor pools above.

**Scope.** This excludes simultaneous cancellation of the two key poles and restricts the true physical chronology, without excluding every stationary tableau. The sole new fixed calculation is a degree-four primitive checked over the original characteristic-zero fixed field. The independent, source-pinned symbolic third-clock calculation is replayed unchanged, not specialized to a numerical free clock. No native Lean result is claimed.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    python -B check.py
    python -B ../erk12-nineteen-nonneutral-four-three-last-three/replay.py
