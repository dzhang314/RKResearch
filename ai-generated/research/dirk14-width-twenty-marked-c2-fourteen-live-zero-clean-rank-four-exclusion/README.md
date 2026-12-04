# Fourteen dirty labels with no actual clean row cannot have fifth pure rank four

**Scope.** In the real width-20 order-14 marked \(C(2)\) chart \(c_s=1,\ b_s\ne0,\ e_6=13,\ e_7=15,\ e_{11}=19\), assume fourteen distinct dirty labels and **no nonterminal clean weights**. All-singleton dirties are impossible without a fifth-rank assumption. The remaining one-pair case has a literal weighted dirty pair with unequal sixth head values at a fixed Lobatto clock; it is impossible when \(f_5=4\). The pair branch with \(f_5=3\) is open.

## 1. Literal masks and the weighted repeated pair

The [terminal contrast](../dirk14-width-twenty-marked-live-q-label-cap/README.md) puts \(F_5\subset K\) and \(f_5\ge3\), where \(K\) consists of literal joint-zero axes. Each literal ghost axis is in the genuine retained \(\bar E_6=\operatorname{Ann}(q\mathcal P_5)\); its scalar component must vanish by the ordinary positive \((1-c)\) Gram, because its single weight is zero. Thus it is an actual \(F_6\) axis on the full tableau (terminal-zero).

Five or more such masks are impossible. Indeed the outside \(F_7\) trace would have dimension at most two. On the first three distinct proper unmasked clocks \(a_1,a_2,a_3\), clear the masks from the degree-six inputs \(x\prod_{i=1}^3(x-a_i)Q(x)\), \(\deg Q\le2\). Those inputs vanish on the whole chronological prefix after the genuine clearing. The three outside \(F_7\) primitive values then have rank three by the four-double-root argument, contradiction. Three masks are also impossible here: \(F_5=K\) and \(f_4=2\) would contradict the [two-debut primitive rank test](../dirk14-width-twenty-marked-rank-six-zero-pool-projection/README.md#2-the-actual-ghost-count-excludes-eight-and-nine-labels-without-c2). The count leaves exactly four masks, fifteen dirty rows, and just one pair at the same numerical clock.

The pair cannot have both output weights zero. If its pooled \(q\) is nonzero, the [same-clock shear](../dirk14-degree-six-causal-same-clock-shear/README.md) sets the earlier \(q\)-entry zero. It is paid: their rooted profiles agree through grade five because \(F_5\subset K\), the later weight is zero, exact \(D_1=0\), and both individual \(q\)-entries and their pool are nonzero. The new \(q\) is the transformed true \(\operatorname{Ann}E_{11}\) generator by covariance through grade eleven, so all lower ranks are unchanged. This produces five impossible true ghost axes. If the pair's \(q\)-pool is zero, its constant pair indicator is in \(\bar E_6\) and has zero scalar part by the same weighted Gram because both ordinary weights vanish. It is a genuine \(F_6\) mask. The identical three-debut refund with four literal axes plus this constant same-clock mask again contradicts the at-most-two outside \(F_7\) directions.

The maximal clock-invariant part of \(F_6\) is therefore exactly \(K\). A nontrivial extra localized vector would have to be on that pair (all other dirty labels are singleton), have both coordinates nonzero by the true \(q\)-annihilation, and vanish pointwise against \(b\), since its \(b\)-weighted vector lies in \(q\mathcal P_4\) and is supported at one clock. This would make both ordinary pair weights zero, just ruled out. Hence the actual head bands are \(F_6=K+\mathbf w\mathcal P_1\), \(F_7=K+\mathbf w\mathcal P_2\). Their head values on the pair **must differ**: otherwise all \(E_7\) values agree there, so the coordinate difference belongs to \(\operatorname{Ann}E_7=q\mathcal P_4\), which cannot be supported at one clock given the other thirteen dirty labels.

The true terminal card has scalar part \(b_s S\) with \(S=xD\), \(D=L_7'\): it vanishes at the literal first origin, is normalized at the terminal, and is orthogonal to \(\mathcal P_5\) for \((1-x)dx\) by the marked terminal \(E_7\) representation. This is the same fixed-C(2) card argument as for the fifteen-label mesh. Thus on the actual dirty rows \(S=\mathbf w R\) for a polynomial \(R\) of degree at most two. At the one repeated clock \(\zeta\), the two unequal \(\mathbf w\) values force \(R(\zeta)=S(\zeta)=0\). In particular \(\zeta\) is either zero or one of the six proper Lobatto roots. On all other dirty clocks,
\[
                     \frac{S(x)}{x-\zeta}=\mathbf w R_1(x),
                               \qquad \deg R_1\le1 ,
\]
by factoring \(R=(x-\zeta)R_1\). This identity does not impose an artificial value at either repeated row.

## 2. With \(F_5=K\), the duplicate must occur between the fourth and fifth proper debuts

Now assume \(f_5=4\). The principal dirty array inherits the genuine low laws of the pinned [first-five rank-four analysis](../dirk14-width-twenty-marked-c2-fifteen-live-rank-four-exclusion/README.md). The first three distinct proper dirty debuts have nonzero heads by its three-primitive detector: a repeated earlier clock, including zero, costs no additional root of the scalar input. If the second copy of \(\zeta\) preceded the fourth proper debut, the inputs \(p=x(x-a)(x-b)(x-c)\) and \(xp\) at both copies and their dirty predecessors would vanish. Their two primitive affine multipliers would both vanish at \(\zeta\), by the unequal head values. Yet they are independent on the first three proper heads by four double roots in a primitive of degree at most six. Thus the second copy is after the fourth proper debut.

If the second copy were after the fifth proper debut, the original fifth collision would apply unchanged to the distinct actual prefix through that fifth. The only original zero clock is the literal first row in that prefix. Hence the second copy must be **between the fourth and fifth proper debuts**. The first-four constant-affine comparison does apply: the first four proper dirties have no earlier repeat, the initial origin is true, and their fourth diagonal vanishes by the genuine commutator. It gives normalized \(V,d\) and \(\ell_4\) as in the pinned [one-clean contact proof](../dirk14-width-twenty-marked-c2-fourteen-live-one-clean-rank-four-exclusion/README.md). The scalar \(p_4=x(x-d)V\) vanishes through both copies of \(\zeta\), so the two distinct head values at the same clock give \(\ell_4(\zeta_*)=0\). If \(\zeta=0\), this forces \(t=7/22\) and the real first-three discriminant fails. Otherwise \(\zeta\) is proper, \(\zeta_*=t(22t-7)/(15(4t-1)(3t-1))\), and this is one of the first four normalized proper clocks. The exact contact identities leave \(t=2/7\) if \(\zeta_*=d\), or the quartic in the one-clean packet if \(\zeta_*\) is a root of \(V\). The real discriminant guard removes the \(3/8\) spurious factor.

## 3. The other three realized clocks contradict the remaining affine card

At those first four proper dirty clocks the true head is proportional to \(x^2 F_0\), \(F_0=x^{-2}J[xV]\), by the same constant-affine result. The off-pair reference polynomial \(S/(x-\zeta)\), scaled from normalized to original clocks, is
\[
          H(x)=(s x)\,\frac{D(sx)-D(\zeta)}{sx-\zeta},
                             \qquad s=\zeta/\zeta_* .
\]
It must be \(x^2F_0\) times an affine on the **other three** of those first four clocks. Thus over the normalized cubic
\[
             \widehat V=
        \begin{cases}
          V,&\zeta_*=d,\\
          (V/(x-\zeta_*))(x-d),&V(\zeta_*)=0
        \end{cases}
\]
the residue of \(H\) is in the span of the residues \(x^2F_0,x^3F_0\).

The exact determinant certificate evaluates that residue test over all six fixed proper \(\zeta\) and all factors of \(7t-2\) or the quartic at split primes 1237 and 1361. Degrees are preserved, and all guard denominators are units. The factor removal in \(\widehat V\) is exact and the three retained labels have simple residue polynomial at each finite place. Both tests give all six and twenty-four normalized extension-weighted nonzero determinants respectively. The finite free algebra unit argument in the one-clean packet transfers this directly to characteristic zero. Hence the needed affine relation fails, and so does the remaining zero-clean rank-four case.

As a separate consequence at \(f_5=3\), if the pair has nonzero \(q\)-pool and only its **earlier** row weighted, the same paid shear makes that earlier row the unique actual clean, transferring to the one-clean rank-three chart. No claim is made where the later weight is nonzero, where the pair pool is zero, or about the whole rank-three branch.

## Replay

Both exact modes price the other-three residue determinant, by a direct coefficient determinant or modular polynomial inversion, using the exact contact identities pinned above. No standalone Lean theorem or global width-20 conclusion is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
