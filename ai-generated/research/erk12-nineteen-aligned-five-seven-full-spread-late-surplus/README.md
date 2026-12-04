# The late adjoint surplus has three rank geometries, and no length-two or length-five single escape

**Theorem.** Assume only real explicit width nineteen, ordinary order twelve, alignment \(bA=b(I-C)\), the actual numerical pure ranks \((f_5,f_6)=(5,7)\), and full spread \(F_6=F_5+CF_5\). Write \(Y=I-C,\ W=L_5=\operatorname{Ann}(E_6)\). The actual fifth adjoint rank is five, and this surplus occurs only at grade five:
\[
                (\dim L_2,\dim L_3,\dim L_4,\dim L_5)=(1,2,3,5).
\]
If \(k=\dim(W+WY)\), the only possibilities for the true seventh grade are
\[
\begin{array}{c|c|c|c}
  k&\dim(F_6+CF_6)&\dim E_7&f_7\\\hline
  6&8&15&9\\
  6&8&16&10\\
  7&9&16&10 .
\end{array}
\]
The middle row alone has an extra seventh-grade pure direction beyond \(F_6+CF_6\) and the genuine fixed alias \((JF)(c)\). The final row necessarily has \(E_7=E_6+CE_6\) and \(L_4=\operatorname{Ann}(E_7)\). In the first row \(L_4\) is **not** the entire numerical annihilator of \(E_7\).

In the two \(k=6\) rows, let \(K\) be the maximal clock-invariant subspace of \(W\) and \(q=\dim(W/K)\). Then **\(q=2,5\) are impossible.** Counting numerical abscissae with at least one individual nonzero entry of \(h=2b(I-C)A-b(I-C)^2\), the remaining necessary forms are:

| \(q\) | possible counts of \(h\)-active labels | necessary form |
|---:|---|---|
| 1 | 1 or 4 | \(L_4\subset K,\ \dim K=4\); at four labels \(K=h\mathcal P_3(Y)\). |
| 3 | 1 | \(h\) is a one-clock row in the two-dimensional \(K\). |
| 4 | 1 or at least 6 | At one, \(K=\mathbb Rh\). In the many-label case \(W=h\mathcal P_3(Y)+K\) and the extra \(K\)-row genuinely fails to be proportional to \(h\) on **one nonunit \(h\)-active clock**. |

These are necessary original-coordinate conditions, not existence statements. The two-escape \(k=7\) branch is not assigned this \(q\)-table, and no unrestricted stage count changes.

## The forward and reverse clock increments match

The [full rank-four exclusion](../erk12-nineteen-aligned-five-seven-full-spread-fourth-rank/README.md) gives the actual ranks through grade four. Anchored separation gives \(\dim E_6=14\); hence \(\dim L_5\le5\). The [separate minimum-aligned exclusion](../erk12-nineteen-aligned-minimum-small-labels/README.md) excludes rank four for \(L_5\), so rank five and \(W=\operatorname{Ann}E_6\) are automatic. The [unprotected exit](../erk12-nineteen-aligned-five-seven-unprotected/README.md) also grants \((bA)_{18}\ne0\). The [midpoint invariant-intermediate theorem](../erk-midpoint-adjoint-no-first-saturation/README.md) forbids invariance of both \(W\) and \(W+WY\), since \(f_6-f_5=2<3\). Thus \(k\ge6\); and \(L_4Y\subset W,\ \dim L_4=3\) gives \(k\le5+(5-3)=7\).

The numerical annihilator of \(E_6+CE_6\) is \(\{r\in W:rY\in W\}\), of dimension \(5-(k-5)=10-k\). Therefore \(\dim(E_6+CE_6)=9+k\). To extract the *pure* clock increment from this numerical equality, use the [exact original scalar alias ledger](../erk12-nineteen-aligned-five-seven-terminal-alias-ranks/README.md#1-two-genuine-zero-numerical-profiles-at-every-new-grade). The literal terminal \(T=e_{19}\) lies in \(E_6\), with scalar model \(F(X)=X(132X^5-330X^4+300X^3-120X^2+20X-1)\): indeed the argument \(b(T\odot F_5)=0,\ b_{19}\ne0\) gives zero terminal values on all \(F_5\), hence on the full sixth spread, and the genuine marker then gives \(b_{19}=1/42\). This reasoning needs neither \(L_4\) of rank four nor any stop at an earlier proof's subsection boundary.

At grade seven all scalar aliases belong to \(\langle(1-X)F,JF\rangle\), with \(JF(1)=1/42\ne0\). Among combinations using *only* the clock-spread representation \(P(c)+v,\ P\in\mathcal P_7,\ v\in F_6+CF_6\), the alias space is exactly the single line \(\mathbb R(1-X)F\). For the upper inclusion the terminal reads \(P(1)\) since \(v_{19}=0\), excluding the \(JF\) coefficient in an alias. For the reverse inclusion \(YT=0\) is exactly that paid clock-spread alias. Thus
\[
      9+k=\dim(E_6+CE_6)=8+\dim(F_6+CF_6)-1 .
\]
Moreover \((JF)(c)\in F_7\) via \(AT=0\); its nonzero terminal makes it independent of \(F_6+CF_6\). The same general alias ledger gives \(\dim E_7=f_7+6\), while the actual \(L_4\) caps \(\dim E_7\le16\). The three displayed possibilities follow, including the genuine additional spill when \(k=6,\dim E_7=16\). No stage count or algebraic independence of eight numerical scalar monomials was assumed in this dimension argument.

## Excluding the two single-escape lengths

Two useful restrictions precede the head calculation. The actual \(L_3\) cannot be clock-invariant: the [two-detector outgoing gain](../erk12-nineteen-aligned-minimum-small-labels/README.md#1-two-labels-three-labels-and-the-intervening-invariance-obstructions) from invariant \(L_3\) to \(L_4\) is at least two, not \(3-2=1\). Also \(L_4\) cannot be clock-invariant: the [lagged invariant-rank inequality](../erk12-eighteen-invariant-backward-lagged-exit/README.md#1-lagged-invariant-rank-inequality) at **\(n=4\)** forces \(\dim L_4-\dim L_3\ge2\). This second argument uses the *preceding* gain, not the current \(L_5-L_4=2\). In particular \(h\) cannot be active on exactly two or three numerical labels: the actual clock marks would then make \(L_3=h\mathcal P_1\) or \(L_4=h\mathcal P_2\), respectively, invariant by interpolation. For any \(h\) active, the last nonzero \(bY\) entry shows \(h\ne0\).

Now \(k=6\) gives one clock escape. Use the elementary filtration \(W_j=\{r\in W:rY^i\in W,\ 0\le i\le j\}\) and the [one-escape filtration proof](../erk-midpoint-adjoint-no-first-saturation/README.md#3-exact-original-fourth-grade-head-only-at-its-stated-rank), not its application identifying \(L_4\) at a different rank. The successive quotients have rank one until stabilization at \(K\); hence \(W=K+s\mathcal P_{q-1}(Y)\), and \(W_j/K=s\mathcal P_{q-1-j}(Y)\) when \(j<q\) (otherwise zero). Noninvariance of \(W+WY\) requires at least \(q+2\) effective numerical labels for this generator modulo \(K\): if there were at most \(q+1\), its next spread would already be invariant by interpolation. The true marks give \(L_3\subset W_2,\ h\in W_3\).

* If \(q=2\), then \(W_2=K\), \(\dim K=3\). Since \(L_3\) is noninvariant, \(L_3+L_3Y\) has dimension at least three and lies both in \(K\) and in \(L_4\). Both have dimension three, so \(L_4=K\) would be invariant. This contradiction needs no hypothesis on the label count of \(h\).
* If \(q=5\), then \(K=0,\ h=sH(Y)\) with \(0\ne H\in\mathcal P_1\). At least seven numerical labels are effective for \(s\); at most one disappears from \(h\), giving at least six \(h\)-active labels. All of \(W=s\mathcal P_4\) is fibrewise proportional to \(h\) on every \(h\)-active label, including nonunit ones. True \(L_4=h\mathcal P_2\) by its dimension. The [fibre-safe fifth-surplus exclusion](../erk12-nineteen-aligned-fifth-fibre-safe/README.md) gives the contradiction.
* For \(q=3\), \(W_3=K\) has dimension two. All \(h\)-localizations lie there independently, so there are at most two; exactly two was ruled out, leaving one. For \(q=1\), \(L_3\subset K\) gives \(L_4=L_3+L_3Y\subset K\) by the same dimension argument (now \(K\) has dimension four). Hence \(h\in K\) has at most four active labels, giving one or four, with its four marks spanning \(K\) in the latter case.
* For \(q=4,\ K\) is a line. If \(h\in K\) it is on exactly one clock. Otherwise \(h=k_0+\alpha s\), \(k_0\in K,\ \alpha\ne0\), by \(h\in W_3\). This is nonzero on every one of the at least six effective labels: on a label where its entire local row vanished, \(s^\xi\) would be in \(K^\xi\), contrary to effectiveness. It gives \(L_4=h\mathcal P_2,\ W=h\mathcal P_3+K\). At a single clock \(K\) supplies the only possible failure of fibrewise proportionality of \(W\) to \(h\); by the fibre-safe theorem this must be a nonunit \(h\)-active clock with a genuinely independent restriction. The [localized four/five-label obstruction](../erk12-nineteen-aligned-fifth-localized-four-five/README.md) is consistent with this count but not needed to infer six from the effective labels.

The \(k=6\) head index here is defined from the *whole actual fifth* \(W\). Its genuine \(L_4\) is three-dimensional. It must not be replaced by the four-dimensional numerical \(W_1\), even when \(E_7=E_6+CE_6\).

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    python -B check.py
