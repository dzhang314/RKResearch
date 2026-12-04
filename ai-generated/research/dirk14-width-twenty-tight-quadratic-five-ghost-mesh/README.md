# Real width-20 DIRK14: an exact scalar mesh for the tight five-ghost candidate

**Scope.** In the [remaining tight nonterminal quadratic case](../dirk14-width-twenty-tight-quadratic-five-ghost-reduction/README.md), take the genuine width-20, real, lower triangular, order-14 tableau with \(e_6=14\), \(b_s\ne0\), \(c_s\ne1\). There are five literal axes \(K\) with \(b_i=d_i=0\), \(f_2,\ldots,f_5=1,2,3,4\), and \(F_5\subset K\). This note determines the exact ordinary band through full \(E_{12}\), the allowable repeated and clean outside clocks, and the few degrees of freedom of two numerical \(d\)-pools. It does not claim to exclude the remaining tableau.

Throughout \(d\) is the genuine original second reflected adjoint defect, \(C=\operatorname{diag}(\mathbf c)\), \(\mathcal P_k\) is the space of polynomials of degree at most \(k\), and \(L_j\) is the shifted Legendre polynomial with \(L_j(1)=1\). A clock is an actual numerical abscissa, whereas an outside row means one of the fifteen physical coordinates not in the literal support of \(K\). An outside row with \(d_i=0\) is clean, so has \(b_i\ne0\), and there is at most one such row by the exact Gauss argument in the preceding packet. At least thirteen distinct signed pooled \(d\)-masses are nonzero.

## 1. The ordinary staircase cannot fold the head back into grade seven

The true forward bands are \(F_6=K\oplus w\mathcal P_1(c)\) and \(F_7=K\oplus w\mathcal P_2(c)\), with \(w=0\) on the actual mask axes. They follow by the real one-exit compression of \(C\) from \(F_6\), since \(K\) is its maximal invariant subspace, \(F_7=F_6+CF_6\), and \(\dim F_6-\dim K=2\). Since \(L_7(c)\in F_7\), there is a polynomial \(R\) of degree at most two with
\[
                            w_i R(c_i)=L_7(c_i)\quad(i\text{ outside }K).
\]
In particular \(R\ne0\) and at least six distinct outside clocks have nonzero \(w\), since there are at least thirteen outside clocks and \(L_7\) has only seven roots. Thus \(C^3w\notin F_7\).

If \(C^3w\) were in \(E_7=\mathcal P_6(c)\oplus F_7\), its scalar polynomial \(H\) would satisfy \(H(c)\in F_8\). By the actual \(8+5=13\) tests, \(H\) is orthogonal to every polynomial of degree at most five, hence \(H=\alpha L_6\). We would have \(w_iR_3(c_i)=\alpha L_6(c_i)\) off \(K\) for a monic cubic \(R_3\); \(\alpha\) cannot vanish since \(w\) has at least six distinct supporting clocks. Comparing with the displayed true relation gives \(L_7 R_3=\alpha L_6 R\) on at least thirteen numerical clocks, and therefore as a polynomial identity (degree at most ten). Consecutive Legendre polynomials are coprime by their three-term recurrence, which would make \(L_7\) divide \(R\), impossible.

So \(C^3w\) is the actual ordinary \(E_8/E_7\) direction. Since \(C\mathcal P_6(c)\subset E_7\) using \(L_7(c)\), and every subsequent ordinary gain is a single noninvariant step (its actual annihilator is the corresponding short \(d\)-polynomial band on at least thirteen clocks), the exact bands are
\[
                 E_j=\mathcal P_6(c)\oplus K\oplus w\mathcal P_{j-5}(c),
                              \qquad 6\le j\le12 .
\]
The sum is direct at each degree by the dimension and the original paid single gains; \(E_{12}\) is full. Consequently a block of outside coordinates at one clock contains at most two rows, and repeated rows must have distinct \(w\)-values. An outside repeat is possible only at a common root of \(R\) and \(L_7\), by comparing the two displayed equations there.

## 2. Shared roots exactly count the special outside blocks

Write \(G=\gcd(R,L_7)\) monic, \(h=\deg G\in\{0,1,2\}\), \(\widetilde R=R/G\), \(\widetilde L=L_7/G\). All roots of \(G\) are real and simple. For a root \(\xi\) of \(G\), the vector which off \(K\) is
\[
                   \left(\frac{G}{x-\xi}\right)(c)
                                  \big(\widetilde R(c)\odot w-\widetilde L(c)\big)
\]
and vanishes on \(K\) is genuinely in \(E_6\): the scalar polynomial has degree six, the head multiplier degree at most one, and removing its \(K\)-coordinates is allowed. It is nonzero by the direct rank decomposition and its nonzero scalar polynomial. It is supported only at the physical outside rows with clock \(\xi\). In particular every shared root really occurs outside; there is no dropped formal root. Since \(d\) kills \(E_6\), a singleton at \(\xi\) must be the possible clean row. Every nonsingleton block at such a root is therefore a double.

Conversely the possible clean row occurs at one of these shared roots. Indeed \(e_i\in E_6\) at that row, and after multiplying its exact outside scalar/head representation by \(R(c)\) the right hand side is a scalar polynomial of degree at most eight, using \(wR=L_7\). This scalar polynomial vanishes at all outside numerical labels other than \(c_i\), at least twelve distinct points. It is identically zero, forcing \(R(c_i)=0\); the earlier Gauss scalar test already gives \(L_7(c_i)=0\).

Thus every nonshared outside numerical clock is a singleton with \(d_i\ne0\). Every shared root is either a double (at least one of its rows has \(d_i\ne0\)) or the unique possible clean singleton. In fifteen outside slots this gives exactly **\(15-h\)** distinct numerical clocks carrying an actual nonzero \(d_i\), even when some of those numerical pools cancel. Indeed the \(h\) special blocks each deduct one from the count of distinct \(d\)-active labels: using two rows for one \(d\)-active clock, or one clean row for no such clock.

There is also a necessary chronology when \(h=2\). Normalize the displayed local vector at \(\xi\) to have scalar polynomial the Gaussian cardinal at \(\xi\), possible since that polynomial is proportional to \(L_7(x)/(x-\xi)\). On the outside block at each root \(\zeta\), take the linear functional reading its constant vector as one and \(w\) as zero. This is possible for its clean singleton (\(w=0\) there) or for the two distinct \(w\)-values of its double. Applying this functional to the true \(A\)-image of the normalized \(\xi\) vector gives exactly the Gauss cardinal primitive at \(\zeta\), since its genuine grade-seven remainder lies in \(F_7\). Both directions between \(\xi\ne\zeta\) are nonzero by the pinned 42-pair Gauss replay. Lower triangularity then forces the two physical intervals of their blocks to overlap. In the clean-singleton versus double case, the singleton is strictly between the two physical positions of the double. These are physical chronology restrictions; no deletion or smaller tableau is asserted.

## 3. Exact pooled signed coefficients on the outside mesh

Let \(V\) be the monic hull of the distinct \(15-h\) actual \(d\)-active clocks just counted. For each root \(\xi\) of \(V\) there is one common nonzero polynomial \(T\), \(\deg T\le2-\deg R\), such that
\[
 \sum_{c_i=\xi}d_i=\frac{\widetilde R(\xi)T(\xi)}{V'(\xi)},\qquad
 \sum_{c_i=\xi}d_iw_i=\frac{\widetilde L(\xi)T(\xi)}{V'(\xi)} .
\]
To prove this, on \(m\) distinct nodes, numerical weights annihilating all scalar powers through \(k\) have the form \(Q(\xi)/V'(\xi)\) with \(\deg Q\le m-k-2\). This follows by reading the leading coefficient of Lagrange interpolation on \(V\) for each product \(x^jQ,\ j\le k\); injectivity and the dimension of the Vandermonde kernel give all such weights. The \(d\)-pools annihilate degree eleven. The \(d w\)-pools annihilate degree six, since the actual \(d\mathcal P_5\) annihilates \(w,Cw\in E_6\). Hence their two numerators \(D,W\) have degrees at most \(2-h,7-h\) respectively. At every nonshared \(d\)-label the true head relation gives \(\widetilde R W=D\widetilde L\). There are at least \(15-2h\) such labels; the comparison degree is at most \(9-2h\), so it holds identically. Since \(\widetilde R,\widetilde L\) are coprime, \(D=\widetilde R T,\ W=\widetilde L T\), with the stated degree and \(T\ne0\) because \(d\) has live pools. This performs no division by a possibly canceled numerical pool or an unevaluated \(R(\xi)\).

In particular if \(h=2\), every one of thirteen \(d\)-active labels has nonzero pooled \(d\). If \(R\) has a double root at a shared root \(\xi\) and that block contains any \(d\)-active row, its pooled \(d\) must cancel, by \(\widetilde R(\xi)=0\). This last possibility has \(h=1\), not two.

## 4. The original forward quadratic uses one, two, or five ghost clocks

The nonzero actual \(g=A\mathbf c-\mathbf c^{\odot2}/2\in F_2\) is supported on the five ghost axes. If its support covered exactly three numerical clocks, \(F_4=g\mathcal P_2(c)\) by the true clock advances and rank three. This space would be clock-invariant, in contradiction with its genuine one-dimensional outgoing grade-four step (outgoing two-detector cut). If it covered exactly four numerical clocks, \(F_4=g\mathcal P_2(c)\), \(F_5=g\mathcal P_3(c)\). The true product \(g^{\odot2}\in F_4\) implies that at active coordinates, \(g_i\) is one and the same nonzero value on each clock block. Thus \(F_5\) consists exactly of the span of the four actual indicator vectors of those nonzero blocks, including all physical repeat rows in each such block. The two-debut mask contradiction applies to these same-clock indicator masks without any coordinate-axis restriction: place \(p(c)\) on their union with \(p=x(x-a)(x-t)q,\ \deg q\le1\) for the first two distinct proper unmasked clocks \(a,t\). This is a genuine vector in \(F_5\), gives rank two actual primitive reads, and those reads kill \(F_4\), so rank is at most one. Therefore neither three nor four clocks are possible.

The remaining \(g\)-support sizes \(1,2,5\) are necessary alternatives only. In particular nothing above supposes that \(F_5\) is invariant on the actual five ghosts, that the physical \(d\) entries at repeated clocks have one sign, or that any of the derived dual formulas suffices for order 14.

## Replay

Two independent standard-library checks verify the consecutive Legendre recurrence, the shared-root capacity arithmetic and exact barycentric controls. The forward/adjoint grade and physical support reasoning is mathematical, not a new Lean-native or global stage result.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
