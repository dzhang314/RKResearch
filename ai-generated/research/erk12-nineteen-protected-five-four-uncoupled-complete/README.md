# Protected full-spread width nineteen: the uncoupled five/four chart is closed

**Result.** A real strict nineteen-stage ordinary ERK12
tableau cannot have
\[
 \begin{gathered}
 bA=b(I-C),\quad (bA)_{18}\ne0,\quad
 (f_5,f_6)=(5,7),\qquad F_6=F_5+CF_5,\\
 (\dim L_4,\dim L_5)=(4,5),\qquad (r,q)=(5,4),
 \qquad Bw\in K .
 \end{gathered}
\]
The symbols are genuine: \(C=\operatorname{diag}(c)\),
\(Y=I-C\), \(B=\operatorname{diag}(b)\);
\(U,K\) are the maximal clock-invariant parts of \(F_6\)
and \(W=\operatorname{Ann}(E_6)\);
\(r=\dim(F_6/U)\), \(q=\dim(W/K)\);
\(w\) is the actual head generator in \(F_6=U+wP_4(C)\).
Here \(d=Ac-c^2/2\) and \(h=2bYA-bY^2\). No distinct-clock
or nonzero-weight assumption besides protection is made.
This is the complete **uncoupled** five/four chart, not
the full \((5,7)\) or width-nineteen problem.

## Exact scope index

The actual rank \(\dim E_8\) is either 16 or 17:
the true \(E_6+C E_6+C^2 E_6\) has rank 16 from the
[original boundary ranks](../erk12-nineteen-aligned-five-seven-five-head-four-adjoint-noncore/README.md#1-the-original-boundary-rooms-and-the-noncore-geometry).
The backward inclusion \(L_3\subset\operatorname{Ann}(E_8)\)
and the true growth to \(\dim L_3\ge2\) give the upper bound.
The following table then accounts for every top-level
division at the displayed \(r,q\). The last row is **not**
in the claimed uncoupled result.

| Actual branch | Status |
| --- | --- |
| \(d\notin U\), arbitrary ordinary coupling, \(h\) or \(E_8\) | Excluded by the [complete noncore argument](../erk12-nineteen-aligned-five-seven-five-head-four-adjoint-noncore/README.md). |
| \(d\in U,\ Bw\in K,\ h\notin K\), either eighth rank | Excluded by the [uncoupled cubic](../erk12-nineteen-aligned-five-seven-five-head-four-adjoint-uncoupled-cubic/README.md). |
| \(d\in U,\ Bw\in K,\ \dim E_8=16\), either \(h\)-status | Excluded by the [uncoupled rank-sixteen argument](../erk12-nineteen-aligned-five-seven-five-head-four-adjoint-uncoupled-rank-sixteen/README.md). |
| \(d\in U,\ Bw,h\in K,\ \dim E_8=17\) | Excluded by the fixed/nonfixed dispatch below. |
| \(d\in U,\ Bw\notin K,\ h\notin K\), either eighth rank | Excluded separately by the [coupled cubic](../erk12-nineteen-aligned-five-seven-five-head-four-adjoint-coupled-cubic/README.md). |
| \(d\in U,\ Bw\notin K,\ h\in K,\ \dim E_8=16\) | Excluded separately by the [coupled rank-sixteen proof](../erk12-nineteen-aligned-five-seven-five-head-four-adjoint-coupled-rank-sixteen/README.md). |
| \(d\in U,\ Bw\notin K,\ h\in K,\ \dim E_8=17\) | **Open.** The [rank-free reduction](../erk12-nineteen-aligned-five-seven-five-head-four-adjoint-coupled-quartic-reduction/README.md) leaves only a high fixed quartic without the origin. Its exact [third adjoint](../erk12-nineteen-aligned-five-seven-five-head-four-adjoint-coupled-rank-seventeen-tail/README.md), [literal rational form](../erk12-nineteen-aligned-five-seven-five-head-four-adjoint-coupled-rank-seventeen-pade/README.md), and [special triple profile](../erk12-nineteen-aligned-five-seven-five-head-four-adjoint-coupled-fixed-core-triple/README.md) are reductions, not this whole branch's exclusion. |

The fourth row requires a second, exhaustive division by \(\kappa=c_{18}\);
its fixed set is \(\{0,\Xi,1\}\) with \(\Xi=Z(D)\) and
\(D=132X^5-330X^4+300X^3-120X^2+20X-1\), and protection
excludes \(\kappa=1\).

| Uncoupled rank-seventeen case | Exact exit |
| --- | --- |
| \(\kappa\) fixed, \(h\) literal, square residue zero | [Fixed zero-square dispatch](../erk12-nineteen-literal-zero-square-complete/README.md): complementary and noncomplementary, with quiet/nonquiet actual \(s\)-reads and genuine missed roots. |
| \(\kappa\) fixed, \(h\) literal, square residue nonzero | [Complete fixed literal dispatch](../erk12-nineteen-fixed-literal-complete/README.md), including every first-positive placement and both honest and dirty literal peer types. |
| \(\kappa\) fixed, \(h\) nonliteral | [Refunded earlier-raw shear](../erk12-nineteen-fixed-nonliteral-refunded-shear/README.md) makes the genuine contrast literal with the same actual grade-eight rank and full ordinary order. The fixed literal result then applies to its actual resulting tableau, without transporting a presumed square residue. |
| \(\kappa\) nonfixed, square residue nonzero | The [original nonfixed inlet](../erk12-nineteen-aligned-five-seven-five-head-four-adjoint-uncoupled-nonfixed-rank-seventeen/README.md) already forces the literal two-peer contrast. Its [nonzero-residue exit](../erk12-nineteen-nonfixed-literal-nonzero-square-complete/README.md) uses only paid projection, not preservation of full order after omitting a peer. |
| \(\kappa\) nonfixed, square residue zero | [Complete paid transfer](../erk12-nineteen-nonfixed-literal-zero-square-complete/README.md): both complementary \(s\)-statuses and the noncomplementary case, including legitimate late missed roots. |

This index adds no arithmetic or native theorem. Its cited written
proofs retain their respective verification records. Protected
nonminimum grades, different head lengths, lack of alignment or
protection, and the other \((5,6),(5,7)\) subcases remain separate.
The unrestricted real ERK12 interval remains **19–21**.
