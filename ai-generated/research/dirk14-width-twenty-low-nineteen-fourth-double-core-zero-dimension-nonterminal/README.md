# The nonterminal fourth-double core has at most one reflected-zero direction

**Scoped theorem.** Let an original real ordinary lower triangular
twenty-stage Runge–Kutta method have order fourteen and genuine
ranks \((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\).
Grade is rooted size minus one, \(M_j=\operatorname{Ann}E_{13-j}\),
and \(U\) is the maximal clock-invariant subspace of \(M_4\).
If \(\dim U=3\) and the literal terminal forward clock is not
one, the part \(U_0\) at reflected clock zero has dimension at
most one. No invariance of \(K=M_3\) is assumed. The literal
terminal-one case, the remaining dimension-one case and the
unrestricted stage interval are not settled by this result.

Use original reflected \(N,Y,v\), with \(Y=I-C\), and write
\(\alpha\ne0\) for the literal terminal reflected clock.
Its weight is nonzero by direct terminal deletion and the
[real width-nineteen exclusion](../dirk14-width-nineteen-original-complete-audit/README.md).
At that literal first reflected row, \(D_1=0\) by full \(E_{12}\)
gives diagonal \(\alpha\). Thus \(q=D_2\) has nonzero first entry
\(v_s\alpha^2/2\), and spans \(M_2\). The
[buried-weight bands and slope](../dirk14-width-twenty-low-nineteen-fourth-double-rank-three-buried-weight/README.md)
give \(M_2\subset K\subset U\) and \(\dim K=2\). They also pay
causal omitted projection \(Q_U\) commuting with the clock and
the genuine affine slope \(L\) on \(U\) such that \(L(K)=0\)
and
\[
             L\bigl(Q_U(v\,x(x-a)(x-b))\bigr)\ne0 ,
\]
where \(a,b\) are the first two distinct proper retained scalar
witnesses.

If \(\dim U_0=3\), the nonzero \(\alpha\)-entry of \(q\in U\)
is impossible. If \(\dim U_0=2\), clock invariance and the same
entry give \(U=U_0\oplus U_\alpha\) with \(\dim U_\alpha=1\).
If \(q\) has a nonzero component at both clocks, then \(q,Yq\)
are independent members of \(K\), and span the two local pieces
of \(q\); in particular \(U_\alpha\subset K\).
If \(q\) has no zero component, \(q\) itself spans \(U_\alpha\),
again giving \(U_\alpha\subset K\). These exhaust all supports
because \(\alpha\) is already genuinely present.
The test polynomial \(x(x-a)(x-b)\) vanishes at reflected zero.
As \(Q_U\) commutes with the clock, its omitted vector is then
in \(U_\alpha\subset K\), so its slope is zero, contradiction.
This is an actual original-grade argument, not an assumed
local quotient of \(K\) or a scaled terminal identity.

This packet is source-only; no arithmetic or Lean run is used.
