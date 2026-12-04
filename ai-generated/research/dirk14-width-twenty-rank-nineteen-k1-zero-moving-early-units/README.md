# A one-dimensional Gaussian core needs an early double gain

**Theorem and necessary condition (real, scoped).** In the original ordinary real lower triangular 20-stage order-fourteen rank window \((e_6,e_7,e_{11})=(13,14,19)\), suppose the invariant adjoint core \(U_r\) is one-dimensional and ordinary weighted moving coupling is zero.
* The true fourth adjoint cannot have dimension three. Thus the double gain must occur either from \(M_2\) to \(M_3\) or from \(M_3\) to \(M_4\), not later.
* If \(\dim M_3=2,\dim M_4=4\), then after causally projecting \(U_r\) there is no retained row before the third distinct proper weighted witness with zero scalar weight and nonzero unscaled moving head.

The second point is only a timing restriction on that early-double case. Neither early double is excluded in full here. The unrestricted real stage interval remains 20–21.

Grade is rooted tree size minus one. Use reflected physical chronology, its diagonal \(Y=I-C\), transpose \(N\), and true \(M_j=\operatorname{Ann}E_{13-j}\). The [actual missing-line support theorem](../dirk14-width-twenty-unmarked-rank-nineteen-adjoint-support-cap/README.md) gives \(M_2=\mathbb Rq\subset U_r\), so here \(U_r=M_2\) is itself one local clock line. Its full causal same-clock projection uses reduction \(\pi\), reinsertion \(E\), \(Q=I-E\pi\), retained clock \(X\), \(N'=\pi NE\), and projected ordinary weights \(\mathbf v=\pi\mathbf b\). It preserves weighted numerical pools because the one local \(q\) kills summation. Zero moving coupling gives exactly the seven proper Gaussian pooled weights and puts every complete raw non-Gauss weight block in its local \(U_r\) by the [original weighted band theorem](../dirk14-width-twenty-unmarked-forward-core-weighted-coupling/README.md). Thus the full projection leaves no non-Gaussian weighted row, including no weighted origin, and has at least one actual weighted row at every Gaussian label. Head-only rows and physical repetitions are allowed.

The actual strict gains from \(\dim M_2=1\) to \(\dim M_6=6\) spend five increments in four steps: there is exactly one double. If \(\dim M_4=3\), its two preceding gains are both single. The double lies at \(M_4\to M_5\) or \(M_5\to M_6\); these are the only ways to reach six from three in the next two strict steps.

## 1. The dimension-three fourth adjoint is excluded

If \(\dim M_4=3\), then \(\dim M_3=2\). Choose a genuine \(\boldsymbol\eta_*\in M_3\setminus U_r\). The original band at invariant rank one gives \(M_6/U_r=\boldsymbol\eta\mathcal P_4(Y)\) and \(M_7/U_r=\boldsymbol\eta\mathcal P_5(Y)\) with at least seven effective numerical labels. The true \(M_3\) head numerator has degree at most one by clock advancement through \(M_6\). Therefore the genuine \(\boldsymbol\eta_*,Y\boldsymbol\eta_*\) are independent modulo \(U_r\), and
\[
       M_3=U_r+\mathbb R\boldsymbol\eta_*,\qquad
       M_4=U_r+\boldsymbol\eta_*\mathcal P_1(Y).
\]
Use \(\mathbf h_*=\pi\boldsymbol\eta_*\). The scalar primitive error through degree two is in its constant line, and through degree three in \(\mathbf h_*\mathcal P_1(X)\). The original grades are \(M_3,M_4\), while the true correction uses \(Nq\in M_3\). The commutator through degree two lies in \(\mathbf h_*\mathcal P_1(X)\); its original grade is \(M_4\), and the [actual projection correction](../dirk14-width-twenty-rank-nineteen-local-terminal-singleton-split/README.md) stays there since \(Nq,YNq,N^2q\in M_4\).

These are exactly the no-local-remainder hypotheses of the [three proper Gaussian witness comparison](../dirk14-width-twenty-rank-nineteen-k2-complement-first-three/README.md#2-three-invisible-complement-observations-already-contradict-fixed-gauss). At the first two nonzero weighted labels \(a,b\), a zero head refunds the respective diagonal using \(1,x-a\) in the commutator, but the corresponding positive square primitive contradicts it. Thus \(V_2=(x-a)(x-b)\) in the degree-two commutator sends its affine multiplier to zero at both proper witnesses, refunding the third diagonal. The zero outputs of \(V_2,xV_2\) then force the checked 105-role unanchored Gaussian determinant to vanish, impossible. All firstness is by the first actual row with nonzero ordinary coefficient at a label, not its first numeric occurrence.

## 2. An early head-only row cannot pay an independent quadratic direction

Now suppose \(\dim M_3=2,\dim M_4=4\). Use the true band head \(\boldsymbol\eta\), with \(\boldsymbol\eta_*\equiv \boldsymbol\eta L(Y)\pmod{U_r}\) for a nonzero polynomial \(L\) of degree at most one, and use \(\mathbf h=\pi\boldsymbol\eta\). The actual \(\pi M_3\) is the line \(\mathbb R\,\mathbf h L(X)\); \(\pi M_4\subset\mathbf h\mathcal P_2(X)\). Thus scalar primitive error through degree two is constant times \(\mathbf h L(X)\), and through degree three it is in \(\mathbf h\mathcal P_2(X)\). The degree-two commutator is also in \(\mathbf h\mathcal P_2(X)\) by the same genuine advances of \(q\).

Let \(a,b,c\) be the first three distinct weighted proper witnesses. The degree-two \(V_2=(x-a)(x-b)\) has zero numerical output through both first witnesses, so \(JV_2(z_i)=(h_i/v_i)L(z_i)\gamma\) at \(z_i=a,b\). The two primitive values are nonzero at both of these fixed Gaussian labels, since they are \(a^2(3b-a)/6,b^2(3a-b)/6\); the ratio \(3:1\) does not occur at any ordered pair of distinct Gaussian nodes by the exact check below. Thus \(\gamma\ne0\) and both unscaled head entries are nonzero.

Suppose there is a head-only row strictly before the third proper weighted witness, with label \(\sigma\). The \(V_2\) primitive comparison, at that actual row, has both zero numerical output and zero scalar contribution, and \(\gamma h_i\ne0\); hence \(L(\sigma)=0\). It cannot be \(a\) or \(b\) by their nonzero primitive values. The commutator on \(V_2\) also vanishes on the whole strict third prefix, so its quadratic multiplier has distinct roots \(a,b,\sigma\), refunding the third actual diagonal. Now the cubic \(xV_2\) has zero output through the third. At the same head-only row its quadratic primitive multiplier vanishes at \(\sigma\), so it is divisible by the nonzero linear \(L\). The scalar comparisons on the first three proper weighted witnesses therefore reduce to a constant and an affine multiplier of the common effective head \(\mathbf h L(X)\). This gives the same impossible exact unanchored Gaussian determinant. Thus no such early head-only row exists.

## Replay

The two modes reuse the existing 105-role Gaussian determinant and check all 42 ordered pairs for the \(3:1\) primitive guard. The genuine original grade and chronological arguments above are scoped real proofs, not a whole-tableau Lean result or a new stage floor.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
