# Nonexceptional split and physical pivots in the ERK12 zero-debut branch

This uses the true normalized suffix reduction in the invariant-third,
zero-reflected-debut, affine-forward-head branch, with one nonunit raw
clock \(t=c_{17}=c_{18}\) distinct from the retained suffix clocks.
It excludes that branch **only** when the donor split and prefix pole
guards below hold. It does not assert an unrestricted \(v=0\) result.

## Actual hypotheses from the reduced chart

The tableau is real strict aligned width nineteen of ordinary order
twelve, \(f_4=4,\ (f_5,f_6)=(5,7)\), and \(\dim L_4=4\).
The true \(W=\operatorname{Ann}(E_6)=L_5\) has rank five on 12–19. Its maximal invariant part \(K=L_3\) is
supported on \(t\), with independent pivots at 17,18. The first
retained \(g\)-read is at row 14 (primal clock 1), so actual
evaluation on coordinate 14 is nonzero on \(W/K\), since the
clock-local reconstruction at raw \(t\ne1\) does not modify it.

Write \(\delta=1-a_*\), \(\zeta=(c-a_*)/\delta\). The retained
rows 13–16,19 have shifted clocks \(0,1,\alpha,\beta,1\), respectively,
with \(\alpha+\beta=1,\ \alpha\beta=1/5\).
There is a living unit \(T=e_{19}\in E_6\), \(b_{19}=1/42\),
with model of exact degree six. The actual \(Q=P+\lambda T\in E_5\)
has model \(p\), where \(P\) is supported on 12,13,
\(P_{12}\ne0,\ L_6P=0,\ bP\ne0,\ \lambda\ne0\).
The subinterval-versus-global Lobatto guard gives \(p(c_{15})\ne0\).

Put \(G=AP/\delta\), beginning on row 13 with \(G_{13}\ne0\).
On the literal shifted tail \(M=(A/\delta)|_{13:19}\), the true
word reads on \(G\) through grade five are those of the constant
model on \([0,1]\) after dividing by \(bP\); \(MG=\zeta G\),
and the shifted degree-two discrepancy
\(D=M\zeta G-\zeta^2G/2\) is nonzero. This is the affine-head branch: the maximal invariant subspace \(U\)
of \(F_5\) has dimension three.

The [invariant-intermediate debit](erk12-eighteen-two-ghost-f6seven-k2-complete/README.md#1-the-small-clock-spread-would-contain-an-invariant-forward-intermediate)
at \(n=6\) forbids invariant intermediates at gain two, so
\(F_5+CF_5\) has dimension at least six. The
[rank-four full-spread exclusion](erk12-nineteen-aligned-five-seven-full-spread-fourth-rank/README.md)
rules out seven. The \(n=5\) debit forbids invariant \(F_4\), hence
\(F_5=F_4+CF_4\); also \(U\subset F_4\) since otherwise
\(F_4+U=F_5\) is invariant. Thus for genuine \(w\in F_4\),
\[
 F_4=U+kw,\quad F_5=U+wP_1(c),\quad V=F_5+CF_5=U+wP_2(c).
\]
Write \(Q-p(c)=u_0+L(C)w\) with \(u_0\in U,\ L\in P_1\).

## Cubic silence and the prefix ranks without pinned taps

Solve the two \(K\)-equations at their independent pivots 17,18.
This reconstructs those reads causally from retained rows on clock
\(t\), since both equations are supported there. The true \(G\in E_6\)
and \(D\in E_8\) are copied by this reconstruction. They vanish
through row 12; since no retained row at \(t\) occurs in 13–16,19,
all earlier same-clock inputs are zero. Thus both raw physical
reads of \(G,D\) vanish.

The four shifted moments of \(D\) vanish. Vandermonde on retained
\(0,\alpha,\beta,1\) kills its separate pools there. At singleton
\(\alpha,\beta\) the ordinary reads are nonzero, since their
\(bG\) masses are \(5bP/12\); also \(D_{13}=0\). Thus \(D\) is
supported on 14,19, and \(D_{14}\ne0\) since
\(D\ne0,\ bD=0,\ b_{19}\ne0\). For any genuine \(u\in F_3\),
the paired \(u\odot D\) is paid (grade \(3+8=11\)); the true
terminal marker gives \(u_{19}=0\). Thus \((Bu)_{14}=0\) and its
two clock marks remain in the same two-dimensional hyperplane of
\(W/K\), where \(Bv=(b_i v_i)_i\). The
[paid clock-growth lemma](RK-CLOCK-POOL-QUOTIENT-ERK12.md#paid-defect-growth-in-the-clock-pool-quotient)
forces \(BF_3\subseteq K\). Also \(BU\subseteq K\) by invariance.
At living row 15 both \(F_3,U\) vanish, whereas
\(Q-p(c)=-p(c_{15})\ne0\); thus \(w_{15}\ne0\) and
\(F_3\subset U\), and \(L\) is not identically zero.

The restriction rank of \(W\) gives full \(E_6\) rank eleven on
the prefix 1–11; its suffix-supported kernel is
\(\langle P,T,G\rangle\) by the independent first reads.
The genuine \(\ell_6=bY^5A-bY^6/6\), \(Y=I-C\), annihilates
\(E_5\). From \(AG=(C-a_*)G\) and the four normalized reflected
Lobatto pools on \(G\), their first five moments are the usual
ones and the sixth is \(1/12+5(\alpha^6+\beta^6)/12=43/300\).
Hence \(\ell_6G=-bP\,\delta^6/1800\ne0\).
Since \(\ell_6\) kills \(P,T\) and \(T\)'s model has degree six,
the \(E_5\) prefix kernel is exactly \(kQ\); its rank is ten.
With \(Q=0\) on this prefix, \(Q-p(c)=u_0+L(C)w\) eliminates
the highest \(w\)-mark if \(L\) is nonconstant. If \(L\) is
constant nonzero then \(w,Cw\) reduce to \(U\) and scalar
polynomials through degree six. In either case rank ten forces
\(U\) to have prefix rank three.

## A donor guard produces the scalar sixth spill

Put \(\rho=Q_{13}\) and \(S=bP+\lambda/42=\int_0^1p\).
The genuine grade-eleven mixed read is
\[
 b(Q\odot AQ)=\delta\bigl((bP/12)\rho+\lambda b_{19}G_{19}\bigr)=S^2/2 .
\]
Here \(AQ=\delta G\), \(G_{12}=0\), and \(b_{13}G_{13}=bP/12\).
Since the true \(F_5\) is terminal-zero by the paid \(T\) pair,
so is \(V\). The actual sixth defect \(g=G-Jp(c)/\delta\)
then lies outside \(V\) whenever
\[
                 \rho\ne \frac{6((bP)^2-(\lambda/42)^2)}{\delta bP}.
\]
Thus \(F_6=V+kg\), with \(g\) scalar on the prefix. Assume also
that \(L(s)\ne0\) at every prefix clock. More weakly, it suffices
to check \(w|_s\in k\mathbf1+U|_s\) on the prefix at the
possible root of \(L\): at the other fibres this follows from
the marker relation and \(Q=0\) on the prefix.

## Eight causal effective pivots without literal cleanness

On a prefix fibre \(s\) with \(n_s\) physical reads let \(d_s\)
be the rank of the prefix \(U|_s\). Full prefix \(E_6\) rank
and its representation above give \(E_6|_s=k\mathbf1+U|_s\).
Hence \(n_s-d_s\) is zero or one, and clock invariance and prefix
injection give \(\sum_s d_s=3\). There are exactly eight
fibres of deficit one. For each, take its unique normalized
annihilator \(\ell_s\) of \(U|_s\), with last nonzero physical
index \(j_s\). At clock zero the detector is the literal origin.
After removing these eight indices the three remaining \(I\)
coordinates are free under \(U\), since locally the omitted
coefficient of \(\ell_s\) is nonzero.

Rows 2,3 are in \(I\), and \(F_3\) has rank two on them.
Indeed \(c_2\ne0\) by full prefix rank (otherwise row 2 duplicates
the origin). If \(A_{32}\ne0\), use \(d,Ad\). Otherwise both
clocks are nonzero and distinct by the duplicate guard, so use
\(d,Cd\). These two independent \(U\)-reads preclude a normalized
detector supported through either such index, except the
already-earlier origin at zero. Since \(F_3\subset U\), rank three would make \(F_3=U\)
invariant at gain one in grade four, contrary to the \(n=4\)
debit. Thus \(f_3=2\) and its restriction to \(I\) has codimension one.

If the third \(I\)-index were not before the second nonzero
effective read \(y\), rank two on rows 2,3 would allow \(F_3\)
to correct both \(X(X-x)\) and \(X^2(X-x)\) through every
strict physical predecessor of \(y\): earlier detector zeros
clear their leading coordinates successively. The two primitive
reads have determinant \(-x^3y^2(x-y)^2/24\ne0\), contrary to
the fourth trace line. Thus \(I\) is \(\{2,3,4\}\) or
\(\{2,3,5\}\), so the effective \(y,z,q\) pivots are 6,7,8.
Same-clock support and annihilation of \(U\) give the required
fourth and affine fifth traces on all four detectors. The
[causal fourth-read lemma](RK-FOUR-CLEAN-READS.md#causal-leading-coordinate-detectors)
applies. Neither the exceptional donor split
nor a prefix pole with an independent head read is excluded here.
