# The fixed cubic excludes the nonlocalized missing fifth image

**Theorem.** Retain a real strict nineteen-stage ordinary order-twelve tableau with actual alignment, full spread \((f_5,f_6)=(5,7)\), the two-escape fifth annihilator and one-clock second adjoint \(h\). Use the notation of the [single-clock core structure theorem](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-cubic/README.md). The branch
\[
 Bv=\beta h+\alpha g,\quad
 Bw=\eta h+gT_2(c),\quad \alpha\ne0
\]
is impossible. In particular this treats \(\mu=0\) in that theorem, for both \(\lambda=0\) and \(\lambda\ne0\) in \(Bd=\lambda h\). It does not assert an exclusion with \(\alpha=0\), or with \(\lambda=0,\ \alpha\mu\ne0\). The unrestricted real ERK12 interval remains **19–20**. Written exact argument and small finite-field check, not a native Lean proof.

The proof turns the necessary reverse resonance into a single relation between values of a fixed cubic at two abscissae. It uses no weighted reflected transpose. The only score divisions are at the actual reads where the reverse resonance proves the divisor nonzero.

## 1. What the fixed cubic tells us about individual stages

Write \(a\ne1\) for the forward \(h\)-clock, \(g=hA\), \(B=\operatorname{diag}(b)\), and \(F(X)=XD_5(X)\). The core theorem gives \(g\odot v=gP(c)\) and
\[
 PS=F,\qquad S=M_3+T_2N_1/\alpha,
\]
where \(P,S\) have degree exactly three. In the same notation put
\[
 u=w-vT_2(c)/\alpha,\qquad
 Bu=\zeta h,\qquad
 F(c)-e_{19}=a_0d+vS(c)+uN_1(c).
\]
These are actual column identities. On the \(h\)-support the \(v\)-value is constant, \(\chi=-\beta(1-a)^2\). If \(\lambda=0\), \(d\) vanishes on the \(h\)-support; if \(\lambda\ne0\), every \(h\)-active coordinate has \(b_i\ne0,\ d_i=d_2\ne0\).

At an \(h\)-silent stage with \(g_i\ne0\), we have \(b_i\ne0\), \(d_i=u_i=0\), and
\[
 v_i=P(c_i)\ne0,\qquad w_i=P(c_i)T_2(c_i)/\alpha.
\]
Two such stages at the same clock would have identical \(1,d,v,w\) features and their localized coordinate difference would annihilate \(E_6\). This is impossible: the largest clock-invariant row subspace of \(W=\operatorname{Ann}E_6\) is \(\mathbb Rh\), and \(h\) vanishes at both stages. On the other hand, at an \(h\)-silent stage with \(g_i=0\) and \(b_i\ne0\), all of \(d_i,v_i,u_i\) are zero. Its clock therefore satisfies \(F(c_i)=0\) unless it is the literal terminal stage.

## 2. The doubled resonance clock is a root of the complementary factor

Apply the [actual single-clock reverse resonance theorem](../erk12-nineteen-aligned-fifth-single-clock-resonance/README.md) and its exact original-coordinate repairs. The normalization reverses the physical stage indices and uses the reflected coordinate \((1-c)/(1-a)\). Keeping original indices for readability, the normalized quadratic and third adjoint reads are
\[
 \widehat d_i=h_i/[2(1-a)^2],\qquad
 \widehat g_i=g_i/[2(1-a)^3].
\]
An ordinary score is still \(b_i\). At every earlier nonzero-\(\widehat g\) score used by the resonance calculation, the original \(v_i=P(c_i)\). Moreover the original ordinary image formula gives
\[
 \widehat g_i
   =\frac{P(c_i)}{2\alpha(1-a)^3}\,(b_i+2\widehat d_i).
 \tag{1}
\]
Indeed if \(h_i=0\) this is \(b_iv_i=\alpha g_i\). If \(h_i\ne0\), then \(P(c_i)=v_i=\chi\) so \(-\beta=P(c_i)/(1-a)^2\). At such a nonzero read \(P(c_i)\ne0\): otherwise \(b_iv_i=0\) and \(\beta h_i=0\) would force \(g_i=0\).

Let \(\xi\) be the forward clock of the first actual exceptional repeat.

**Off the \(h\)-clock (I and III).** A failing repeat cannot have \(b_i=0\), since then \(b_i=\widehat d_i=\widehat g_i=0\). In I the first two exact incoming moment equations at this repeat reduce to the homogeneous pair with rows \((1,y),(1,y^2)\); its determinant is \(y(y-1)\ne0\) at \(y=2\). The genuine breaking row is proportional to the incoming \(y\)-sum and hence is zero. In III the repaired \(1\)-sum is \(-2\widehat g_i=0\); the remaining two equations have rows \((y,z),(y^2,z^2)\), with determinant \(yz(z-y)\ne0\) at \(z=2y\). They force the incoming \(z\)-sum, and again the supposed breaking row, to vanish. These are the homogeneous [exceptional-repeat equations](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-silent-complete/README.md), which depend only on the three displayed current reads. Thus the repeat is living. An earlier peer at \(\xi\) had \(g\ne0\); the local-feature argument of §1 precludes a second such peer. Consequently the repeat is \(h\)-silent and \(g\)-silent, so \(F(\xi)=0\) (the reflected clock is nonzero, so this is not the literal terminal). The earlier peer gives \(P(\xi)\ne0\). Hence \(S(\xi)=0\).

**On the \(h\)-clock (II).** The earlier new feature at \(a\) has \(g\ne0\), so \(P(a)\ne0\). Suppose \(S(a)\ne0\), and hence \(F(a)\ne0\). We claim that (1), with \(c_i=a\), then holds at **every** row at that clock, including rows with zero \(g\).

* If \(h_i=0\), a raw row has \(g_i=0\). A living row at \(a\) cannot have \(g_i=0\): §1 would give \(F(a)=0\). This proves (1) on all \(h\)-silent rows.
* Suppose \(h_i\ne0\) and \(\chi\ne0\). If \(\chi=P(a)\), the ordinary image gives (1) directly. Otherwise \(g_i\chi=g_iP(a)\) gives \(g_i=0\), and \(b_i\chi=\beta h_i\) gives \(b_i+2\widehat d_i=0\). This also gives (1).
* Suppose \(h_i\ne0\) and \(\chi=0\), so \(\beta=g_i=0\). If \(\lambda\ne0\), \(Bd=\lambda h\) and the common nonzero \(d_2\) show that \(b_i/h_i\) is constant on the \(h\)-support. If \(\lambda=0\), then \(d_i=v_i=0\) on that support. Since \(F(a)\ne0\), the actual marker gives \(u_i=w_i=F(a)/N_1(a)\ne0\), the same for every such peer. The first reverse nonzero ordinary score at nonzero reflected clock has \(h_i\ne0\) and is living. Thus \(Bu=\zeta h\) forces \(\zeta\ne0\) and again a common ratio \(b_i/h_i\). In either case the first reverse score calibrates \(\widehat d_i=-b_i/2\) on the entire \(h\)-support. This proves (1).

In II the earlier feature and its exact continuation parameter \(y=1/2\) now calibrate (1) to \(\widehat g=(b+2\widehat d)/4\) at the entire \(a\)-clock. At a putative exceptional repeat the first two actual incoming ordinary sums \(s_1,s_y\) satisfy
\[
 s_1+\tfrac12s_y=\tfrac12(b+2\widehat d),\qquad
 s_1+\tfrac14s_y=\tfrac13(b+2\widehat d)-\tfrac43\widehat g.
\]
They imply \(s_1=-2\widehat g\). The breaking row is proportional to \(s_1+2\widehat g\), so it vanishes. This contradicts the genuine break, and establishes \(S(\xi)=S(a)=0\) in II as well.

## 3. One fixed polynomial relation and its exact contradiction

The reverse proof gives the following earlier true nonzero-score ratios. Use \(\widehat g/b\) off the \(h\)-clock and \(\widehat g/(b+2\widehat d)\) for a new feature at that clock.

| Alternative | Ratio at normalized half clock | Ratio at normalized doubled clock |
| --- | ---: | ---: |
| I, exception at \(y=2\) | \(-1/4\) at the new feature on 1 | \(y^2(2y-3)/4=1\) at first \(y\) |
| II, exception at 1 | \(-y^2/4=-1/16\) at first \(y=1/2\) | \((2-3y)/(4y)=1/4\) at the new feature |
| III, exception at \(z=2y\) | \(-y^2/4\) at first \(y\) | \(z^2(2z-3y)/(4y)=y^2\) at first \(z\) |

In III the first-\(y\) ratio is the same initial primitive calculation as before the new feature in II; both first off-scores occur before that feature. All denominators and scores used in the table are nonzero in the genuine resonance theorem. Returning from the reflected coordinate, the half clock is the forward value \((1+\xi)/2\), not \(\xi/2\). By (1), in all three cases the original cubic satisfies
\[
                     P(\xi)+4P\big((1+\xi)/2\big)=0.
 \tag{2}
\]
This condition is invariant under a nonzero scalar multiple of \(P\).

Normalize \(P\) to be monic. It is a product of three distinct linear factors of \(F=XD_5\), and \(\xi\) is a root among its three complementary factors. Consider a place above 491 on a splitting field of \(F\). Its leading coefficient 132 is a unit, so all roots are integral: a pole would make the highest monomial strictly dominant. The reduction of \(F\) splits into six distinct roots \(0,45,232,246,260,447\), so the six integral roots reduce bijectively to these values. Thus any supposed characteristic-zero relation (2) would reduce to one of the 60 exact tests, namely a choice of three roots for \(P\) and one different root for \(\xi\). The replay checks that all 60 values of the left-hand side of (2) are nonzero. This contradicts the necessary genuine resonance and completes the exclusion.

## Replay

The only arithmetic is over the prime field of order 491. Python standard library only.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
