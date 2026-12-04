# Chronological and pooled-feed exclusions in the remaining fifteen-label rank-three case

**Scope.** In the [marked real width-20 \(C(2)\) fifteen-label fifth-rank-three chart](../dirk14-width-twenty-marked-c2-fifteen-live-rank-three-ingress/README.md), let \(g\) be the actual fourth ghost, at clock \(r\), and let \(a,b\) be the first two proper dirty clocks in physical order. The fourth ghost must be before \(b\). If it is before \(a\), its actual diagonal is zero and its scalar feed has at least three distinct pooled clock labels. If it is between \(a\) and \(b\), its feed has at least two distinct pooled labels; the two-label case has a specific remaining normalized clock pattern. The proofs concern signed individual tableaux and true chronological reads; there is no width-20 impossibility claim.

Use the causal graph of the three genuine \(F_5\) pivot ghosts. If their positions are \(g_1,g_2,g_3\), write
\[
                     \ell(f)= f(r)-\sum_{i=1}^3\gamma_i f(c_{g_i})
\]
for the remaining scalar evaluation on polynomials. The coefficients \(\gamma_i\) are the actual graph coefficients of \(F_5\), so a true vector of grade at most five with scalar profile \(f\) and zero values at the first three ghosts has value \(\ell(f)\) at \(g\). The quadratic ghost feed \(\lambda\) is a nonzero multiple of this functional on scalar values: if it were zero, the earlier two-cut exclusion would apply. Throughout, “pooled labels” count the numerical evaluation coefficients of \(\ell\) after combining equal clocks and deleting zero sums. They are not the original ordinary output weights.

## 1. The two-clean obstruction

Let \(\mathbf h=A\mathbf c^{\odot2}-\mathbf c^{\odot3}/3\in F_3\). It has a nonzero value at the first proper ghost. Among inputs
\[
                    \mathbf v=p(\mathbf c)+\alpha\mathbf h,\qquad p\in x\mathcal P_2 ,
\]
take a nonzero one that vanishes at the first three ghosts, by four dimensions and three linear conditions. Its scalar profile \(p\) is nonzero because \(\mathbf h\) has that nonzero first value. It also vanishes at the literal origin. The true commutator \((CA-AC-A^2)\mathbf v\) belongs to \(F_5\) and is zero on each of the first three ghosts by actual causality. They have full \(F_5\) evaluation rank; hence this commutator vanishes **globally**.

Write \(I=Jp,\ I_1=J[xp],\ H=J^2p\), with \(Jf(x)=\int_0^x f(t)\,dt\). If \(a\) follows those three ghosts before \(g\), the diagonal term of the zero commutator at \(a\) gives \(A_{aa}^2p(a)=0\), using physical-row subscripts to denote the row at clock \(a\). In particular \(A\mathbf v\) and \(AC\mathbf v\) are zero at \(a\) even before knowing \(p(a)\ne0\). Their genuine grade-four and grade-five pure remainders are supported in \(K\) (the ghost coordinate space), so \(I(a)=I_1(a)=0\). The two primitive equations force, after rescaling the original nonzero input,
\[
              p(x)=x\left(x^2-\tfrac65 ax+\tfrac3{10}a^2\right).
\]
Indeed the two conditions are nonsingular on the lower two coefficients after scaling \(x\) by \(a\), and zero leading coefficient would make all coefficients zero. Thus \(p(a)=a^3/10\ne0\), and \(a\) is explicit. All actual entries of \(A\mathbf v\) through \(a\) are zero.

Suppose next that \(b\) also occurs before \(g\). There is no original intervening row between \(a\) and \(b\). The original three clean primitive reads \(A\mathbf v,\ AC\mathbf v,\ A^2\mathbf v\) give, with \(\delta=A_{bb}\),
\[
 I_1(b)-aI(b)=(b-a)\delta p(b),\qquad H(b)=\delta I(b).
\]
The undivided identity
\[
                 (x-a)p(x)H(x)-I(x)(I_1(x)-aI(x))
                         =\frac{3a x^4(x-a)^4}{400}
\]
contradicts the two equations at \(b\ne0,a\). There is no division by \(p(b)\) or \(I(b)\). This proves \(g\) must be before \(b\).

## 2. The residual ghost reads and their covariance

For any of the just-chosen \(\mathbf v\), write
\[
             \eta=\mathbf v_g=\ell(p),\qquad
             \zeta=(A\mathbf v)_g=\ell(I).
\]
The three earlier ghost inputs of each relevant vector are zero by causality. The genuine grade-four/five vectors \(C\mathbf v,C^2\mathbf v,CA\mathbf v,AC\mathbf v,A^2\mathbf v\) give in particular
\[
 \ell((x-r)p)=\ell(x(x-r)p)=\ell((x-r)I)=0,\quad
                  (AC\mathbf v)_g=\ell(I_1),\quad (A^2\mathbf v)_g=\ell(H).
\]
These are statements about scalar graph values, not substitution of a weighted stage for the original row.

Assume first that \(g\) is between \(a\) and \(b\). Write \(\tau=A_{bg}\). The two clean comparison equations at \(b\) now retain the terms \((r-a)\tau\eta\) and \(\tau\zeta\), respectively. Thus
\[
 \frac{3a b^4(b-a)^4}{400}
           =\tau\big((b-a)p(b)\zeta-I(b)(r-a)\eta\big),
\]
so the actual tap \(\tau\) is nonzero, and \((\eta,\zeta)\ne(0,0)\).

If \(\ell\) has one pooled label different from \(r\), covariance already forces \(\eta=\zeta=0\). If it is pooled only at \(r\), write its scalar weight \(m\ne0\). At the actual \(g\) row the reads of \(\mathbf v,C\mathbf v,A\mathbf v\), and \((A\mathbf v)_a=0\), give
\[
                 I_1(r)-aI(r)=(r-a)A_{gg}p(r),\qquad
                         H(r)=A_{gg}I(r),
\]
after cancelling \(m\); the earlier \(a\)-tap cancels from the first equation. The same undivided two-clean identity forces \(r=0\) or \(a\). In either case the scalar feed annihilates the two earlier ingress cuts (whose inputs vanish at \(0,a\)), contradiction. The same argument applies if there is an extra atom at zero, since all scalar profiles displayed here and in the two cuts vanish there.

For exactly two pooled labels, if \(r\) is one of them, covariance at the other \(z\ne r\) gives \(p(z)=I(z)=0\). The Jacobi \(p\) above and \(I\) have no common root except zero. This reduces to the already excluded case. If \(r\) is not a pooled label, the first two covariance identities are a two-site Vandermonde argument: \(p\) is zero at both labels, hence \(\eta=0\), \(\zeta\ne0\). Both \(I\)-values are nonzero by the third covariance (otherwise both would vanish and \(\zeta=0\)). Therefore the labels are precisely the two distinct nonzero roots \(u,v\) of \(p\). Since the true fourth contributes a unit coefficient at \(r\), one earlier ghost must share \(r\) to cancel its pooled coefficient. Thus the first-three ghost clocks are exactly \(r,u,v\).

Here \(A_{ga}p(a)=\zeta\) and \(\ell(I_1)=a\zeta\) by the actual \(g\) reads and \(\eta=0\). At \(u,v\) the exact ratio is \(I_1/I=(8x-2a)/5\). Since \(\ell(xI)=r\zeta\), it follows \(r=7a/8\). The zero commutator at \(g\) now gives \(A_{gg}=r-a=-a/8\). Since the chosen \(p\) is nonzero at \(r\) and zero at \(u,v\), vanishing of the input on the three ghosts forces the actual \(\mathbf h\) values zero at \(u,v\), nonzero at the early \(r\); the early \(r\) must be the **first** proper ghost. Graph cancellation of the pooled \(r\) means its coefficient is one, so the literal \(\mathbf h\) value is equal and nonzero at both \(r\) rows.

As a further chronology guard, \(A\mathbf h\) vanishes at every dirty row by \(AF_3\subset F_4\). Hence the two \(r\)-column taps there sum to zero. Scalar inputs \(p(\mathbf c)\) and \(C p(\mathbf c)\) vanish at both other ghost labels, and the \(r\)-column pair cancels, so the original scalar primitive conditions give the exact principal dirty laws \(Tp=I,\ T(xp)=I_1\) on all dirty rows. At \(b\), causality gives \(I_1(b)-aI(b)=(b-a)A_{bb}p(b)\). The left is nonzero at both \(u,v\), since \(I\ne0\) there and \(I_1/I-a=(8x-7a)/5\) only vanishes at \(r\ne u,v\). Thus \(b\) is not either of those two ghost clocks. This special interposed chart is a remaining case, not itself an exclusion.

The single-label exclusion also rules out clock invariance of \(F_5\) in the whole remaining rank-three chart: an invariant hyperplane in the diagonal ghost space has a dual eigenvector annihilating it, so its graph functional is supported on one numerical clock (or its scalar pool is zero).

## 3. When all four ghosts precede the first proper dirty row

If a nonzero choice of \(\mathbf v\) also vanished at \(g\), the proof of §1 would apply unaltered to the first two proper dirty rows after all four ghosts: both the numerical inputs and their \(A\)-images would vanish through that fourth ghost. This is impossible. Thus the subspace of chosen prefix-zero inputs is one-dimensional and \(\eta\ne0\). The zero commutator at its first live stage \(g\) forces \(A_{gg}=0\). Consequently all of \(A\mathbf v,AC\mathbf v,A^2\mathbf v\) vanish through \(g\), i.e. \(\ell(I)=\ell(I_1)=\ell(H)=0\).

A scalar feed of at most two labels must include \(r\): if not, the first two covariance identities give \(p=0\) on its support, inconsistent with \(\eta\ne0\). If the second label \(z\ne r\) exists, then \(p(z)=I(z)=0\) and \(I(r)=0\) from covariance and \(\ell(I)=0\). If \(z\ne0\), a nonzero \(p\in x\mathcal P_2\) with those two zeros is proportional to \(x(x-z)(x-z/2)\), so \(I\) is proportional to \(x^2(x-z)^2\). It would force \(r=0\) or \(z\), contradicting \(r\ne z\) and \(p(r)\ne0\). Therefore only an additional zero-clock atom is possible, and it is irrelevant for all the displayed primitives and cuts.

We are left with \(\ell\) effective only at \(r\) for these profiles, \(r\ne0\), \(I(r)=I_1(r)=0\). These give the same Jacobi polynomial but normalized at \(r\) instead of \(a\). At the first proper dirty row \(a\), the only possible earlier nonzero input is from \(g\) at \(r\); all earlier \(A\mathbf v\) entries are zero. Its three primitive equations give \(I_1(a)-rI(a)=(a-r)A_{aa}p(a)\) and \(H(a)=A_{aa}I(a)\). The identical undivided comparison forces \(a=r\), since \(a,r\ne0\). Then the pooled support is at \(0,a\), again excluded by the ingress two cuts. Thus the all-early placement needs at least three pooled labels.

## Replay

Both exact modes replay the Jacobi primitive equations, the two-clean polynomial identity, the covariance reduction ratios, and the necessary two-label arithmetic. The earlier causal ranks and exclusion of the two affine cuts are pinned. No new Lean-native theorem or unrestricted lower bound is claimed.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
