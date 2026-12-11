# Complete interior-shared dense localized cubic exclusion

**Theorem.** In the real strict nineteen-stage aligned full-spread \((f_5,f_6)=(5,7)\) two-escape single-clock core with dense \(\alpha=\delta=0\), the nonzero affine terminal multiplier cannot share an interior root of \(F=XD_5\). This includes the cases in which the shared clock is one of the first three actual clean paired labels. Together with the unshared and constant exits, only the shared origin of the dense localized cubic is left. Other width-nineteen charts remain open and unrestricted real ERK12 is **19–20**. Exact original-coordinate proof, not native Lean.

## 1. Divide the actual cubic multiplier, not the clean head value at the host

Use the [interior shared inlet transfer](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-dense-interior-shared-cubic-zero-exit/README.md). The fixed shared clock \(\xi\) is one of the five roots of \(D_5\), and the true cubic value \(R_3(\xi)\) is nonzero. Hence \(M_3(\xi)=0\) by the [dense polynomial head identity](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-dense-head-fit-and-nonzero-coupling/README.md). Write
\[
 J(X)\coloneqq X\bigl(D_5(X)-D_5(\xi)\bigr)/(X-\xi),\qquad
       N_1(X)\coloneqq\kappa(X-\xi),\qquad
       M_3(X)\coloneqq(X-\xi)\widetilde M(X).
\]
The identity implies \(J=R_3\widetilde M+\kappa S_5\) with genuine polynomial \(S_5\) giving the actual \(w\)-read at every cubic-active site, including a site at \(\xi\). At off-host clean nonterminal sites the actual \(w\)-read is \(J/\kappa\). **At a clean site at \(\xi\) we never make that substitution.**

Use the genuine normalized forward variables \(t=c_3,\ Z=c/t,\ V=v/v_3,\ W=w/(t^2v_3)\). Set \(p=2t,\ r=tz,\ \ell=ty\). Clean stages 5,7,9 are paired respectively with raw4,6,8 at \(p,r,\ell\). Here \(t,z,y\ne0,\ z\notin\{1,2\},\ y\notin\{1,2,z\}\), and the compulsory first-pair quadratic is
\[
 A=(3z^2-4z-8)y^2+(-9z^3+29z^2-28z+20)y+18z^3-66z^2+60z=0.
\]
Put \(q=3z^2-15z+20,\ T=z^3q,\ f=z^2(2-z),\ k=z^2(z-1)(3z-7)/3\). The actual early \(W\)-reads are \(W_3=W_4=0,\ W_5=-4/3,\ W_6=k,\ W_7=-T/12\), and the raw8 read is
\[
 W_8=y(y-1)(y-2)(12y^2-21yz-21y+15z^2+7z)/(6(z-2)).
\]
These are the actual compensated primitive and echo values of the preceding inlet proofs, without evaluating \(J\) at any clean host. Let \(S=\kappa t^2v_3\), and \(m(X)=v_3\widetilde M(tX)\) (degree at most two). The four raw equations are
\[
   J(tZ)=\mathcal R(Z)m(Z)+S W,\qquad
   \mathcal R(X)=-X[(z-4)X^2+6X-2z]/(z-2),                      \tag{1}
\]
valid even at \(tZ=\xi\). Thus the first three raw reads determine \(m\) by quadratic interpolation, with values \(J(t),-J(p)/4,[J(r)-Sk]/f\) at \(1,2,z\). Its actual fourth raw equation has residual \(J(ty)-\mathcal R(y)m(y)-S W_8=0\). Each division used here is by an earlier distinct normalized label difference or the nonzero true harmonic read \(f\).

## 2. The host is none of the three clean paired labels

In this case \(S=-3J(p)/4\), so \(J(p)\ne0\). The actual clean echo and fifth scalar moment yield the same two off-host polynomial gates used in the cubic-zero proof:
\[
\begin{aligned}
 E&\coloneqq[16J(r)-T J(p)]/[tz(z-2)]=0,\\
 G_1^*&\coloneqq[y^3UqJ(p)-16zV_*J(ty)]/[ty(y-2)],\\
 G&\coloneqq[G_1^*-(z^3-6z^2+10z)E]/(y-z)=0,\\
 U&\coloneqq2y^3-3y^2z-9y^2+15yz+10y-20z,\qquad
 V_*\coloneqq2yz-5y-3z^2+11z-10 .
\end{aligned}
\]
In (1) replace \(J(r)\) in the interpolation by \(T J(p)/16\), using the exact echo. After clearing its known denominators the raw residual divides exactly by \(ty(y-1)(y-2)\); call the quotient \(H\). All removed factors are earned nonzero. The cut \(A=G=H=0\) implies
\[
 B_G\coloneqq\operatorname{Res}_y(A,G)/z^2=0,\qquad
 B_H\coloneqq\operatorname{Res}_y(A,H)/(z-2)=0 .
\]
Here and below fixed nonzero scalar factors of polynomial equations may be removed. These are necessary equations without assumptions on specialized leading coefficients. Use primitive integer forms with degrees in \((t,z)\) \((4,3),(8,14),(8,10)\) for \(E,B_G,B_H\).

There are two exceptional projections to handle explicitly:
1. **The removed clock \(z=2\).** In this normalization \(E(t,2)=4J'(2t)\). Both exact \(z\)-projections \(\operatorname{Res}_z(E,B_G)\) and \(\operatorname{Res}_z(E,B_H)\) are divisible by \(J'(2t)\) in the integer polynomial ring with \(\xi\) still formal. If actual \(J'(2t)=0\), use instead \(E_2=(E-4J'(2t))/(z-2)\): it vanishes at the actual \(z\ne2\). Its projection against \(B_G\) has degree 72 in \(t\).
2. **A leading coefficient vanishing at infinity.** Let \(C(t)\) be the \(z^3\)-coefficient of primitive \(E\); it has degree four in \(t\) and constant leader \(-2640\). After dividing the two original \(z\)-projections by \(J'(2t)\), each also divides by \(C(t)\) over \(\mathbb Q[\xi,t]\). On the exceptional branch \(C(t)=0\), first reduce \(E,B_G,B_H\) in \(t\) modulo \(C(t)\). The remainders have \(z\)-degrees \(2,12,9\): this removes the spurious leading terms rather than treating a common point at infinity as an actual abscissa. Their \(z\)-resultants against the reduced \(E\), reduced again modulo \(C(t)\), each have \(t\)-degree three. All rational denominators in these exact reductions are units modulo 491, checked as they are cleared in the replay.

If both exceptional factors are nonzero, use the two exact quotient projections (degrees 68 and 48 in \(t\)); they are coprime at each of the five split places, retaining both full degrees. On the first exceptional branch, the degree-72 projection is coprime to the degree-four \(J'(2t)\), with both full degrees. On the second, both degree-three remainders are coprime to degree-four \(C(t)\), again with full degrees. These are exact finite-field nonvanishing certificates for the characteristic-zero Sylvester determinants, not assumptions that \(t\) or \(z\) reduce to integral values.

## 3. The host is one of the three paired labels

At most one of \(p,r,\ell\) equals \(\xi\), since those labels are distinct. For all three alternatives use the exact, non-echo-substituted value \(J(r)\) in the quadratic interpolation (1). Its raw residual numerator divides by \(ty(y-1)(y-2)(y-z)\): the previous three raw reads give the last three zeros, and the zero at \(y=0\) follows from \(J(0)=\mathcal R(0)=0\). Call the resulting gate \(H_{\rm early}\). The same letter below refers to the gate after using the \(S\) of its own row:
\[
\begin{array}{c|c|c|c}
 \text{shared label} & S & \text{other gate used with } A,H_{\rm early}
     &\text{substitution}\\\hline
 p & -12J(r)/T &
       [y^3U J(r)-z^4V_*J(ty)]/[ty(y-z)] & t=\xi/2\\
 r & -3J(p)/4 &
       [y^3UqJ(p)-16zV_*J(ty)]/[ty(y-2)] & t=\xi/z\\
 \ell & -3J(p)/4 & E & y=\xi/t
\end{array}
\]
For the first row use the actual off-host clean7 marker to fix \(S\), and clean9 for its fifth scalar residual. It does not use a clean marker at \(p\). For the second use the actual clean5 and clean9 markers, not a clean marker at \(r\). For the third use clean5/7 and their true echo, not either quotient or scalar advance at the clean host9. In each row the raw equation (1) at the shared label is legitimate by the polynomial head fit. All displayed divisions are exact and they remove only actual nonzero factors. The substitutions clear only the earned nonzero powers of \(z\) or \(t\), besides constants.

In the first two rows project away \(y\) by taking the two exact resultants against \(A\). Removing common factors \(z\) in the first row and \(z^3\) in the second is earned nonzero. The surviving degrees in \(z\) are respectively \((20,11)\), \((22,13)\). In the third row project away \(z\) instead; the degrees in \(t\) are \((16,18)\). Every pair remains full degree and coprime at all five split places.

In all these checks the prime is 491 and the full simple residue set of \(D_5\) is \(45,232,246,260,447\). For each fixed real root \(\xi\), a place above that prime with one of these simple residues exists in its number field. Because both formal degrees are retained, a nonzero reduced determinant excludes a common characteristic-zero root, even if not integral at that place. All four cases for the three clean paired labels are thereby exhausted.

## Replay

Exact rational and integer polynomial construction, case reductions with explicitly checked denominators, and full-degree finite-place gcds.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
