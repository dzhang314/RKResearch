# Invariant forward rank two is also impossible for small reverse cores at zero moving coupling

**Theorem (real, scoped).** In the original ordinary real lower triangular twenty-stage order-fourteen rank window \((e_6,e_7,e_{11})=(13,14,19)\), suppose zero ordinary weighted moving coupling and \(k=\dim U_r\le2\). Then \(z=\dim U_f=2\) and \(F_3=U_f\) are incompatible. The earlier result for \(k=2\) is a special case. There is no premise on the fourth reverse rank, terminal clock or complement weight.

The aim is to force \(M_3\subset U_r\), contradicting its true rank for \(k\le1\), or the verified third-space exclusion for \(k=2\). The polynomial degree of a possible moving numerator now increases when \(k\) decreases; we show that all its possible free coefficients are forced zero by the actual good pole count.

## 1. Earn the same two-mask geometry and genuine square moments

Use the original \(C=\operatorname{diag}(\mathbf c)\), \(B=\operatorname{diag}(\mathbf b)\), genuine \(E_j,F_j,M_j=\operatorname{Ann}E_{13-j}\), and grade equal to rooted tree size minus one. The [actual band theorem](../dirk14-width-twenty-unmarked-forward-core-weighted-coupling/README.md) gives the true one-exit bands
\[
\begin{aligned}
 F_6&=U_f+\mathbf w\mathcal P_3(C),&F_7&=U_f+\mathbf w\mathcal P_4(C),\\
 M_6&=U_r+\boldsymbol\eta\mathcal P_{5-k}(C),&
 M_7&=U_r+\boldsymbol\eta\mathcal P_{6-k}(C).
\end{aligned}
\]
The lower moving-numerator caps are \(j-3\) forward and \(j-1-k\) reverse, respectively. As before, the true \(f_3=2\), \(f_4=3\) or 4 and \(f_5=4\) or 5. Zero coupling gives \(BF_7\subset U_r\), the exact seven Gauss ordinary pools, and the true Legendre vector \(L_7(\mathbf c)\in F_7\).

Sections 1–2 of the [invariant-cubic proof](../dirk14-width-twenty-rank-nineteen-k2-zero-moving-invariant-forward-cubic-exclusion/README.md) use no reverse dimension assumption beyond these bands and zero coupling. To make the transfer explicit:

* \(U_f=F_3\) of dimension two is a coordinatewise algebra: products lie in \(F_6\) and are supported on at most two clock labels, whereas a nonzero degree-three moving part cannot be supported on at most two of at least six effective labels. Real polynomial interpolation in the finite set of evaluation characters gives exactly two disjoint mask indicators in \(F_3\). Each is at one clock, and each has ordinary mass zero by its genuine purity.
* If \(f_4=4\), its true cap is saturated and both \(\mathbf w,C\mathbf w\) are genuine grade-four vectors. The products of either indicator with \(\mathbf w\) are in \(F_7\), at one clock, hence in \(U_f\). Subtract the resulting constant values times the masks to clear \(\mathbf w\) there.
* If \(f_4=3\), the cubic scalar primitive after causal projection by the two actual \(F_3\) indicators is in the constant line of a moving vector \(\mathbf w L(C)\), \(\deg L\le1\). Here the projected base is one on exterior rows, zero at retained mask rows, and ordinary moments survive because both mask masses are zero. The projection correction is in \(F_4\) since \(AU_f\subset F_4\). The two-cubic determinant and anchored comparison of the cited proof are solely forward primitive equations: the first two distinct proper base-live rows force an earlier base-live origin and \(L(0)=0\). On this actual exterior origin \(L_7(0)\ne0\) implies \(S(0)\ne0\) in the exterior identity \(L_7(c_i)=w_i S(c_i)\). Hence \(C\mathbf w\in F_4\). Multiplying that genuine vector by the grade-three indicators clears its values on each nonzero mask clock; on a zero-clock mask the full Legendre identity with \(S(0)\ne0\) gives constant \(w\) directly. Subtract the pure indicators to clear \(\mathbf w\) itself on both masks. All earned memberships persist.

Thus in each rank arrangement the true square tests
\[
                    \mathbf w^{\odot2}\odot\mathbf c^{\odot j}\in E_{10}
\]
hold for \(j=0,1,2,3,4\), except when \(f_4=3,f_5=4\) only for \(j=1,2,3,4\). To verify the budgets, if \(f_4=4\), use \(\mathbf w,C\mathbf w\in F_4\), with up to two further marks. If \(f_4=3,f_5=5\), the saturated fifth cap gives \(\mathbf w\in F_5\) and \(C\mathbf w\in F_4\); the square, mixed product, and marked square of the latter cover all exponents at grade at most ten. If \(f_4=3,f_5=4\), \(\mathbf w\in F_6\), which pays the mixed product only, while the marked squares of \(C\mathbf w\) give the other exponents. The missing constant moment is not assumed; instead \(S(0)\ne0\) was already earned there.

## 2. Recompute the actual pole and sample counts at every small reverse rank

The exterior numerical trace of \(E_6\) is injectively represented by \(H(\mathbf c)+\mathbf w Q(\mathbf c)\) with scalar degrees six and three: its rank is eleven because the kernel of restriction is precisely the two independent indicators. There is the true exterior relation \(L_7(c_i)=w_i S(c_i)\), \(\deg S\le4\). If \(S=0\), all exterior labels are Gauss, so the total local trace rank at most \(2+7+7=16\) would imply \(k\ge4\), impossible. Here and below every one-clock member of \(M_7\) belongs to \(U_r\) by its genuine moving degree cap versus effective support count.

Set \(G=\gcd(L_7,S)\) monic, \(\delta=\deg G\le4\), \(P_*=L_7/G\), \(S_*=S/G\). The arguments of section 3 of the cited invariant-cubic proof transfer as follows, without its fixed numeral \(k=2\). At each root \(\xi\) of \(G\) the pair \((P_*D,-S_*D)\), \(D\in\mathcal P_{\delta-1}\) selecting this root, gives the literal nonzero local \(E_6\) vector \(\epsilon_\xi\) with entries \(P_*(\xi)-S_*(\xi)w_i\) on its exterior fibre; mask entries are subtracted. Its nonzero mass follows from positive scalar Gram and maximality of the two-dimensional pure invariant core; its true pairing with \(B\mathbf w\) is zero. Thus every exterior pole exists and a constant-head pole has head zero. At a varying pole the two-dimensional exterior local trace is \(1,w\); at other labels it is one-dimensional.

Call a pole good when its exterior fibre has exactly two physical rows with distinct heads, and if \(S_*(\xi)\ne0\) neither head equals \(P_*(\xi)/S_*(\xi)\). Every bad pole spends either a local reverse dimension (an exterior duplicate when constant, or three or more varying rows), or a literal weighted clean axis in \(E_6\). Indeed a singleton or one formal head at a varying simple two-row pole leaves the nonzero local \(\epsilon_\xi\) supported on a single row, which must carry nonzero weight by the mass property. There is at most one such weighted axis, by the exact 42-role Gaussian cardinal argument of the cited proof, which needs only the actual ordinary Gauss rule and genuine degree-six/seven pairings. Distinct pole fibres spend distinct local dimensions. Hence at most \(k+1\) poles are bad. The argument does not require their pooled weights to coincide with sums in a projected tableau.

Let \(s_p\) count the varying poles. The actual local trace rank is \(20-k\), equal to two mask components plus the number of exterior labels plus \(s_p\). Thus the number of exterior labels is \(18-k-s_p\), and after dropping the constant poles the number of effective labels is
\[
                            n=18-k-\delta .
\]
The reverse head \(\boldsymbol\eta\) may be chosen orthogonal to \(U_r\). It vanishes on each mask and constant pole, because its pairing with the localized indicator or constant \(\epsilon_\xi\) is zero, and orthogonality to the actual local sum-zero subspace forces its entries there constant. On each effective label define \(\theta_\xi\) by
\[
 \sum_{\text{ext},\,c_i=\xi}\eta_i[H(c_i)+w_iQ(c_i)]
      =\theta_\xi(S_*H+P_*Q)(\xi).
\]
This is the true local relation: at a simple normalized label use the \(\eta\)-pool divided by \(S_*(\xi)\); when that denominator vanishes use the \(\eta w\)-pool divided by \(P_*(\xi)\ne0\). At a pole consistency follows from annihilation of \(\epsilon_\xi\); off the poles it is the exterior scalar relation. Some \(\theta_\xi\ne0\), else \(\boldsymbol\eta\) would belong to the local annihilator \(U_r\). The numerator span \(S_*\mathcal P_6+P_*\mathcal P_3=\mathcal P_{10-\delta}\) follows by coprimality, with intersection \(S_*P_*\mathcal P_{\delta-1}\). The genuine \(\eta\mathcal P_{6-k}\subset M_7\) then gives all moments through degree \(16-k-\delta=n-2\). For the monic product \(V\) of the effective factors, Vandermonde uniqueness yields \(\theta_\xi=\lambda/V'(\xi)\) for one nonzero \(\lambda\). Every effective coefficient is therefore nonzero.

## 3. The moving numerator has more good roots than its degree

Take any genuine \(\mathbf d\in M_3\). Its representation is \(\mathbf d=\mathbf u+\boldsymbol\eta Q(\mathbf c)\) with \(\mathbf u\in U_r\), \(\deg Q\le2-k\). At the effective labels set
\[
             Z_\xi=\frac{\sum_{\text{ext},\,c_i=\xi}d_i w_i^2}{\theta_\xi}.
\]
The omitted masks and constant poles have zero heads and pay no square moments. At every actual off-pole label the common exterior head is \(P_*/S_*\), and the local exterior sum of \(\mathbf u\) is zero. Hence \(S_*(\xi)Z_\xi=P_*^2(\xi)Q(\xi)\).

If all five square moments hold, interpolate \(Z\) from these samples. Since \(\theta_\xi=\lambda/V'(\xi)\) and the five genuine tests are annihilated by \(\mathbf d\), the five top interpolant coefficients vanish, giving \(\deg Z\le n-6=12-k-\delta\). Then
\[
              \deg(S_*Z-P_*^2Q)\le16-k-2\delta
\]
is strictly below the number \(18-k-s_p-\delta\ge18-k-2\delta\) of actual off-pole roots. Thus \(S_*Z=P_*^2Q\) as polynomials.

If the constant moment is unavailable, interpolate instead \(Z_x\) at the samples \(\xi Z_\xi\). The four true tests for \(j=1,2,3,4\) give \(\deg Z_x\le n-5=13-k-\delta\). Then the polynomial difference \(S_*Z_x-xP_*^2Q\) has degree at most \(17-k-2\delta\), still strictly below the number of off-pole roots. It too vanishes identically. In that case \(S_*(0)\ne0\) holds from the true origin argument in §1.

In both arrangements coprimality (with both \(P_*\) and, if needed, \(x\)) proves
\[
              Q=S_*T,\qquad
              Z=P_*^2T\quad\text{or}\quad Z_x=xP_*^2T .
\]
For a nonzero \(Q\) the degree of \(T\) is at most \(\delta-k-2\), by the corresponding interpolant cap and \(\deg P_*=7-\delta\). In particular \(\delta\ge k+2\).

At each good pole the exterior two rows have distinct heads, hence no local exterior annihilator; the actual invariant component \(\mathbf u\) is zero on both rows, even if there are mask rows at the same numerical clock (their indicator constraints separate the local components). If \(S_*(\xi)\ne0\), write \(h=P_*(\xi)/S_*(\xi)\), \(\alpha_i=w_i-h\) on these two rows, both nonzero. The actual \(\eta\)-pool is \(\theta_\xi S_*(\xi)\), the shifted linear moment is zero, and
\[
 \sum\eta_i\alpha_i^2=-\alpha_1\alpha_2\theta_\xi S_*(\xi).
\]
This follows by summing the quadratic with roots \(\alpha_1,\alpha_2\). The global square identity, cancelling \(\xi\ne0\) in the shifted interpolation case, then yields
\[
       Q(\xi) S_*(\xi)\alpha_1\alpha_2=0 .
\]
Thus \(Q(\xi)=T(\xi)=0\) at that good pole. At a good pole with \(S_*(\xi)=0\), \(Q=S_*T\) gives \(Q(\xi)=0\), so both actual \(d_i=0\), and \(Z_\xi=0\). The global square identity then gives \(T(\xi)=0\) because \(P_*(\xi)\ne0\) by simplicity of the Gauss root (again \(\xi\ne0\) if the shifted interpolation is used).

There are at least \(\delta-k-1\) distinct good roots since there are at most \(k+1\) bad poles. This exceeds \(\deg T\le\delta-k-2\). Consequently \(T=Q=0\), contradicting any nonzero moving numerator. Thus \(M_3\subset U_r\). Its actual rank is at least two, which excludes \(k\le1\). At \(k=2\) the [verified original third-space exclusion](../dirk14-width-twenty-rank-nineteen-k2-third-contains-core-gaussian-exclusion/README.md) applies, with the same original zero-coupling ranks and Gauss pools. This completes the theorem.

## Exact replay

Both modes check the new degree/pole counts at every \(k=0,1,2\), all possible \((\delta,s_p)\), both square interpolation cases, and the good-pole shifted-square identity. The actual forward-indicator projection and 42-role Gaussian cardinal exclusion are pinned to the earlier verified invariant-cubic proof; their hypotheses and dependency on reverse rank are accounted for above. This is a scoped real theorem, not an unrestricted width-twenty exclusion or a whole-tableau Lean result.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
