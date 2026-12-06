# The secondary cubic-varying clock must be positive and fixed

**Theorem.** In the real nineteen-stage, thirteen-clock neutral aligned late-surplus head-one single-clock second-adjoint chart with a minimal interior donor, the secondary cubic-varying abscissa \(H\) is fixed and positive. Consequently the first nonzero clean abscissa \(s\) and \(e=2s\) are the two nonfixed non-Gaussian clean labels, and \(H\ne s\). The other three nonfixed clean labels are exactly the Gaussian triple. This does not exclude that remaining fixed-\(H\) chart or change the unrestricted ERK12 interval.

The earlier [origin/first exclusion](../erk12-late-surplus-one-adjoint-thirteen-secondary-origin-first-exclusion/README.md) gives \(H\ne0,s\) and \(s\) nonfixed; also [\(e\) is non-Gaussian](../erk12-late-surplus-one-adjoint-thirteen-gaussian-resonance-exclusion/README.md). Suppose \(H\) nonfixed. The [first nine original stages](../erk12-late-surplus-one-adjoint-thirteen-first-truthful-stage-ten/README.md) contain the origin, dirty site, all five nonzero nonfixed labels, and both actual cubic classes on each of \(e,H\). No positive fixed row occurs in this prefix. Normalize by \(s\) and write its five labels \(1,2,h,a,b\), \(h=H/s\). The remaining two labels \(a,b\) are nonvarying. At least one of them is Gaussian with cubic \(v\ne P(z)=z^2(z-2)/4\), by the [regular-Gaussian obstruction](../erk12-late-surplus-one-adjoint-thirteen-regular-gaussian-exclusion/README.md), since the nonvarying first label is aligned. Write \(B=(z-2)P,\ J=5I_B/4,\ D_0=-(z-2)(z+7)/4,\ K=J+D_0P,\ I_L(z)=\int_0^z L(x)\,dx\).

Only one indeterminate \(T\) is needed for the abscissae. If \(s\) is non-Gaussian, \(s,e\) fill both non-Gaussian slots: \(h,a,b\) are the three Gaussian multiples of \(T=t/s\), with multipliers \((1-\sqrt{15}/5)/2,1/2,(1+\sqrt{15}/5)/2\). If \(s\) is Gaussian it is one of the outer nodes (otherwise \(e=t\) fixed), and the other two Gaussian labels are explicit ratios of these multipliers. If \(H\) is not Gaussian then \(T=h\); otherwise \(T\) is the ordinary non-Gaussian label. All nonmarker calculations below are directly in \(\mathbb Q(\sqrt{15})[T]\).

On the five labels the constant sixth-grade space is \(W=\langle g,Zg,\psi,Z\psi\rangle\), with \(Z=\operatorname{diag}(1,2,h,a,b)\), \(g=(Z-hI)u,\ u_z=(z-2)v_z,\ \psi=\chi-\kappa u\). Both constant fifth-grade defects have zero Gaussian mean. For either defect \(v\) the five primitive values \(\mathcal Jv\) also belong to \(W\): interpolate \(v\) on these labels and zero at the origin, then integrate. The [original-tableau primitive theorem](../erk12-late-surplus-one-adjoint-thirteen-two-fibre-primitive-exclusion/README.md) justifies this operation since both classes at the varying fibres are observed. In particular it does not prescribe any true incoming coefficient.

## One of \(a,b\) is aligned

Call that label \(a\); the nonaligned \(b\) is Gaussian. The first \(h\) occurs before \(b\), is aligned, and has \(\chi=K(h)\): a third new label is always aligned, and a fourth can fail only after the earlier third label changes. Therefore \(g\) agrees with \(G(z)=(z-h)B(z)\) except at \(b\), where its value is minus the weighted sum at the other Gaussian sites divided by \(\omega_b\). This determines \(v_b=g_b/[(b-h)(b-2)]\). We distinguish three possible orders, exactly as in the [original three-predecessor quartic argument](../erk12-late-surplus-one-adjoint-thirteen-resonant-gaussian-prefix/README.md).

1. If the second \(h\) and \(a\) both precede \(b\), the two \(h\) classes give \(\kappa=D_0(h)/(h-2)\). On \(a\), \(\chi_a=K(a)\), even if \(a\) follows the change, because in that case \(a\) is fourth and the additional three-predecessor quartic term is proportional to \(v_a-P(a)=0\). Now \(\psi\) agrees with \(K-\kappa B\) except at \(b\); its Gaussian mean supplies \(\psi_b\).
2. If the second \(h\) follows \(b\), then \(b\) is fifth and all its predecessors are aligned. Thus \(\chi_b=J(b)+D_0(b)v_b\). The zero mean for \(\psi\) determines \(\kappa\) by \(\kappa[\Lambda(B)+\omega_b(b-2)v_b]=\Lambda(K)+\omega_b\chi_b\), with \(\Lambda\) the weighted sum on the other Gaussian sites. We clear \((b-h)(b-2)\) on both sides and check the numerator and denominator have no simultaneous allowed zero. The values of \(\psi\) are again known up to this harmless denominator.
3. Otherwise \(b\) precedes \(a\). This requires \(h\) third, its second class before \(b\), and \(b\) fourth. Again \(\kappa=D_0(h)/(h-2)\), and the actual quartic law gives
\[
                 \psi_b=J(b)+g_b-5(b-h)B(b)/4 .
\]
The Gaussian mean gives \(\psi_a\) if \(a\) is Gaussian. If not, the three relevant mean values are already determined and their weighted sum is nonzero in all four Gaussian assignments.

In the other 38 cases, both five-row determinants obtained by adjoining \(\mathcal Jg\) or \(\mathcal J\psi\) to the four generators of \(W\) must vanish. More explicitly, an input agreeing with a base polynomial \(S\) on \(0,1,2,h\) is interpolated by \(S+\sum_{j=a,b}(v_j-S(j))N_j(z)/N_j(j)\), where \(N_a=z(z-1)(z-2)(z-h)(z-b)\), and \(N_b\) exchanges \(a,b\). The verifier integrates these polynomials after clearing only nonzero node differences and any slope denominator. The exact joint gcd of the two determinants has no root after removing the forbidden factors: zero or coincident labels, \(T=0,2\) (collision or \(t=e\)), and the separately checked slope denominator. This excludes every case with an aligned ordinary site.

## Both \(a,b\) depart: four columns are known without the free cubic amplitude

Physical order is now forced: \(1,2,2,h,h,a,b\) among the nonzero clean stages, with \(a,b\) in order. Otherwise one would be among the first four new labels without an earlier secondary disagreement and would be aligned. At the two classes of \(h\) we again have \(\kappa=-(h+7)/4\). On all clean predecessors of \(b\), the constant fifth-grade defect \(k=\psi-g\) equals
\[
               S(z)=J(z)-5(z-h)B(z)/4 .
\]
This is the first-three-predecessor law at \(a\), independent of \(v_a\); the equality holds on both classes at 2 and \(h\). If the last label \(b\) is non-Gaussian, all three Gaussian values of \(k\) are known and their mean is nonzero in the four possible assignments. Otherwise \(k_b\) is determined by its zero Gaussian mean. Write \(N(z)=z(z-1)(z-2)(z-h)(z-a)\). We have four completely known columns
\[
                             k,\quad Zk,\quad I_N,\quad I_S\quad\in W .
\]
For \(I_N,I_S\), the [corrected primitive argument](../erk12-late-surplus-one-adjoint-thirteen-resonant-gaussian-nonfixed-exclusion/README.md) needs agreement only at **predecessors**: \(N=0,\ S=k\) before \(b\), and \(b\) is last and not repeated. This is why the primitive values are pure integrals, even though \(S(b)\) need not equal \(k_b\).

Only the original scalar \(U=g_a\) remains undetermined in \(g\):
\[
     g_1=(1-h)B(1),\qquad g_2=g_h=0,\qquad
     g_b=-(\omega_1g_1+\omega_aU)/\omega_b ,
\]
where \(\omega\) is zero off the Gaussian sites. Hence \(g,Zg,\mathcal Jg\in W\) are known affine functions of \(U\), with \(\mathcal Jg\) obtained by the two cardinal corrections above. Form the signed cofactor row of the four known columns. It annihilates each of the three affine columns even when the known columns lose rank (then the cofactor row is zero). The three pairwise scalar determinants eliminating \(U\) must vanish. Their exact joint gcd after removing node collisions is a nonzero constant in four of the fourteen assignments, has degree five in six, and degree seven in four. These remaining roots are only candidate clocks, not tableaux.

**Do not assume four independent known columns at a candidate clock.** Adjoin the actual fixed marker \(m_z=F(sz)\), \(F(y)=y(132y^5-330y^4+300y^3-120y^2+20y-1)\). It belongs to \(W\), since every represented stage is nonfixed, no stage is terminal, and the marker is constant on both varying fibres. In the free-scale case use \(T^6m\) to clear the physical scale denominator. The determinant of the five now-known columns vanishes. For **each** four-column subset their cofactor row also annihilates \(g,Zg,\mathcal Jg\). The resulting 15 scalar equations must admit the same \(U\); consequently every pairwise elimination determinant vanishes. This argument keeps rank-deficient and zero-amplitude cases and does not divide by a cofactor.

For the ten remaining normalized assignments and five donor choices, the verifier reduces these necessary polynomials modulo the monic characteristic-zero candidate polynomial at the common fixed-field place above \(10{,}000{,}019\). Including the marker and **joint** affine-amplitude constraints always gives gcd one. All coefficient denominators are checked by the reduction; the embedding of \(\sqrt{15}\) is matched to every donor's actual Gaussian triple. The candidate polynomial is monic with good reduction, so any putative characteristic-zero \(T\) is integral at an extending place and would give a common residue root. No integrality or algebraicity of the free amplitude is assumed: it was eliminated using polynomials.

Thus there is no nonfixed \(H\). It is positive by the origin exclusion, and \(s\) is non-Gaussian by the [Gaussian-first fixed exclusion](../erk12-late-surplus-one-adjoint-thirteen-gaussian-first-fixed-exclusion/README.md). The different positive fixed secondary case is still open.

Run the shared input verifier and the exact Python replay with SymPy and python-flint.
