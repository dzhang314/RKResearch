# Some ordinary Gaussian stage must depart from the initial cubic formula

**Theorem.** In the real nineteen-stage, thirteen-clock minimal-donor chart with two cubic-varying labels, at least one *nonvarying* Gaussian abscissa has cubic value different from \(P(z)=z^2(z-2)/4\), in normalized coordinates. If one changing fibre is Gaussian, this is the [previous primitive exclusion](../erk12-late-surplus-one-adjoint-thirteen-two-fibre-primitive-exclusion/README.md); two cannot be Gaussian. We prove the remaining case, where neither is Gaussian. This excludes an entire pattern of original cubic values, not all thirteen-clock tableaux or the unrestricted width.

Write \(s\) for the first nonzero clean abscissa, \(e=2s\) for the first changing label and \(H=sh\) for the other. Let \(t\) be the physical interior donor, \(G\) its three-point Gaussian set, and \(z=c/s\). Set \(B(z)=(z-2)P(z)\). Suppose all three ordinary Gaussian sites have \(v=P(z)\). The genuine fifth-grade defect \(g=(Z-hI)(Z-2I)\mathbf v\) has zero Gaussian mean, so
\[
           \int_0^t (x-H)x^2(x-e)^2\,dx=0 .                         \tag{1}
\]
The Gaussian rule is exact in degree five. Consequently \(0<H<t\), and \(t\) is the unique *positive endpoint* for which the integral vanishes, by strict increase of the weighted mean in the endpoint. If \(H=s\), (1) is impossible: after scaling by \(s=H>0\), the integral of \((x-1)x^2(x-2)^2\) is \(x^3(x-2)^3/6\). Thus \(t=2s=e\), but \(e\) is not fixed.

Throughout the proof, \(g\) agrees with the degree-five scalar polynomial \(S(z)=(z-h)B(z)\) at all nonfixed clean sites. Indeed if \(H\) is nonfixed the five such labels are \(e,H,G\); if \(H\) is fixed the fifth nonfixed label is \(s\), as verified below. At \(H\) itself agreement is automatic even when its cubic varies. At a truthful fixed row the dirty incoming scalar total vanishes, the original row integrates scalar polynomials through degree five, and it annihilates \(g\). The first positive truthful fixed row consequently has endpoint \(t\), provided any positive fixed predecessor is at \(H\) and has \(S(h)=g_h=0\). These conditions apply in both cases below.

## When the second changing label is nonfixed

Since \(s\ne H\), \(s\) is a Gaussian abscissa: it is one of the five nonfixed clean labels, its cubic is nonzero, and all fixed stages are truthful. It cannot be the Gaussian midpoint, since then \(e=t\) would be fixed. The five choices of \(t\) and two outer choices for \(s\) determine \(e\) and then \(H\) by (1). The first positive fixed row \(t\) has only the origin and those five possible earlier clean labels. Uniqueness of degree-five quadrature on these six labels forces its pooled scalar weights to be Gaussian ones on \(G\) and zero elsewhere. All three Gaussian labels occur before it.

Both cubic classes also occur on each changing fibre before \(t\). At \(e\) this follows from the original earliest-disagreement theorem. If only one class of \(H\) were available, its total cubic transfer would vanish because its scalar weight is zero. The three zero marked moments of \(\mathbf v\) would then be supported on \(G\cup\{e\}\). The ordinary Gaussian cubic transfers are nonzero, so all four transfers are nonzero and proportional to \(1/N'(u)\), with \(N(u)=(u-e)\prod_{a\in G}(u-a)\). Substituting \(v=P(u/s)\) at all three Gaussian nodes would make
\(\omega_u\,u^2(u-e)^2\prod_{a\in G\setminus\{u\}}(u-a)\) the same nonzero number for all three. The middle Gaussian has a negative derivative product and the outer two positive ones. This is impossible.

The [primitive restriction](../erk12-late-surplus-one-adjoint-thirteen-two-fibre-primitive-exclusion/README.md) now applies: all five nonfixed labels and both classes are present before the first positive fixed row. On these labels the constant grade-six space is \(W=\langle g,Zg,\psi,Z\psi\rangle\), and both primitives of \(g,\psi\), formed by interpolating through zero and the five labels and integrating, belong to \(W\). These two fifth-grade defects are independent on the five labels: the global constant basis is independent and its only other member \(\mathbf d\) is supported on the dirty fibre; they vanish on fixed and dirty fibres. For all ten new label assignments the same two four-by-five matrices (fixed marker, primitive, Gaussian mean) have rank four. They would put both \(g,\psi\) in a one-dimensional kernel, excluding the ten assignments.

## When the second changing label is fixed

By (1), \(H,t\) are distinct interior fixed nodes. With \(r=H/t,\ q=e/t\), (1) reads
\[
          (1/4-r/3)q^2+(-2/5+r/2)q+1/6-r/5=0 .                     \tag{2}
\]
For all twenty ordered pairs of distinct fixed interiors the leading coefficient and discriminant are units at the chosen place, and at both residual roots the nonzero normalized labels \(1,2,h,G/s\) are pairwise distinct. In particular \(s\) is not Gaussian, is not \(H\), and is not fixed (at any other fixed label its first nonzero cubic would contradict truthfulness). Thus all five nonfixed clean labels are precisely \(s,e,G\), as claimed. We test the overinclusive list of ordered pairs; no root with \(H\ge t\) need actually be real-admissible.

The cubic on \(H\) takes exactly the values \(0,k\) with \(k\ne0\). Indeed \(v^2\) is locally affine in \(v\), and the nonzero fixed compensating mass kills all defects, so the affine constant is zero. Every grade-six defect restricts there to a multiple of \(v\). The zero class is therefore truthful. All other fixed stages are truthful. The first positive truthful fixed row is \(t\) by (1). Hence only the \(k\)-class of \(H\) can occur before \(t\).

Recall that whenever all earlier clean rows have \((z-2)v=B(z)\), the actual row has
\[
 \chi=J_0(z)+D_0(z)v,\quad J_0(z)=z^3(3z^2-15z+20)/48,\quad
 D_0(z)=-z^2/4-5z/4+7/2 .
\]
Write \(K(z)=J_0(z)+D_0(z)P(z)\). No truthful positive row can follow a wholly aligned prefix, since this would require \(J_0(z)=0\) there. Thus the \(k\)-class at \(H\) occurs before \(t\) and \(k\ne P(h)\): all nonfixed clean labels are already cubic-aligned after multiplication by \(z-2\). At the first \(H\), its predecessors were aligned, so \(\chi_h=J_0(h)+D_0(h)k\). This first \(H\) cannot be any of the first four distinct nonzero clean labels, by the actual quartic induction with no previous change other than \(e\).

**Exactly two Gaussian labels occur before \(H\); the third occurs between \(H\) and \(t\).** At least two must occur before \(H\), since the only remaining earlier labels are \(s,e\). If all three were before \(H\), or if the last one did not precede \(t\), the only differences from the scalar input polynomials \(B,zB,K\) among the clean predecessors of \(t\) would be at \(H\). The labels before \(H\) have \(\chi=K\), including both early cubic classes at 2, and only the initial \(k\)-class is available at \(H\). Its two differences are \(\Delta=(h-2)(k-P(h))\ne0\) and \(D_0(h)\Delta/(h-2)\). The [single-mismatch fixed-row calculation](../erk12-late-surplus-one-adjoint-solitary-single-gauss-prefix/README.md) applies verbatim: integrating \(B,zB,K\) forces the physical ratio \(H/t\) to have degree three over \(\mathbb Q\). But the fixed abscissae lie in the tower of three quadratic extensions given in that proof. This contradiction proves the stated chronology, including physical occurrence of all five nonfixed clean labels before \(t\).

## Two determinants on the sole remaining scalar

Let \(\lambda=1/k\). Since \(\chi\) is proportional to \(v\) at the fixed \(H\), its slope there is \(\beta=J_0(h)\lambda+D_0(h)\). The fibrewise-constant defect \(\psi=\chi-\beta(Z-2I)\mathbf v/(h-2)\) has known values at \(1,2\) and the two early Gaussian abscissae:
\[
                    \psi(z)=K(z)-\beta B(z)/(h-2).
\]
Its value at the remaining Gaussian abscissa is determined by its zero Gaussian mean. Hence the five numerical values of \(\psi\), and those of \(Z\psi\), are affine functions of \(\lambda\).

As before the fixed marker \(m(z)=F(sz)\), with \(F(X)=X(132X^5-330X^4+300X^3-120X^2+20X-1)\), lies in \(W=\langle g,Zg,\psi,Z\psi\rangle\) on the five nonfixed labels. For the second constraint put \(I_S(z)=\int_0^z S(x)\,dx\). The corrected primitive with values
\[
           U(z)=I_S(z)-\frac{\lambda I_S(h)}{h-2}B(z)
\]
on those five labels also lies in \(W\). Here the correction is necessary, since only the nonzero class of \(H\) was observed before the first truthful positive fixed row. To see this, start with the sixth-grade vector \(I_S(\mathbf z)-LS(\mathbf z)+Lg-2S(\theta)\mathbf v/\theta\), \(\theta=f/s\), from the [primitive construction](../erk12-late-surplus-one-adjoint-thirteen-two-fibre-primitive-exclusion/README.md). On the prefix through all five nonfixed labels and the first \(H\) it equals \(I_S(z)\): the only positive fixed predecessors can be at \(H\), where \(S(h)=g_h=0\). Subtract \(\lambda I_S(h)(Z-2I)\mathbf v/(h-2)\). The new vector is zero on the \(k\)-class at \(H\), hence on the whole fixed fibre by proportionality to \(v\). It is constant on the two differing classes already observed at \(e\), and all other fibres have dimension one. Its restriction to the five nonfixed labels is exactly \(U\), including at \(e\) because \(B(2)=0\).

Consequently both five-by-five determinants with first four rows \(g,Zg,\psi,Z\psi\) and last row respectively \(m,U\) must vanish. They have degrees at most two and three in \(\lambda\). For each ordered pair in (2), both conjugate scale roots and each of the three choices of the last Gaussian label, the verifier obtains a full-degree quadratic for the first determinant and a coprime second determinant. This excludes all 120 guarded alternatives.

The arithmetic is a characteristic-zero certificate. The common place over \(10{,}000{,}019\) gives a unit leading coefficient for (2), so both \(q\) and every required inverse remain integral after passing to any extending place; the verifier explicitly checks the nonzero denominators at *both* reduced roots in the quadratic residue-field extension. For the marker equation the degree-two leading coefficient again remains a unit, so a putative \(\lambda\) would be integral there. Its reduction would solve both reduced determinant equations, impossible by their gcd. No preservation of the second determinant's nominal cubic degree is required. Evaluating the two determinants at three and four field elements is exact interpolation from their proved degree bounds, not parameter sampling.

Run the shared input verifier and the exact Python replay with SymPy and python-flint. The theorem says that some *regular Gaussian* site is not aligned; a two-fibre tableau with such a departure remains open.
