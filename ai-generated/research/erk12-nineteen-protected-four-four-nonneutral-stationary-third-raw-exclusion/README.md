# The later fixed root cannot be the third physical abscissa

**Theorem.** Consider an original real explicit order-twelve tableau of width nineteen in the stationary nonneutral protected four/four chart. Let \(a\) be the positive fixed root whose honest failure occurs later. Then \(c_3\ne a\). In particular neither of its two original nonbinary raw sites can be physical stage 3. This excludes an entire inlet, in every chronological ordering of the fixed roots and for every nonzero \(c_2\); it does not settle other inlets or the unrestricted real 19–20 stage interval.

Suppose \(c_3=a\). As in [the finite-ten reduction, §§1–3](../erk12-nineteen-protected-four-four-nonneutral-stationary-finite-ten-clocks/README.md), the unequal pair at \(\sigma=2a\) consists of the spare and a canonical. Neither stage 6 nor 7 can have abscissa \(a=c_3\), so both are canonical. Write \(p=p_m/m\) for the normalized canonical amplitude cubic, with fixed monic numerator \(p_m\) and its three distinct roots \(\mu_i\). The abscissae of 6 and 7 are distinct roots of
\[
          p_m(X)-m h(X),\qquad h(X)=(X/a)^2(2-X/a).
\]
If this is cubic with remaining root \(u\) (counting multiplicity), then \(m=p_m(u)/h(u)\). The denominator is nonzero because the cubic has no roots at 0 or at \(\sigma\). Divide by \(X-u\) and make monic to obtain the polynomial \(D_2\) of the selected pair. If the degree drops, then \(m=-a^3\); the polynomial must have degree two since it has two distinct physical roots. This case is tested directly. Put \(D_3=(X-\sigma)D_2\).

Use the four zero-through-seven fifth-grade inputs from §1 of the finite-ten reduction, with pairs \((N_i,\beta_i)=(D_3,0),(XD_3,0),(X^2D_3,0),(0,1)\); their models are \(\phi_i=N_i-pq_i\). The interpolation data there determine the accessory value \(u_1\ne0\) on physical 3, with normalized amplitude \(v=1\ne P=p(a)\). Put \(F_i=J\phi_i\), \(T=J[X^2(X-\sigma)^2]\), \(B=JT\), where \(J\) integrates from zero, and let \(h_F\) be the quadratic interpolating \(F(\mu_i)/D_3(\mu_i)\). In addition to the known grade-six identities, we use the full **grade-five** harmonic advance: at a canonical eighth stage \(x\), its value \(D_3(x)h_T(x)\) vanishes. Since \(x\) is fresh, this gives \(h_T(x)=0\).

### Both 8 and 9 are canonical

Let their abscissae be \(x,y\). From §3, the cross product \(g\) of \((B(\mu_i))\) and \((F_3(\mu_i))\) is proportional to the vector
\[
          \left(\frac{1}{p_m'(\mu_i)D_3(\mu_i)(x-\mu_i)(y-\mu_i)}\right)_i
\]
by the real linear independence of the two model rows. All three \(g_i\) are therefore nonzero. Write \(V_j=\sum_i g_iF_j(\mu_i)\), \(j=0,1,2\); this triple is proportional to \((1,x,x^2)\), even if its common multiplier vanishes. Put \(A_i=g_i p_m'(\mu_i)D_3(\mu_i)\), and interpolate the quadratic \(Q(\mu_i)=\prod_{k\ne i} A_k\). It is proportional to \((X-x)(X-y)\). Hence the following four equations are necessary:
\[
 V_1^2-V_0V_2=0,\quad h_T^{\rm hom}(V_1,V_0)=Q^{\rm hom}(V_1,V_0)=0,
 \quad \operatorname{Res}^{(2,2)}(h_T,Q)=0 .
\]
Here the superscript homogenizes to degree two; there is no division by \(V_0\). The resultant is the fixed-size determinant, so a finite common root makes it vanish even after a degree drop.

### 8 is the second raw and 9 canonical

Write \(s=(\mu_1,\mu_2,\mu_3,a)\), \(D_i=D_3(s_i)\), \(k_i=1/D_i\) for the first three, \(k_4=\xi/D_4\), where \(\xi=D_3(a)h_T(a)/T(a)\ne0\). The other raw amplitude \(v_2\) and its accessory ratio \(r=u_2/u_1\) are fixed by the nonzero denominators in §3. On this raw the \(i\)th input has value \(M_i=N_i(a)+(v_2-P)q_i(a)+r\beta_i u_1\). The reduced canonical cubic of its advance takes values \(k_j F_i(s_j)\) at the four interpolation sites. At the new canonical abscissa \(x\) its value must be a common scalar times \(M_i\), by triangularity and the first seven zeros. With cardinal polynomials \(L_j\), the vector whose first four entries are \(k_jL_j(x)\) and whose fifth entry is that scalar therefore lies in the kernel of
\[
                           [\,F_i(s_j)\mid -M_i\,]_{i=0}^3 .
\]
It is nonzero since the cardinal polynomials sum to one. Write \(c_j\) for its matrix's alternating column-deletion minors, \(G=\prod_j(X-s_j)\), \(n_j=c_jG'(s_j)/k_j\). At rank four, \(n_j(x-s_j)\) is independent of \(j\) by the cardinal formula; at lower rank every \(c_j\) is zero. Thus each of the four triples \(i<j<k\) gives the necessary equation
\[
                n_i n_j(s_i-s_j)+n_jn_k(s_j-s_k)+n_kn_i(s_k-s_i)=0.
\]
No cofactor is divided out.

### 8 canonical and 9 the second raw

At \(x=c_8\) we have \(h_T(x)=0\). For any model write \(d_F(X)=[p(X)h_F(a)-P h_F(X)]/(X-a)\), an exact polynomial division, and \(C_i=B(a)d_{F_i}-F_i(a)d_B\). Section 3 shows the four-vector \((C_i(x))\) proportional to \((1,x,x^2,0)\). Consequently \(h_T\) must have a common zero with each of \(C_3, C_1-XC_0, C_2-X^2C_0\). The replay pseudo-reduces these against the nominal quadratic and takes the three fixed-size quadratic resultants. Pseudo-reduction multiplies by the leading coefficient instead of dividing; every derived polynomial still vanishes at a common finite zero, including when the leading coefficient specializes to zero.

### Why these are exclusions, not just finite reductions

All three lists above are equations in the **single initial parameter** \(u\) on the generic cubic branch, and constants on the separate quadratic branch. In the fixed degree-eight Lobatto field the replay clears denominators, then removes from the first nonzero equation only factors of guards known not to vanish at any physical point: true nonzero scales, the leading coefficient of the selected harmonic polynomial, the values of \(D_3\) at the four fixed sites, the genuine first-raw accessory, the nonbinary mismatch and canonical amplitude, and, as appropriate, the nonzero cross-product entries or the genuine second-raw calibration factors. All rational denominators inverted in constructing the equations are nonzero at admissible parameters; for example \(D_2(\sigma)\ne0\) because all three canonical clocks are distinct. The gcd with the other equations is a **constant** in every case. On the quadratic branch at least one scalar in each list is nonzero. These are conditions on the original tableau, not on a modified representative.

The arithmetic uses exact rational coefficient polynomials modulo the irreducible octic. The code checks all eight field substitutions \(\alpha\mapsto\pm\alpha,\beta\mapsto\pm\beta\), including the interchange of the two generators. They cover the twenty ordered fixed-root choices in four orbits and are computed from the field relations, not numerical approximations. The sole modular optimization is a proof of coprimality: the specialization \(w\mapsto4190\pmod{5051}\) respects the octic; when both degrees are preserved and the reduced polynomials are coprime their characteristic-zero resultant is nonzero. Otherwise the replay computes the gcd over the characteristic-zero field. No factor is removed on modular evidence alone.

Written proof and exact arithmetic, not a native Lean theorem. With python-flint installed:

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B check.py | diff -u check.expected.txt -
