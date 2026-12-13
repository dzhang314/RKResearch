# The shallow filled scalar factors into an affine and a quadratic law

**Proposition.** In the original odd affine off-filled rank-three **shallow filled** leaf of the [small old-or-filled projection](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-odd-no-old-marker-shallow-midpoint-or-filled-projections/README.md), with all its actual units and characteristic-zero guards, the genuine filled read gives the two residue alternatives below. Their scale projections are nonzero univariate polynomials of degrees at most \(15\) and \(25\), and at a fixed permitted scale each alternative is reducible to degree at most two in a paid reciprocal clock. This is a finite residue reduction, not an exclusion, and does not use either old midpoint-resident branch. Unrestricted real ERK12 stays **19–20**. Source-only proof.

Use the previous reduced coefficients \(h_0,L,V_0,W=V_0-L,C_t\), \(b_0=W/L\), and let \(v=r/(2-r)\), \(z_v=1/v\), \(\Omega=V_0/L=1+b_0\), \(T_0=h_0+3\). The actual \(v,1+v,L,j_c\) are units, since \(r,2-r\) are units. These changes do not treat an old pole as a finite harmonic or late clock. The genuine shallow equation, after multiplying \(F_0=0\) by \(v^2\), is
\[
             P_v=7Lv^3+C_t v^2+\tfrac{15t-7}{2}b_0v+9b_0^2=0 .
\]
Its \(v\)-leader is a unit in the entire paid chart.

## 1. Factor the original fill without extra inverses

From the original old coefficient formulas,
\[
 \frac{K}{j_c}=-\tfrac14(Lv+h_0+2+z_v),\qquad
 \frac{e_c}{j_c}=-\tfrac12(1+z_v+h_0),\qquad
 j_c=-(1+z_v).
\]
Thus \(Q_c(2)/j_c=-Lv\) and \(\gamma_c/j_c=-5Lv-h_0-3-z_v\), applying the true \(\gamma_c=20K-8e_c+3j_c\). The quantity \((2-r)Q_c(2)\) is exactly \(2L\). Also the old identities give \(4M=W+10C+4h_0+3\) and \(L=1+h_0+2C\). Substitute these and \(1+2s=1+b_0 z_v\) in the genuine scalar
\[
 F_2=(2Q_c(2)+\gamma_c)(1+2s)
            -j_c[(2-r)Q_c(2)+4(K+M)]
\]
of the preceding proof. Writing the negative of that scalar divided by the unit \(j_c\), the \(Lv\)-term is \(8Lv\), the constant term apart from that term is \(2h_0+5+3L+4M+7W=T_0+8V_0\), and the coefficients of \(z_v,z_v^2\) are \(1+T_0\Omega,\Omega\). Hence the exact factorization is
\[
                         -F_2/j_c=(1+\Omega z_v)(T_0+z_v+8Lv).
\]
The residue of a genuine filled branch therefore satisfies at least one of
\[
 \text{I: }v=-V_0/L,\qquad
 \text{II: }Q_v=8Lv^2+T_0v+1=0.
\]
In I the units \(v,1+v\) also pay \(V_0,W\), and \(r=2V_0/W\). In II the quadratic leader is a unit and the constant is one; retain the actual exclusion \(v=-1\).

## 2. Two fixed projections avoid any bivariate resultant

For I, substitute \(-V_0/L\) in \(P_v\), multiply by \(L^2\), and obtain the necessary polynomial
\[
 F_{\rm I}(t)=-7V_0^3+C_tV_0^2-\tfrac{15t-7}{2}WV_0+9W^2 .
\]
It has degree at most \(15\). At unit \(L\), this substitution is equivalent to the \(P_v\) read for this first alternative, with \(V_0,W\) units as stated.

For II, the unit quadratic quotient gives
\[
 v^2=(-T_0v-1)/(8L),\qquad
 v^3=((T_0^2-8L)v+T_0)/(64L^2).
\]
The remainder of \(64L^2P_v\) is \(E_0+E_1v\), with
\[
 E_0=L(7T_0-8C_t)+576W^2,\qquad
 E_1=L[7(T_0^2-8L)-8C_tT_0+32(15t-7)W].
\]
Both formulas apply without requiring a unit \(E_1\). Any common root forces
\[
                     F_{\rm II}(t)=8LE_0^2-T_0E_0E_1+E_1^2=0 .
\]
If \(E_1\ne0\), this is \(E_1^2Q_v(-E_0/E_1)=0\); if \(E_1=0\), the original affine read requires \(E_0=0\). Thus the necessary implication includes rank loss of the affine read and does not classify such roots. The \(t\)-degree is at most \(25\) from \(\deg E_0\le10,\ \deg E_1\le11\). For nonidentity of both polynomials, formally substitute \(t=1\) in the already cleared scale polynomials: \(L=18,\ V_0=31,\ W=13,\ T_0=13,\ C_t=21\) in \(\mathbb F_{47}\). This gives \(F_{\rm I}=23,\ E_0=31,\ E_1=7,\ F_{\rm II}=17\). These are coefficient witnesses, not proposed actual tableaux.

The paid scale factors common to both alternatives are \(t\,D_5(2t)L(t-7)(t-11)(t-24)\); in I also \(V_0W\). For any II scale left by this saturation, the actual \(v\)-gcd is that of the full quadratic \(Q_v\) and the affine \(E_0+E_1v\), keeping the case in which the affine is zero. Only the actual \(v=0,-1\) may be removed from that gcd for the stated change of variables. Odd extension degree rules out even-degree irreducible scale factors and even-degree irreducible clock factors over the scale field. In I linear \(t\) makes \(r\) rational; in II linear \(t\) can only have linear \(v\) in an odd-degree residue field because its true polynomial is quadratic. Such rational affine pairs are already excluded by the guarded source. None of this says how the still unknown factorization of the two scale projections turns out, or implies a characteristic-zero lift.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
