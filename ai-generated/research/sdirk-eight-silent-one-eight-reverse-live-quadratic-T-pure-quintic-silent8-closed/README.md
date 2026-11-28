# Quadratic reverse numerator, pure fifth Legendre, actual silent eighth

This excludes the pure \(S\propto\ell_5\), quadratic-\(T\) branch at the **actual** ordinary-silent, reverse-live eighth in the strict order-eight ten-stage chart over characteristic-zero fields. Physical one is ordinarily and reversely silent and has the sole nonzero quadratic defect. All nine later physical clocks are distinct; eight are ordinarily weighted. The proof keeps both fronts and both algebraic literal signs, includes shared \(T,S\), and uses neither ordering nor positivity. It does not address an arbitrary genuine quintic profile.

## Paid ordinary signed cofactor

Rescale \(S,T\) by the same nonzero constant so \(S=\ell_5\), with \(\ell_j\) shifted monic Legendre polynomials. Write \(W_P(X)=I_Y((P(X)-P(Y))/(X-Y))\), where \(I(Y^j)=1/(j+1)\). From the [nine-site paid identity](../sdirk-eight-silent-one-nine-site-pade/README.md), deflation at the genuinely reverse-live extra ordinary-silent site gives the actual ordinary read
\[
 b_i h_i D_8'(c_i)=\mu T(c_i),\qquad S(c_i)=T(c_i)h_i,\qquad \mu\ne0.
\]
Here \(D_8\) is the monic ordinary nodal polynomial. The exact ordinary divided-difference equation is \(S W_{D_8}-D_8 W_S=\mu T^2\), from the same evaluation and orthogonality argument as in the [adjacent low-degree cofactor proof](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-pure-cubic-silent8-closed/README.md#signed-low-degree-cofactor-valid-at-shared-roots). Its degree is at most four and it is verified on eight actual ordinary clocks. Even at a shared ordinary root the two sides agree, without dividing by \(T(c_i)\).

Use
\[
 \ell_5=(X-\tfrac12)\ell_4-\tfrac4{63}\ell_3,\qquad
 \ell_5W_{\ell_4}-\ell_4W_{\ell_5}=-1/44100,\qquad
 W_{T^2\ell_4}=T^2W_{\ell_4}.
\]
These are checked by the generic exact scalar replay. The nonzero adjacent identity gives \(\gcd(S,W_S)=1\) regardless of \(\gcd(S,T)\). Subtracting the signed cofactor with \(\lambda=-44100\mu\ne0\) and reducing modulo \(S\) gives
\[
                    D_8=\lambda T^2\ell_4+S R_3,\qquad \deg R_3\le3.
\]
Both terms can have degree eight: \(R_3\) is not presumed monic, and its leading coefficient is not inferred from an unpaid scalar precision-eight condition. The [native scalar Bezout reduction](../../lean/RKCert/ReviewedNative/SDIRK8QuadraticReversePureQuinticScalar.lean) checks the polynomial division argument and the true zero amplitude at a shared ordinary hole.

## True four ordinary pegs and exact univariate terminal projection

The [degree-independent actual silent-eighth law](../sdirk-eight-silent-one-eight-reverse-live-affine-coprime-quintic-pure8-closed/README.md) gives \(u^3-4u^2-u+2=0,\ x=c_{10}=1-\gamma,\ c=c_9=x-\gamma u,\ c_8=2c-x,\ k=1+2u-u^2\) and \(2h(c)=k h(x)\). The four genuine ordinary pegs \(a=c_2,b=c_3,c,x\) have nonzero actual \(h\). Therefore \(S,T\) are nonzero on these four clocks by the paid signed and mixed reads, not by global coprimality. The front uses true \(a=\gamma A_0,b=\gamma B_0\) and literal amplitudes \(h_a,h_b\) from the two paid early phases.

Set \(E_2(X)=(X-a)(X-b)\) and \(U(X)=(b-X)S(a)/h_a+(X-a)S(b)/h_b\). The true early values give \((b-a)T=U+\eta E_2,\ \eta\ne0\). Use the true penultimate amplitude comparison to obtain \(\alpha\eta+\beta=0\) with
\[
 \alpha=2S(c)E_2(x)-kS(x)E_2(c),\quad
 \beta=2S(c)U(x)-kS(x)U(c),\quad
 Z=U(c)E_2(x)-U(x)E_2(c).
\]
The exact degrees in \(\gamma\) are seven and eleven for \(\alpha,\beta\); the exact gcd is one for both fronts. Thus there is no genuine coefficient-rank loss. For \(F=\alpha U-\beta E_2=\alpha(b-a)T\), the exact identities are \(F(x)=kS(x)Z,\ F(c)=2S(c)Z\). In particular \(Z\ne0\) in the source.

Interpolate \(-F(e)^2\ell_4(e)/S(e)\) at the true \(e=a,b,c,x\) by a polynomial of degree at most three. Its common Vandermonde-scaled numerator is \(R\), with Vandermonde \(\mathcal V\). The evaluations are polynomial, using \(F(a)=\alpha(b-a)S(a)/h_a\) and similarly at \(b\), and the two exact endpoint identities above. Hence \(D_*=\mathcal V F^2\ell_4+S R\) is a nonzero scaling of the true \(D_8\) by the signed cofactor formula. Write \(K\) for its quotient by the four actual peg factors.

The genuine derivative law \(k F(x)D_*'(c)=2 F(c)D_*'(x)\), from \(b_9=b_{10}\) and the actual signed read, cancels the true \(Z\) and gives
\[
 4S(c)D_*'(x)-k^2S(x)D_*'(c)=0 .
\]
This polynomial has exact \(\gamma\)-degree 40. The replay cancels only the exact product \(\gamma^3(x-a)(x-b)(c-a)(c-b)S(c)S(x)\), genuinely nonzero. The retained degree-23 diagonal is full.

## Actual fourth, including any common root

The genuine normalized fourth amplitude \(H_4(s)\), \(s=c_4/\gamma\), is from the two earlier literal clocks and the paid first-three predecessor moments. If using the independent pure-four graph, its three directions on the nine sites remain independent even for \(T,S\) sharing roots: a dependence would give the polynomial identity \(\ell S+dT\ell_4=0\), \(\deg\ell\le1\), and \(\gcd(\ell_5,\ell_4)=1\) and \(\deg T<5\) force \(d=0\). The physical first axis is separate. At an actual shared ordinary fourth \(h_4=0\) by the paid \(b_4h_4D_8'(c_4)=\mu T(c_4)\), not by cancelling a profile factor.

The replay requires the actual \(K(\gamma s)=0\) and the cleared, exact literal cubic
\[
 \frac{\alpha(b-a)S(\gamma s)-F(\gamma s)H_4(s)}
      {(s-A_0)(s-B_0)}=0 .
\]
It divides only the two earlier-clock polynomial factors. There is **no division by \(T\) at the fourth**; the internal polynomial equality just uses \(S(c_4)=T(c_4)h_4\) for its actual amplitude.

At \(p=1031,u=316,t=279,752\), the exact independent degree-two and degree-three coefficient fields have simple residue roots. The actual diagonal is full degree 23, giving an integral \(\gamma\) at either place. The complete factor degrees are \(1,1,10,11\) for star at both places; \(1,2,8,12\) and \(4,5,14\) for arithmetic. In every field the two actual \(s\) parents retain full degrees three and four and have gcd one. Thus an actual integral \(s\) is impossible. No ordinary-hole, lost-leading or reduced candidate is classed as a genuine zero by assumption.

Run `python3 check_cofactor.py` and `python3 quintic_local.py` with `python-flint==0.9.0`. Native scalar identities are checked with Lean and matching Mathlib `4.36.0`. Literal chronology and exact arithmetic are source-level. Other genuine quadratic-\(T\) quintic cases, other actual silent placements, and other supports remain separate. The unrestricted stage interval remains **10–11**.
