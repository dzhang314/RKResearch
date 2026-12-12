# The fifth cubic read also avoids the fixed roots in the zero-marker core

**Theorem.** In the same real width-nineteen aligned full-spread two-escape multiclock core as the [fixed eighth-clock theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-uniform-cubic-zero-marker-fixed-eighth-exit/README.md), retain singleton \(d=d_2e_2\), \(v^2=vR_3(c)\), zero terminal-marker multiplier \(N_1=0\), and \(v_7=0\). Then both \(v_9\ne0\) and \(F(c_9)\ne0\). Together with the predecessor, the fourth and fifth nonzero cubic reads (at 8 and 9) both avoid the six roots of \(F(X)=XD_5(X)\). The terminal label \(1\) is not one of those roots. The unrestricted real ERK12 interval remains **19–20**. This is an exact original-coordinate scoped result, not a native Lean certificate.

Continue the normalized data \(X=c/t,\ V=v/v_3,\ W=w/(t^2v_3)\), \(t=c_5/2=c_3\), \(S=X_6=2c_7/c_5\), and the true five-input inverse on physical3–7 from the predecessor. There \(c_5,c_7\) are distinct fixed interior roots, \(S\ne0,1,2\), and \(V_8\ne0,\ F(c_8)\ne0\). The [corrected seven/nine theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-uniform-cubic-zero-marker-seven-nine-corrected/README.md) already gives \(V_9\ne0\). Write \(r=X_8,\ y=X_9\), and suppose \(F(ty)=0\). The eighth clock is then different from the ninth and nonzero. The three old raw clocks \(1,2,S\) are distinct and none equals \(r\).

## 1. Remove repeated old raw clocks

At a repeat \(y\in\{1,2,S\}\), the true \(V\)-read is prescribed by uniformity, so the corresponding earlier padded row already solves the actual sixth-grade equations. The only additional tap beyond the original five-input inverse is to physical8. Its actual corrected column must be nonzero to force the old row. In the notation of the predecessor, after the earned factor \(J(r)=(r-1)(r-2)(r-S)\), its first component is
\[
 E_{X^5}=-\frac{r}{3S^2-15S+20}
       [-3S^3+5S^2y+11S^2-20Sy-10S+20y-r(3S^2-15S+20)] .
\]
Here \(r\ne0\). If this coefficient vanishes, it fixes \(r\) by the linear bracket. For all sixty fixed \(c_5,c_7,y\) possibilities, at that reconstructed \(r\) the two remaining actual corrected components are affine in the unknown \(V_8\) with nonzero affine consistency determinant. This is computed by the actual donor input \((r-1)V_8\), not its advanced read. The determinant stays nonzero at the good place, so the three components cannot all vanish. The extra tap is uniquely forced by the real higher equations; the earlier padded row is the unique result, a contradiction. This also covers \(y=1\) independently, although \(F(t)\ne0\) at every fixed pair.

## 2. Fixed ninth clock gives a cubic for the eighth value

Thus \(y\) is different from \(1,2,S,r\), but may be zero. The scaled cubic marker has three known roots \(2,S,y\) because the corresponding three actual nonzero-\(V\) reads occur at roots of \(F\). Its value at \(1\) is \(F(t)\ne0\). Hence it is fixed:
\[
      \mathcal M(X)=m(X-2)(X-S)(X-y),\qquad
                          m=\frac{F(t)}{(S-1)(1-y)} .
\]
The quotient \(Z(X)=F(tX)/\mathcal M(X)\) is a fixed cubic. It satisfies \(Z(1)=1\); for \(y\ne0\) it also satisfies \(Z(0)=0\). At raw8 the true fit value satisfies \(\mathcal V(r)=Z(r)\). Write the true uniform cubic as \(\mathcal V=A+\kappa J\) with \(A=X^2(2-X)-4(X-1)(X-S)/(2-S)\). The actual cubic coefficient must therefore be
\[
  \kappa=\frac{K_0(r)}{D(r)},\qquad
                  K_0(X)=\frac{Z(X)-A(X)}{X-1},\qquad
                  D(X)=(X-2)(X-S).
\]
This division by \(X-1\) is exact, and \(K_0\) has degree at most two. The assumed nonzero \(V_9\) says \(V_y^*(r):=A(y)D(r)+J(y)K_0(r)\ne0\), since \(D(r)\ne0\).

## 3. Quartic compatibility equations

Use the three original grade-six inputs \(f\in\{X^5,X^2V,W\}\) and their true affine \(W\)-coefficients \(L_f\) as calibrated on physical5,7. Write \(I_f(x,v)\) for the base advance using the old five-input inverse, \(W_0(x,v)\) for the base \(W\)-value, \(s_f(x)\) for the scalar primitive (after the known stage-2 term), and \(P_{2,f}\) for the cubic-head coefficient interpolated on the three old nonzero-\(V\) sites. Thus
\[
 C_f(x,v)=I_f(x,v)-s_f(x)-W_0(x,v)L_f(x)-vP_{2,f}(x)
\]
is affine in \(v\). By the old raw calibrations and the old clean calibrations, \(C_f(2,v)=C_f(S,v)=0\) for **every** \(v\): at each of these clocks it vanishes on the two actual donor statuses, so the affine function is zero. Also \(C_f(1,1)=0\). It follows that \(C_f(X,Z(X))/J(X)\) is an exact polynomial \(D_f^\star(X)\) of degree at most three.

Likewise the corrected extra contribution of a prospective donor \(X=r,V=Z(r)\) to the actual receiver equation is
\[
 \text{actual \(f\)-read at the donor}
   -\text{old-input interpolation of that read}
   -L_f(y)\,[\, (r-1)Z(r)-\text{old-input interpolation of the driver}\,].
\]
The same two-status argument at \(2,S\), and the actual old donor at \(1\), make this divisible by \(J(r)\). Denote its normalized quotient by \(E_f^\star(r;y)\), of degree at most two in \(r\). The donor \(f=W\) is evaluated using its actual reconstructed \(W_0(r,Z(r))\); its driver correction still uses \((r-1)Z(r)\), not \(W_0\).

At the fixed receiver \(y\), put \(D_f(y;\kappa)=C_f(y,A(y)+\kappa J(y))/J(y)\). The true fourth raw calibration of the pure \(V\)-multiplier, followed by the one additional raw8 tap at physical9, gives the same common scalar relation \(N_f+\alpha E_f^\star=0\) as in the predecessor. After multiplication of its first column by \(D(r)\), this column is the polynomial
\[
 N_f^\star(r)=
 \frac{
 Z(r) D(r)D_f(y;K_0(r)/D(r))-D_f^\star(r)V_y^*(r)
 }{y-r}.
\]
The division is exact, by interpolation and \(V(r)=Z(r)\); its degree is at most four. Hence the three minors of \(N^\star,E^\star\) have degree at most six. These are constraints on the same actual tap; no inverse of an unknown tableau tap is required.

* If \(y\ne0\), then \(Z(0)=0\), all base inputs and actual driver values vanish at \((0,0)\), and \(J(0)\ne0\). Thus both columns vanish at \(r=0\), so every minor is exactly divisible by \(r^2\). This division is legitimate since \(r\ne0\). The deflated polynomials have degree at most four.
* If \(y=0\), then \(C_f(0,v)\) is homogeneous linear in \(v\), since the base right sides and the driver are homogeneous there and the scalar primitive is zero. Thus \(D_f(y;\kappa)\) is a constant times \(\mathcal V(y)\). In \(N_f^\star\) this gives the exact common factor \(V_y^*(r)\), nonzero on the actual ninth raw clock. After removing it, the remaining numerator has degree at most three, and the division by \(-r\) is exact: at \(r=0\), \(D_f^\star(0)\) is the same constant times \(Z(0)\). Hence the deflated first column has degree at most two, and the deflated minors have degree at most four here too.

At split prime 1609, the sixty complete nonzero fixed-ninth fixtures and twenty numerical-origin fixtures retain quartic leaders and have constant gcd after these exact divisions. Thus any actual common root would be integral at a place over 1609 and would contradict the good residue gcd. This excludes both cases. The first branch's nonzero fixed denominators and the old repeat guards are checked at the same place. The old fifth-degree and eighth-clock certificates are not rerun by this packet; its new exact input calculations use only their stated paid identities. No finite-field step reduces arbitrary raw-stage taps or assumes a numerical stage constraint beyond the actual marker.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
