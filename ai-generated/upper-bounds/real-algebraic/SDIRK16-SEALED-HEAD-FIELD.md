# The exact degree-432 field of the sealed SDIRK head

**Result.** The literal sealed-head moments used in the fixed-head SDIRK10 proofs lie in an exact degree-432 field. Four small irreducible reductions certify a monic tower for its head coordinates. A complete simple scalar branch at prime 1019 gives a legitimate residue of this field; it is not a sampled surrogate head. In particular it certifies the model coefficient matrix is invertible, and it can certify later polynomial nonzero and gcd degree statements. This does not by itself exclude a tableau.

## Literal front variables

Use the archived head variable \(a_h=3/5\) (not the later unknown old affine parameter). Its first three clocks are \(1,3/5,1/5\). Let \(d,v,w,z\) be the remaining head-clock variables in the existing sealed root, and \(\mu=J-I\) with primitive from zero. Directly in the archived first-four construction, the polynomial interpolating the actual defect on those four clocks is
\[
 G_h(X)=H_h(X)+\lambda_h Q_h(X),\quad
 H_h=\frac{147}{106}X^2-\frac{54}{53}X+\frac7{53},\quad
 Q_h=(X-1)(X-\tfrac35)(X-\tfrac15),\quad
 \lambda_h=-\frac{2450}{53(51d-95)} .
\]
The degree-three interpolation of the clock-marked defect is \(XH_h+\lambda_h d Q_h\), because \(XQ_h\) reduces to \(dQ_h\) modulo \((X-d)Q_h\). The two true \(v\)-port gates say that \(\mu\) of both polynomials vanishes at \(v\). Subtracting \(d\) times the first recovers \(d=\mu(XH_h)(v)/\mu H_h(v)\). The existing sealed isolator separates \(\mu H_h(v)\), \(51d-95\), and \(w-v\), so the divisions used here are physical. Explicitly:
\[
 d(v)=\frac{v(147v^3-732v^2+460v-56)}{4(49v^3-201v^2+122v-14)},\qquad
 V(v)=49v^4-464v^3+1048v^2-544v+56=0 .
\]
The numerator of the remaining gate after substitution is \(V(v)(49v^3-201v^2+122v-14)\); the second factor is \(106\,\mu H_h(v)\), a unit on the literal head. The proof does not require identifying the chosen root by its position in the quartic.

The two polynomials in the actual \(w\)-port condition are
\[
 V_2=G_h/\lambda_h,\qquad
 V_1=XH_h+\lambda_h dQ_h-([X^2]H_h+\lambda_h d)V_2 .
\]
These are exactly \(X^3-\pi X^3\) and \(\pi(Xg)\) in the archived decomposition into a degree-two polynomial and a multiple of the defect, respectively. Hence the literal gate is
\(\mu[V_2(v)V_1-V_1(v)V_2](w)=0\).
Substitute \(d(v)\), clear its unit denominator, and reduce the resulting quartic coefficients modulo \(V\). Its leading coefficient is a unit of \(\mathbb Q[v]/(V)\), verified by exact inversion; the root \(w=v\) divides this normalized quartic exactly in that ring. The literal \(w\ne v\) therefore satisfies the remaining monic cubic. The constant coefficient is a unit in the \(v\)-algebra (exact gcd), so \(w\) is a unit of the resulting extension. The third sealed gate is already the monic cubic
\[
 z^3-(v+w+5)z^2+(vw+3(v+w))z-vw=0.
\]
Since \(v,w\) are units, \(z\) is a unit as well. These polynomial equations describe an algebra that contains all conjugate branches relevant to the certificate; they do not assert that every branch satisfies the original isolator.

## Scalar-mesh endpoint without the other two auxiliary nodes

Write \(H=1/G\) for the sealed physical time scale, \(P(x)=(x-v)(x-w)(x-z)\). The existing normalized mesh contains \(G,R,S,1-Gv,1-Gw,1-Gz\), and its monic six-clock product integrates to zero against \(1,t,t^2\). Reflect with \(x=H(1-t)\). The corresponding three lines are
\[
 \int_0^H x^j P(x)(x-H+1)(x-r)(x-s)\,dx=0,\qquad j=0,1,2,
\]
where \(r=H(1-R),s=H(1-S)\). The change of polynomial marks is invertible since \(H\ne0\). Writing \((x-r)(x-s)=x^2-\sigma x+\pi\) makes these three homogeneous linear equations in \((1,-\sigma,\pi)\). Their coefficient determinant vanishes. Set
\[
 J_j(H)=H^{-j-1}\int_0^H x^jP(x)(x-H+1)\,dx
       =\sum_{k=0}^3 P_k\left(\frac{H^k}{j+k+1}
                    -\frac{H^{k+1}}{(j+k+1)(j+k+2)}\right).
\]
The polynomial determinant \(\det[J_{j+k}(H)]_{j=0,1,2;\,k=2,1,0}\) is obtained by removing exactly the displayed row/column factor \(H^9\) from the raw matrix; no physical zero branch is discarded. Its leading coefficient is \(1/177811200\), from the three-by-three matrix with entries \(-1/[(j+k+4)(j+k+5)]\); its constant term is \(-P_0^3/2160\), from the Hilbert matrix with reversed columns. Thus it gives a monic degree-twelve equation, with a unit constant term. In particular \(H\) is a unit in the full algebra, not only at the selected real solution. The auxiliary slots \(R,S\) do not enter this tower.

## The tower is a field and has a usable scalar residue

The four monic polynomials above have degrees \(4,3,3,12\). Certify irreducibility inductively at the following primes, taking the listed simple residues of the *previous* variables:
\[
\begin{array}{c|c|c}
\text{next variable}&p&\text{previous residues}\\\hline
v&17& -\\
w&19&v=3\\
z&29&(v,w)=(1,7)\\
H&103&(v,w,z)=(43,60,49)
\end{array}
\]
The verifier checks each listed previous residue and its nonzero derivative. Successive Hensel lifts therefore embed the previous **field** in \(\mathbb Q_p\). The next monic polynomial has integral coefficients for that place and reduces irreducibly (checked by the finite-field Frobenius relation and its proper prime-divisor gcds). A monic factor over the previous field would yield monic, integral factors over \(\mathbb Q_p\): all roots are integral, so symmetric functions of any factor's roots are integral. The same positive-degree monic factorization would survive reduction, a contradiction. This proves irreducibility over the previous field, irrespective of where the chosen real embedding sits. The actual real head evaluations give an embedding of this same field by the literal equations.

Prime 1019 has a complete simple residue \((v,w,z,H)=(600,933,873,734)\) with derivative values \(707,308,360,190\) respectively. This supplies another embedding by successive Hensel and an evaluation of integral quantities in the field's localization. The actual moment determinant reduces to 274 at it. To compute the moments, use
\[
 m_j=H^{j-3}\int_0^1 t^j(Ht-H+v)(Ht-H+w)(Ht-H+z)\,dt .
\]
This is exactly the earlier protected mesh normalization, and the model matrix uses the same five rows as the tracked numerical provider. In particular its inverse and the three fixed terminal model coefficient lists are integral at this place. Polynomial leading coefficients that separate here have their characteristic-zero degrees; if one polynomial has a unit leading coefficient and both polynomials have integral coefficients, then the degree of their characteristic-zero gcd is bounded by the degree of the residue gcd. Indeed a monic common factor and the cofactors are integral, by integrality of roots of the unit-leading polynomial and monic division, and they retain the factor's degree on reduction.

Run `python -B sdirk16-sealed-head-field-check.py` in this directory. The sibling-relative verifier uses the sealed hashes and old root isolator to check the physical front division guards, exact rational arithmetic for the reduced cubic, and exact finite-field arithmetic for these irreducibility and residue assertions. The earlier independent rank-432 all-residue unit proof is not needed by this smaller field checker.
