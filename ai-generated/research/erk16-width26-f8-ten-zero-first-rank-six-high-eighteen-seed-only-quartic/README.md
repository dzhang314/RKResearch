# Three causal primitives exclude the remaining lower-capacity quartic hull

Consider the real strictly explicit original 26-stage ordinary order-sixteen chart with \(f_8=10\), zero first reverse seed, actual \(\dim L_6=6\), at least fifteen numerical quadratic-seed labels on eighteen physical seed sites, and seed-supported \(P=E_8^\perp\). This excludes the **lower** capacity \(q=h-4=2\) remaining in the [eighteen-site hull reduction](../erk16-width26-f8-ten-zero-first-rank-six-high-eighteen-seed-only-hulls/README.md). It does not concern the localized **upper** \(q=h-3=2\) case, where the full silent-axis hypothesis is not earned.

## 1. The actual three primitive equations

Use the hull reduction to earn exactly six individually live offseed coordinates with distinct clocks, literal living offseed origin at zero and true last at one. Let \(a,b\) be the first and second nonzero live offseed clocks in their actual physical order. They are distinct from \(0,1\), since four live offseed clocks other than the endpoints precede the literal last. Let \(J\) be the monic quartic generating the uniform \(F_5\) seed trace, and \(H\) the hull of the six living offseed abscissae. The already paid moment identity is
\[
 \int_0^1 X^{i+1}(1-X)\,G(X)\,dX=0,\qquad
       G=\frac{JH}{X(X-1)},\qquad 0\le i\le5 .
\]
Here \(G\) is monic of degree eight. The same proof earns three actual primitives
\[
 \int_0^a XJ(X)\,dX=0,\qquad
 \int_0^a X^2J(X)\,dX=0,\qquad
 \int_0^b X(X-a)J(X)\,dX=0 .
\]
For clarity, each input has degree at most six and a uniform realization in \(F_6\), by the actual clock mark of \(J\mathbb R[X]_{\le1}\) in \(F_5\). Its \(A\)-advance is in \(F_7\), zero on the individually live offseed rows because \(\mathbf b\odot F_7\subset P\). The true \(F_5\) kernel contains both individually silent offseed axes, so their \(A\)-advances also vanish there. This subtracts every possible silent input, leaving zero seed contribution. At the first receiver all earlier living offseed inputs have clock zero; at the second the preceding living clocks are zero and \(a\). The displayed factors mask precisely those inputs. Thus the degree-six forward discrepancy in \(F_7\) gives the three equations without any sign or numerical-order assumption on \(a,b\).

## 2. Linearize the remaining moment system

Put \(T=X/a\) and \(z=b/a\). In particular \(a\ne0\), and \(z\ne0,1\). The first two primitives imply
\[
 \widehat J(T)\coloneqq \frac{J(aT)}{a^4}
   =T^4+uT^3+vT^2-\left[\frac65(u+v)+\frac87\right]T
                  +\frac25u+\frac3{10}v+\frac37 .
\]
This follows by solving the two linear equations \(\int_0^1T\widehat J=0\) and \(\int_0^1T^2\widehat J=0\) for the linear and constant coefficients. The third primitive now reduces to
\[
 (70z^2+56z-84)u+(84z-63)v+60z^3+50z^2+40z-90=0 .
\]
Indeed the normalized primitive of \(T(T-1)\widehat J\) from \(0\) to \(z\) is \(z^2(z-1)^2/420\) times this expression. Dividing out the factor is paid by the distinct physical clocks.

There are two cases. If \(z\ne3/4\), eliminate \(v\) using the displayed equation and multiply \(\widehat J\) by \(84z-63\); call the resulting polynomial \(\widehat L\). Its coefficients are affine in \(u\). If \(z=3/4\), the equation instead gives \(u=-5/2\); use \(\widehat L=\widehat J\), whose coefficients are affine in \(v\). Denote the remaining free coefficient by \(\lambda\) in either case.

The physical \(a,b\) are roots of \(H/[X(X-1)]\), so
\[
                       G(X)=J(X)(X-a)(X-b)S(X)
\]
with \(S\) a monic quadratic. This counts factors with multiplicity even if \(J\) shares either root. Put \(L(X)=a^6\widehat L(X/a)(X/a-1)(X/a-z)\); it equals \(J(X)(X-a)(X-b)\) multiplied by the known nonzero scalar (one in the exceptional case). Its coefficients are affine in \(\lambda\). The six moment equations give a real \(6\times3\) pencil \(M_0+\lambda M_1\) annihilating the nonzero coefficient vector \(\boldsymbol\sigma\) of \(S\); entry \((i,j)\) is
\[
                 \int_0^1 X^{i+j+1}(1-X)L(X)\,dX ,
                 \qquad 0\le i\le5,\quad 0\le j\le2.
\]
Equivalently the \(6\times6\) matrix \(M=[M_0\ M_1]\) annihilates \((\boldsymbol\sigma,\lambda\boldsymbol\sigma)\).

In particular \(\det M=0\). For any selected five rows \(I\), let \(\mathbf w_I\) be their signed \(5\times5\) cofactor vector, with coordinates numbered \(0,\ldots,5\). If those rows have rank below five this vector is zero. Otherwise their kernel is a line and \(\mathbf w_I\) is a scalar multiple of the true \((\boldsymbol\sigma,\lambda\boldsymbol\sigma)\). Thus in every case the three polynomial expressions
\[
                   (w_I)_i(w_I)_{j+3}-(w_I)_j(w_I)_{i+3},
                        \qquad 0\le i<j\le2
\]
vanish. There is no assumption of full original rank or a nonzero chosen cofactor.

## 3. Exact rational elimination

The attached calculation forms \(M\) by integrating monomials as \(1/[(k+2)(k+3)]\), for \(X^{k+1}(1-X)\). It applies fraction-free elimination to the determinant and to the signed cofactors for the two row sets \((0,1,2,3,4)\) and \((0,1,2,3,5)\). It checks exact division at each step. It also carries out the following two rational polynomial checks.

* If \(z=3/4\), the determinant has degree \(27\) in \(a\). Its gcd with the six cofactor expressions is \(a^9\), impossible for the true \(a\ne0\).
* If \(z\ne3/4\), divide \(\det M\) by \(a^9(4z-3)^3\), an exact division by factors nonzero at a putative tableau. Its reduced bidegree in \((a,z)\) is \((18,15)\). From each cofactor expression divide out only powers of \(a,4z-3\), again nonzero on this branch. The six resulting polynomials have bidegree \((40,25)\). Their six resultants in \(z\) against the reduced determinant have exact degrees \((914,920,926,914,920,926)\) in \(a\), and common monic gcd \(a^{124}\). If the reduced determinant and a tested cofactor expression share the true finite \(z\) at a specialization of \(a\), the defining Sylvester determinant vanishes, whether or not a leading coefficient degenerates. Thus no division by a projected leading coefficient or implicit assumption about a fixed specialized degree enters the obstruction. The common gcd contradicts \(a\ne0\).

Every symbolic step is over \(\mathbb Q\); there is no numerical or modular transfer. This closes exactly the lower-capacity quartic residue. The lower \(q=1\) quintic and the upper localized \(q=2\) case with \(f_3=2\) remain separate. No end-to-end Lean or unconditional stage bound is asserted.
