# Complete proper affine cubic-contact exclusion

**Scope.** In the original real strict width-19 protected
[proper affine pole with nonzero origin](../erk12-nineteen-aligned-five-seven-five-head-solitary-affine-pole-contact/README.md),
keep both original physical raw axes, the seven distinct through-ten
active labels, and the actual protected flags of the
[zero-tap proof](../erk12-nineteen-aligned-five-seven-five-head-solitary-affine-proper-tap-zero/README.md).
This excludes the remaining case where the numerator \(N\) has degree four
and the late contact \(E_3\) has degree three with nonzero calibration.
Together with the [origin-factor](../erk12-nineteen-aligned-five-seven-five-head-solitary-affine-pole-origin/README.md),
[numerator-drop](../erk12-nineteen-aligned-five-seven-five-head-solitary-affine-proper-degree-drop/README.md),
[quadratic-contact](../erk12-nineteen-aligned-five-seven-five-head-solitary-affine-proper-residual-quadratic/README.md),
and [vanishing-calibration](../erk12-nineteen-aligned-five-seven-five-head-solitary-affine-proper-zero-calibration/README.md)
exits this excludes **all proper poles for affine \(T\)** in the specified
solitary five-head chart. Regular living misses, noncoprime regular charts,
constant coupling unless separately transferred, and other width-19 flags
are not claimed. No unrestricted stage bound changes.

## 1. A two-parameter model, with both actual eighth/ninth reads

Use the active \(g=\gamma H/R\), with \(H\) the fixed monic
omitted quartic \(D/[132(X-\xi)]\), \(H(0)\ne0\),
\(\gcd(H,R)=1\), \(R=X-\eta=X+h-p,\ h=R(p)\).
Let \(p=2t\), \(t\ne0\), \(U_*=t^3\), \(H_t=H(t)\), \(H_p=H(p)\),
and the numerical \(\gamma=(h-t)/H_t\ne0\).
The first seven distinct actual active clocks are \(t,p,x,y,z,w,c_{10}\).
All their \(H,R,\omega=\gamma H/R^2\) reads are nonzero.
The original silent raw axes are 2 and the quiet physical 4/5
peer \(j\), at \(c_j=p\); the raw clock \(c_2\) is unrestricted.

Write \(f_{\rm cub}=X^2(p-X)/t^3\),
\(D_3=(X-t)(X-x)(X-y)\), \(Q_2=(X-z)(X-w)\).
The true early fits and the preceding exclusions give
\(N=\gamma H-R f_{\rm cub}=nD_3(X-\rho)\), \(n\ne0\).
Here \(\rho\) may repeat \(t,x,y\), but \(\rho\ne p\) and
\(\rho\ne z,w\): the latter noncoincidences are exactly the true
\(Q_8,Q_9\ne0\) from the actual row-ten commutator refinement in
the quadratic-contact proof.
Let \(a=p-\rho\ne0\) and \(C_*=tH_p-h(H_p+tH'(p))\ne0\).
With
\[
\begin{gathered}
 \lambda=a tH_p h+(a C_*+h tH_p)(X-p),\qquad
 R_+=3X^2-15tX+20t^2,\\
 E_3=\frac{4t^3H\lambda-tH_p^2 R X R_+(X-\rho)}{(X-p)^2}
               =\ell Q_2(X-\kappa),\qquad \ell\ne0 ,
\end{gathered}
\]
the prior shape proof gives
\[
\begin{split}
 S &=1000t^4+360H_3t^3+120H_2t^2+36H_1t+9H_0\ne0,\\
 T_* &=2400t^4+800H_3t^3+240H_2t^2+60H_1t+9H_0,\qquad
 k=tT_*,\qquad \kappa=k/S .
\end{split}
\]
Here \(T_*\) is a scalar expression unrelated to the affine weight
coupling \(T\). We allow \(\kappa=p,0\), or a repeat of a root of \(Q_2\).
For later use set \(M_*=3T_*^2-15T_*S+20S^2>0\);
the strict inequality uses \(S\ne0\) and the negative discriminant
of \(3X^2-15X+20\). Also \(H(\kappa)\ne0\), as proved in the
vanishing-calibration packet: if a positive fixed root of \(H\)
were \(\kappa\), the equation \(E_3(\kappa)=0\) would force
\(\rho=\kappa\), whereas \(N(\kappa)=-R(\kappa) f_{\rm cub}(\kappa)\ne0\).
The last guards use \(H_p\ne0\), \(R\) coprime to \(H\), and
the positive fixed roots.

Use the exact cubic polynomials
\[
 G=\frac{4U_* hH-H_p R X R_+}{X-p},\qquad
 J_G=\frac{H_pG+4t^2 H C_*}{X-p}.
\]
Both divisions are exact, including \(G(p)=-4t^2 C_*\).
The identity \(E_3/(tH_p)=G+(a/H_p)J_G\) and the nonzero
\(J_G(\kappa)\) proved in the vanishing-calibration packet give
\[
 B=\operatorname{Hom}_3(J_G;k,S),\quad
 Z=-\operatorname{Hom}_3(G;k,S),\quad
 a=H_pZ/B,\quad d=pB-H_p Z,\quad \rho=d/B .
\]
The homogeneous notation means
\(\operatorname{Hom}_m(A;\alpha,\beta)=\sum_{i=0}^m
 [X^i]A\,\alpha^i\beta^{m-i}\).
In particular \(B\ne0\). The coefficient formulas and proofs of the
linear calibration do not divide by \(\kappa-p\) at a candidate.

## 2. Three genuine polynomial conditions in \((t,h)\)

First define
\[
  D^\flat=U_*(h-t)H-RH_t X^2(p-X)=U_*H_t N,\quad
  \sigma=[X^4]D^\flat,\quad D_{\rm tail}=D^\flat/(X-t).
\]
Its linear division is an identity at all parameter values; the actual
\(\sigma\ne0\). Thus
\(F_0=\operatorname{Hom}_3(D_{\rm tail};d,B)=0\).
This remains true if \(\rho=t\) is repeated.
On this relation the synthetic polynomial
\(D_3^\sharp=(X-t)B^2 D_{\rm tail}/(X-\rho)\) is defined by its
polynomial quotient coefficients and equals \(B^2\sigma D_3\).

There is a polynomial quadratic \(q\) with
\[
                      (SX-k)q=BG+ZJ_G .
\]
For example, from the coefficients \(g_i,j_i\) of the cubics, its
\(X^{i-1-m}\)-contribution for \(i>j,\ 0\le m<i-j\) is
\((g_i j_j-g_j j_i)\,k^{j+m}S^{2-j-m}\).
The largest exponent \(j+m\) is two. The replay checks the identity.
Hence \(q=(B\ell/(S tH_p))Q_2\); its coefficient \(q_2\ne0\)
and \(q(\rho)\ne0\).
Put \(\lambda_B=B\lambda\) in polynomial form, and let
\[
 K^\sharp=\mathcal J[X(X-p)D_3^\sharp],\qquad
 k_4^\sharp=K^\sharp/X^2,\qquad \mathcal J=\int_0^X .
\]
The genuine independent six-site primitive of the quadratic-contact
packet says
\[
 F_1=\det[(X-p)^2q,\ X(X-p)^2q,\ k_4^\sharp\lambda_B
                                                  \bmod XR_+]=0.
\]
It uses the original grade-five scalar profile \(X(X-p)D_3(c)\)
corrected at literal raw 2 by \(e_2=d_{\rm pure}/(d_{\rm pure})_2\);
the \(X-p\) factor separately clears the raw \(p\)-peer.
The grade-six primitive is zero through physical 9 using
\(A_{9,8}=0\). This identity does not require the first honest
\(\xi\)-row to be eighth, ninth, or supported through ten.

The third condition is the [paid seventh-site rank contact](../erk12-nineteen-aligned-five-seven-five-head-solitary-affine-proper-through-tenth-contact/README.md),
using the **unconditional** nonzero \(Q_8,Q_9\) above.
For its line \(\ell_{\rm in}\) we interpolate
\(X R/[n(X-\rho)]\) at the real actual \(z,w\).
Use \(q_h=\operatorname{Hom}_2(q;d,B)\ne0,\ r_B=hB-H_pZ\),
and write \(q=q_0+q_1X+q_2X^2\). Then
\[
 b(X)=r_B q_0+(q_1d+q_0 B-q_2 d(h-p))X,\qquad
 q_h X R-(BX-d)b=d\,r_B q .
\]
In particular \(\ell_{\rm in}=B b/(n q_h)\);
this division uses the actual noncoincidences \(\rho\ne z,w\).
The extra constant scale \(\sigma=U_*H_t n\) is nonzero.
With \(H_5=\mathcal J[(X-p)f_{\rm cub}],\ K_*=\mathcal JH_5\),
use the exact numerator
\[
   A^\sharp=q_h K^\sharp+B^3 H_t b\,(U_*H_5).
\]
This is \(B^2\sigma q_h(\mathcal J[X(X-p)D_3]+\ell_{\rm in}H_5)\).
The seventh-site condition is exactly
\[
       F_2=\det[A^\sharp,\ XA^\sharp,\ U_*K_*,\ X U_*K_* \bmod H]=0 .
\]
The marked grade-five input there is zero on all original first nine
physical rows, both raw axes included, after fitting the two nonzero
\(Q\)-reads. Its genuine grade-six advance and the separate
\(A^2Q+K_*(c)\) earn both fits through original row 10.
Nothing here imposes a speculative eighth-site fit or
assumes the scalar conditions suffice for a tableau.

## 3. Exact projection and its complete factor ledger

The exact source has the ordered bidegrees \((t,h)\)
\((73,4),(131,9),(244,14)\) for \(F_0,F_1,F_2\), in both fields:
\(\mathbb Q\) at \(\xi=1/2\) and \(\mathbb Q[\xi]\) at the
irreducible \(D_4/66\) of the other four embeddings.
The latter irreducibility follows from
\(8D_4((Z+1)/2)=33Z^4-30Z^2+5\), Eisenstein at 5.
The replay verifies exact divisions, by multiplying back, of
\[
 F_0/(t^6 H_p M_*^3),\qquad
 F_1/(t^{16}H_p^4 M_*^5),\qquad
 F_2/(t^{22}H_p^2 M_*^{10})
\]
into \(f,o,g\) of bidegrees \((39,4),(59,9),(134,14)\).
Every displayed factor is a true nonzero at any real candidate:
\(t\) is the original nonzero stage-three abscissa,
\(H_p\) the nonzero active actual \(p\)-read, and \(M_*\)
the strictly positive remainder scale from §1.

Both full padded \(h\)-resultants
\(P=\operatorname{Res}_h(f,o),\ Q=\operatorname{Res}_h(f,g)\)
therefore vanish at any candidate \(t\), even if an \(h\)-leader
drops there (evaluation at the actual \(h\) gives a left kernel).
For construction use the multiplication determinant of the
scaled second input in a free monic rank-four root algebra:
with \(u=[h^4]f\) and variable \(w=uh\), the norm of the homogeneous
degree-\(m\) second input equals \(u^{3m}\operatorname{Res}_h\).
This is the usual product over algebraic roots over the fraction
field, allowing multiplicities; the replay verifies the exact
division by \(u^{3m}\). **No actual \(h\)-leader nonzero assumption**
is used, since the resulting exact polynomial is the padded
resultant before specializing \(t\).

The two resultants have exact degrees \(539,990\).
Let \(B_0=B/(t^2M_*)\), \(Z_0=Z/(t^2M_*)\), with exact
verified polynomial divisions by the same nonzero scales.
Use the determinants of their coefficients as affine
polynomials in \(h\), namely
\[
 A_{16}=\operatorname{Res}_h(B_0,Z_0)/H_p,\qquad
 A_{15}=\operatorname{Res}_h(B_0,\sigma),\qquad
 A_{12}=[\,2t B_0(t,t)-H_p Z_0(t,t)\,]/t .
\]
Here each affine resultant is computed in its padded \(1,1\)
form. The subscripts are exact degrees in both fields.
The common factor
\[
                  t^{22} H_p^{25} H_t\, A_{16}^{15} A_{15}^3 A_{12}
\]
of degree 423 divides both \(P,Q\) by exact multiplication-checked
division. At the two mod-709 places \(\xi=355,598\), the
resulting pair preserves source degrees \(116,567\) and is
coprime by a checked Bézout identity (one quotient split). The ordered
leading residues are \(419,610\) and \(501,46\), respectively.
Indeed all coefficients in the reduced power bases are checked
to have reduction-unit denominators. The full-degree Sylvester
determinants are therefore nonzero in the respective source fields.
This does **not** simply discard the three extra factor loci:
a candidate is now forced onto one of them because the other
divisors \(t,H_p,H_t\) are genuine nonzero active guards.
We split \(A_{16}=A_4 H_\kappa^\flat\) by exact division,
where \(H_\kappa^\flat=\operatorname{Hom}_4(H;k,S)/M_*\) has
degree twelve and is nonzero at a candidate by \(S\ne0\),
\(H(\kappa)\ne0\) and \(M_*>0\). Thus precisely the necessary
finite coverage \(A_4(t)A_{15}(t)A_{12}(t)=0\) is left.
Neither a prime-specific projected gcd nor an individual
zero of one affine denominator is used to delete a whole fibre.

## 4. All exact original \(t\) fibres, not a modular search

Treat the three monic finite algebras \(K[t]/\widehat A_d(t)\),
\(d=4,15,12\), where the hats denote monic normalizations.
For each of the three original \(h\)-equations \(f,o,g\), the
replay checks a full exact coefficient pseudo-division identity
\(u^r F=L\,Q_F\) in the corresponding monic \(t\) algebra:
for the literal linear divisor \(L=u h+v\),
the coefficient formula is
\(\sum_{j=0}^{r-1-i} F_{i+j+1}(-v)^j u^{r-1-j}\)
for \([h^i]Q_F\), where \(\deg_h F=r\).
There is **zero** remainder in the original algebra, checked
coefficient by coefficient on every division. The divisors are:

| Monic \(t\) algebra | Linear divisor \(L\) | Exact divisions of each input | Actual nonzero guard |
|---|---|---:|---|
| \(\widehat A_4\) | \(B_0\) | 3 | \(J_G(\kappa)\ne0,\ S\ne0\), and \(B_0=B/(t^2M_*)\) |
| \(\widehat A_{15}\) | \(B_0\) | 1 | same actual linear-recovery guard |
| \(\widehat A_{12}\) | \(h-t\) | 1 | \(h-t=\gamma H_t\ne0\) |

Hence at an actual \(t,h\) in any such fibre the three resulting
quotients still vanish, without requiring that \(h\) itself be
integral at, or reduce modulo, the test prime.
Test the quotient from \(f\) against the **sum** of the quotients
from \(o,g\); the bounded \(h\) degrees are \(1,11\) in the first
fibre and \(3,13\) in the other two. These bounds follow from
the exact divisions just recorded.

In the six residue algebras at \(\xi=355,598\) modulo 709,
both leaders of each pair are units and their Bézout identity
is one in the **full** residue algebra. For reproducibility,
the replay factors the six monic \(t\)-moduli over \(\mathbb F_{709}\)
as degrees \((1,3),(15),(2,2,3,5)\) at the midpoint and
\((1,1,2),(6,9),(1,4,7)\) at the quartic place; it verifies every
factor and the full product. It computes the local field
identities and then combines them into the explicit algebra
identities checked by Lean. Thus the full padded-in-\(h\)
Sylvester resultant is a unit in each residue algebra.
The determinant of multiplication by that resultant in the
original monic \(t\) algebra reduces to a nonzero determinant.
Therefore it is a unit in the original finite algebra, whether
or not the \(t\)-modulus is irreducible there. Evaluation at an
actual real \(t\) in that fibre preserves the unit, whereas an
actual common root \(h\) would force its evaluation to zero.
This contradicts all three possibilities, including all real
embeddings of every candidate \(t\) and of the omitted node.

Run python -B replay.py mid and python -B replay.py quartic
with python-flint and the public sibling exact_poly.py.
The script emit_lean.py regenerates ProperCubicContactGates.lean.
The latter checks the prime and places, both original residual
degree pairs' leading units and coefficientwise modular quotient
and Bézout tests, and the six full residue-algebra Bézout
identities. The packing check uses a proved coefficient no-carry bound
for one-variable products and a separate no-overlap stride and carry
bound for the two-variable integer certificates. All four stock versions
4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1 pass. The source characteristic-zero projections,
pseudo-divisions and degree guards are rechecked in Python.
The original tableau and grade reasoning above are written proofs.
