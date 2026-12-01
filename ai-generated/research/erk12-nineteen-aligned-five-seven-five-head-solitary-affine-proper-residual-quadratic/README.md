# Proper affine pole: a quadratic late contact is impossible

**Scope.** Keep the original real protected width-nineteen
[proper affine zero-tap](../erk12-nineteen-aligned-five-seven-five-head-solitary-affine-proper-tap-zero/README.md)
chart, with \(g=\gamma H/R\), \(R=X-\eta\), \(H\) monic of degree four,
\(H(0)\ne0\), and \(f=X^2(p-X)/t^3,\ p=2t\).
This excludes the degree-two *late contact* after cancelling its forced
double root, within the genuine leading-degree-four numerator
\(N=\gamma H-Rf\). Neither this result nor the support refinement
below excludes the surviving cubic late contact.
The [numerator degree drop](../erk12-nineteen-aligned-five-seven-five-head-solitary-affine-proper-degree-drop/README.md)
is a distinct prior chart, not an assumption that the two different
degrees drop together.

## 1. An unconditional actual tenth-row read

Independently of the degree of \(N\), in this proper chart
\(A_{9,8}=0\), \(Q=0\) through physical 7, and \(AQ=ACQ=0\)
through physical 9 by the zero-tap lemma. Here \(Q\) is its actual
corrected grade-four column with scalar model \(-(X-p)f\).
Its exact original commutator is \(A^2Q=(CA-AC)Q\),
with left side zero through physical 10 by strictness.
Put \(b_8=A_{10,8}Q_8,\ b_9=A_{10,9}Q_9\) for the actual
tap contributions, not output weights.
Then
\[
       (AQ)_{10}=b_8+b_9,\qquad
       (ACQ)_{10}=zb_8+wb_9=c_{10}(b_8+b_9).
\]
The numerical clocks \(z,w,c_{10}\) are individually distinct.
Thus if any of \(b_8,b_9,(AQ)_{10}\) is zero, both contributions
are zero. This would give \(AQ=ACQ=0\) through physical 10.
The exact seven-site positive-\(R_+\) argument in §1 of the
zero-tap proof then applies, using only these zeros, not the earlier
subcase from which it first obtained them. Explicitly, the actual
pure grade-five \(AQ+H_5(c)\) and grade-six \(ACQ+H_6(c)\)
make \(H_5/\omega=J_3\), \(R_5/\omega=J_4\) on seven sites,
with respective degrees at most three and four. Here
\(R_+=3X^2-15tX+20t^2\) and \(R_5,H_5,H_6\) are as there.
The degree-six polynomial
\(R_+J_4+(t/4)X(3X-10t)J_3\) is then identically zero.
Since \(R_+\) has no real root, it divides \(J_3\), and
\((p-X)J_3=4(D_3L^\#-R X R_+/12)/5\) implies that it divides
the nonzero real affine \(L^\#\), impossible. Consequently the
two original contributions and their sum are nonzero, and in
particular \(Q_8,Q_9\ne0\).
This makes the [seventh-site contact](../erk12-nineteen-aligned-five-seven-five-head-solitary-affine-proper-through-tenth-contact/README.md)
unconditional in the entire proper-pole chart, even if the first
honest \(\xi\) genuinely uses taps past physical 10.

## 2. True affine normalization and the late contact degree

Now assume \(\deg N=4\). In the original physical notation put
\(x,y,z,w=c_6,c_7,c_8,c_9\) and \(D_3=(X-t)(X-x)(X-y)\).
The true first three cubic matches give \(N=n D_3(X)(X-\rho)\)
with \(n\ne0\), and the fourth root \(\rho\) is real
(multiplicities allowed). The genuine early clocks
\(t,p,x,y,z,w,c_{10}\) are distinct, nonzero and all have
nonzero \(R,H,\omega=\gamma H/R^2\) reads. In particular
\(N(p)=\gamma H_p\ne0,\ a=p-\rho\ne0\), where \(H_p=H(p)\).
Set
\[
 U_*=t^3,\quad h=R(p),\quad C_p=H_p+tH'(p),\quad C_*=tH_p-hC_p,\qquad
 \lambda=\alpha+(X-p)\beta,\quad
 \alpha=a tH_p h,\quad \beta=a C_*+h tH_p .
\]
This is a nonzero scalar multiple of \(L^\#\).
Indeed \(V^\#(p)=t^3h/3\), and the true active-\(p\) read
\(M/R=-4t^2(1+h/(\gamma H_p))/3\) in either physical peer order
gives \((V^\#)'(p)=t^3/3-t^2h/3+4t^2h^2/(3\gamma H_p)\).
Using \(N'(p)=\gamma H'(p)+4h/t\), and subtracting
\(D_3'(p)/D_3(p)=N'(p)/N(p)-1/a\) times the value,
gives \(L^\#=nt^2\lambda/(3\gamma H_p^2)\).

The original compensated equation at physical 8 and 9 gives
\(V^\#(s)=R(s)s R_+(s)N(s)/(12\gamma H(s))\), \(s=z,w\).
Thus \(z,w\) annul
\[
   E=4U_* H\lambda-tH_p^2 R X R_+(X-\rho).
\]
The same calibration gives \(E(p)=E'(p)=0\) using
\(pR_+(p)=4t^3\) and \((XR_+)'(p)=-4t^2\).
Let \(E_3=E/(X-p)^2\). Its cubic leader is
\(\ell=t(4t^2\beta-3H_p^2)\).
If \(\ell=0\), then \(\beta=3H_p^2/(4t^2)\ne0\).
The whole polynomial \(E\) is nonzero:
if identically zero, the four distinct positive roots of \(H\)
would all be roots of \(R X R_+(X-\rho)\); none is a root of \(R\),
\(X\), or \(R_+\), and at most one can equal \(\rho\).
As \(z,w\) are distinct, \(E_3\) is exactly quadratic,
a nonzero multiple of \(Q_2=(X-z)(X-w)\).

The genuine six-site shape from the zero-tap proof is
\(Q_2\) proportional to \((X-p)L^\#\) modulo \(R_+\).
The scalar is nonzero since the factors are real, \(R_+\)
has no real root, and \(L^\#\ne0\).
Reducing \((X-p)^2E_3=E\) there and cancelling the nonzero
affine \(\lambda\) gives
\[
          H\quad\text{proportional to}\quad(X-p)^3
                               \pmod{R_+}.
\]
To compute with unit leading coefficient, in \(Y=X/t\) multiply
\(H(tY)\) by \(9(1-Y)/8\), the inverse of \((Y-2)^3\)
modulo \(3Y^2-15Y+20\).
The \(Y\)-coefficient is \(-S(t)/8\), so the quadratic case forces
\[
          S(t)=1000t^4+360H_3t^3+120H_2t^2+36H_1t+9H_0=0,
\]
where \(H_j=[X^j]H\). This conclusion did not compare the
numerical order of any two active clocks.

## 3. Another truly paid six-site shape

This uses the independently marked grade-five scalar input
\(\mathscr B=X(X-p)D_3\), lifted as
\(B_5=\mathscr B(c)-\mathscr B(c_2)e_2\).
It is an actual grade-five pair since \(e_2=d/d_2\) is pure
grade two. It is zero on **both** actual silent raw axes:
the other silent one \(j\in\{4,5\}\) has \(c_j=p\).
It is numerically zero through row 7; its actual \(A\)-advance
vanishes through row 8 by strictness and through 9 because
\(A_{9,8}=0\). Set \(K=J\mathscr B=X^2 k_4\), where
\(J\) is the primitive from zero. The associated pure grade-six
column shows that \(K/\omega=I_4\) at the six early active
sites with \(I_4\) of degree at most four.
Likewise \(J_3=H_5/\omega\) there from the actual \(AQ\) test.
As \(H_5=-X^3R_+/(15t^3)\), the degree-seven polynomial
\(XR_+ I_4+15t^3 k_4J_3\) equals \((X-p)D_3Q_2\)
times a real polynomial of degree at most one.
Multiply by \(p-X\) and use
\((p-X)J_3=4(D_3L^\#-R X R_+/12)/5\).
Modulo \(X R_+\) the real cubic \(D_3\) is invertible
(all its roots are real and nonzero), so
\[
 \Omega=\det\bigl((X-p)^2Q_2,\ X(X-p)^2Q_2,\ k_4 L^\#
                                          \pmod{XR_+}\bigr)=0 .
\]
This is determinant of three remainders of degrees at most two.
It uses no assumed through-ten support of the honest \(\xi\).

## 4. Singular and regular affine calibration

If \(C_*=0\), the equation \(\ell=0\) and the formula for
\(\beta\) give \(h=3H_p/(4t^3)\), and since \(H_p,t,h\ne0\)
we obtain the necessary scalar \(C_p-4t^4/3=0\).
It will be excluded on the quartic \(S=0\) below.
Otherwise put
\[
 B=4t^2 C_*,\quad Z=3H_p^2-4t^3hH_p,\quad
 a=Z/B,\quad d=pB-Z,\quad \rho=d/B .
\]
These are the exact \(\ell=0\) calibration, with \(B\ne0\).
Since \(R=X+h-p,\ \gamma=(h-t)/H(t)\), put
\[
 D^\flat=U_*(h-t)H-RH(t)X^2(p-X)=U_*H(t)N.
\]
The necessary root equation is
\(\mathrm{eq}=\operatorname{Hom}_4(D^\flat;d,B)=0\), where
\(\operatorname{Hom}_4(F;d,B)=B^4 F(d/B)\) denotes its polynomial form.
The exact synthetic quotient scaled by \(B^3\) defines
\(D_3^\flat=B^3D^\flat/(X-\rho)\) on that root equation.
It is a nonzero multiple of the actual \(D_3\)
(the leader of \(D^\flat\) is nonzero under \(\deg N=4\)).
Every coefficient of the synthetic quotient is polynomial;
for example its \(X^i\)-coefficient is
\(\sum_{j=0}^{3-i}[X^{i+j+1}]D^\flat d^j B^{3-j}\).
No division by an unverified scale occurs in the determinant.

The corresponding line \(\widetilde\lambda=4t^2B\lambda\) is
\(4t^3 ZH_p h+3H_p^2B(X-p)\).
The polynomial \(\widetilde E=H\widetilde\lambda-
H_p^2 R X R_+(BX-d)\) is \(BE/t\), and
\(q=\widetilde E/(X-p)^2\) is a true nonzero multiple of \(Q_2\).
Thus use of \(q,\widetilde\lambda\) and
\(k_4^\flat=J[X(X-p)D_3^\flat]/X^2\) in \(\Omega\) gives a second
necessary polynomial in \(h\).
The original degree bounds are \(5\) for \(\mathrm{eq}\), since
\(D^\flat,B,d\) are affine in \(h\), and \(10\) for the second
polynomial: \(q\) and \(\widetilde\lambda\) have degree at most two
in \(h\), \(D_3^\flat\) at most four, and the determinant has
two \(q\) columns and one of degree at most \(4+2\).
Modulo \(XR_+\) all divisions are by the numerical leader \(3\).
Only integrations through degree five enter this determinant.

## 5. A monic-reduction certificate in the two source fields

As in the distinct numerator-drop packet, the fixed coefficient fields
are \(K=\mathbb Q\) for \(\xi=1/2\) and \(K=\mathbb Q[\xi]\) for the
irreducible \(D_4/66\), covering all four other real embeddings.
Here \(D_4=66X^4-132X^3+84X^2-18X+1\).
Reduce at good prime \(43\), using respectively
\(\xi=22\) and \(\xi=42\). All coefficient denominators are units:
the operations above use the monic fixed factor division, numerical
divisions by factors of \(132,1000,2,3,4,5,6\), and monic polynomial
division in \(t\) by \(S/1000\). In
\(\mathbb F_{43}[t]/(S/1000)\) the low coefficients of the
two monic moduli are, respectively, \((24,35,5,1)\) and
\((31,19,15,34)\).

The exact replay produces an inverse of \(C_p-4t^4/3\) in
both residue rings. It also finds that \(\mathrm{eq},\Omega\)
attain degrees \(5,10\) there, each leader is a unit, and
their Bézout identity is one. Hence the full padded-in-\(h\)
Sylvester determinant of those degrees is a unit in each residue ring.
The source coefficient reductions commute with both this
determinant and the \(4\)-by-\(4\) multiplication matrix in the
monic algebra \(K[t]/(S/1000)\).
The checked residue units for the singular scalar and the regular
resultant therefore have nonzero multiplication determinants
in \(K\); they are units in that original monic algebra.
Evaluation at any actual real \(t\) with \(S(t)=0\) preserves
these units. In the regular case a common root \(h\) would make
the padded Sylvester determinant zero after this evaluation
(the linear evaluation functional supplies a left kernel), even
if a leading coefficient had dropped at that \(t\).
In the singular case the required scalar cannot vanish.
This rules out the two actual cases without assuming that a
candidate's \(h\) or any other abscissa reduces at the test prime.

Run python -B replay.py with python-flint. The Python replay constructs
the two residue systems and the unit witnesses. The portable
ProperResidualQuadratic.lean rechecks both singular-unit products,
both pairs of leader units, every coefficient of the two Bézout
identities, and the prime and places, using stock Lean 4.34.1, 4.35.0,
4.36.0 and 4.37.0-rc1. The preceding exact tableau and reduction
arguments are written proofs, not native formalization.
