# Sharp quadratic approximation rate in the five-stage exact-H class

Let \(A\) be a real strictly lower-triangular \(5\times5\) matrix, with weights \(\mathbf b\). Measure its violation of order five by
\[
 M\coloneqq\max(1,\max_{i>j}|a_{ij}|,\max_i|b_i|),\qquad
 \delta\coloneqq\max_{|t|\le5}|t!\,\mathbf b^{\mathsf T}\!\boldsymbol\Phi_t(A)-1| .
 \tag{1}
\]
The exact-H class consists of tableaux satisfying the eight order conditions through order four and the four order-five conditions whose rooted tree has exactly one child at its root. All twelve identities are exact throughout the constructions and obstructions below. We do not assume exactness of the other five conditions.

**Theorem.** There is a constant \(k>0\) such that every member of the exact-H class satisfies
\[
 \delta M^2\ge k .
 \tag{2}
\]
Conversely, an explicit algebraic family in this class satisfies
\[
 M\longrightarrow\infty,\qquad
 \delta M^2\longrightarrow
 \frac7{96}+\frac{17\sqrt6}{576}=0.145210634769642\ldots .
 \tag{3}
\]
Thus the optimal residual under a coefficient cap \(M\) is \(\Theta(M^{-2})\) in this class. The exponent is sharp, but the optimal leading constant is not determined here. The lower bound includes degenerate and unbounded abscissae, not merely generic rational parametrizations.

In the unrestricted real five-stage class, (3) also proves attainability with rate \(M^{-2}\). The previous universal lower bound \(\delta M^4\ge 1/40{,}000{,}000\) gives a current interval \([2,4]\) for the unrestricted approximation exponent. A matching lower bound with only the eight order-four identities exact, or with no exact conditions imposed, is not established by this packet.

## 1. Necessary identities for every exact-H tableau

We first extract identities that hold for **every** member of the class, with no distinctness or boundedness assumptions on the abscissae. They reduce the remaining order-five question to a few stage coordinates.

Write
\[
 \mathbf c\coloneqq A\mathbf1,\quad C\coloneqq\operatorname{diag}(\mathbf c),\quad
 \mathbf d\coloneqq A\mathbf c,\quad
 \boldsymbol\ell^{\mathsf T}\coloneqq\mathbf b^{\mathsf T}\!A,
 \quad u\coloneqq c_2,\quad v\coloneqq c_3,\quad
 w\coloneqq c_5,\quad B\coloneqq b_5a_{54},\quad z\coloneqq a_{43}.
 \tag{4}
\]
Throughout, a vector power denotes an entrywise power. Put
\[
 D\coloneqq d_3=a_{32}u,\qquad E\coloneqq d_4,\qquad F\coloneqq d_5.
 \tag{5}
\]
The exact conditions are
\[
\begin{array}{c|c}
 \text{elementary weight}&\text{value}\\\hline
 \mathbf b^\mathsf T\mathbf1&1\\
 \mathbf b^\mathsf T\mathbf c^k\ (k=1,2,3)&1/(k+1)\\
 \mathbf b^\mathsf T\mathbf d&1/6\\
 \mathbf b^\mathsf T\!C\mathbf d&1/8\\
 \boldsymbol\ell^\mathsf T\mathbf c^2&1/12\\
 \boldsymbol\ell^\mathsf T\mathbf d&1/24\\\hline
 \boldsymbol\ell^\mathsf T\mathbf c^3&1/20\\
 \boldsymbol\ell^\mathsf T\!C\mathbf d&1/40\\
 \boldsymbol\ell^\mathsf T\!A\mathbf c^2&1/60\\
 \boldsymbol\ell^\mathsf T\!A\mathbf d&1/120
\end{array}
\tag{6}
\]
The last identity is \(BzD=1/120\), since the chain visits all five stages. In particular \(u,D,z,B,b_5\) are nonzero.

**The fourth abscissa is one.** The vectors \(\mathbf c^2-u\mathbf c\) and \(\mathbf d\) are supported on coordinates \(3,4,5\). The two rows \(\boldsymbol\ell^{\mathsf T}\) and \(\boldsymbol\ell^{\mathsf T}\!C\) ignore coordinate 5, and their matrix of evaluations on these vectors is
\[
 \begin{pmatrix}
 1/12-u/6&1/24\\
 1/20-u/12&1/40
 \end{pmatrix},
 \qquad \det=-u/1440\ne0.
\]
Thus \(\mathbf c,\mathbf c^2,\mathbf d,\mathbf e_5\) form a basis of the subspace of vectors with first coordinate zero: the second coordinate of \(\mathbf c\) is \(u\ne0\). By (6) the row \(\mathbf b^{\mathsf T}\!A(I-C)-2\mathbf b^{\mathsf T}\!A^2\) annihilates all four basis vectors. Its fourth component is \(B(1-c_4)\), hence \(c_4=1\).

**Relations among the stage coordinates.** Subtract the two exact evaluations \(\boldsymbol\ell^{\mathsf T}\mathbf d=1/24\) and \(\boldsymbol\ell^{\mathsf T}\!C\mathbf d=1/40\). Since \(\ell_4=B\), this gives
\[
 (1-v)\ell_3D=1/60,\qquad
 BE=\frac{3-5v}{120(1-v)}.
 \tag{7}
\]
In particular \(v\ne1\). The identity \(\boldsymbol\ell^{\mathsf T}\!A\mathbf c^2=u/24+Bzv(v-u)=1/60\), together with \(BzD=1/120\), gives
\[
 (2-5u)D=v(v-u).
 \tag{8}
\]
Consequently the vector
\[
 \mathbf P\coloneqq\mathbf c^2-u\mathbf c-(2-5u)\mathbf d,\qquad
 J\coloneqq P_4=1-u-(2-5u)E
 \tag{9}
\]
is supported on coordinates 4 and 5. Its extension satisfies \(A\mathbf P=a_{54}J\mathbf e_5\). Pairing this equation with \(\mathbf b^{\mathsf T}\) and using (6) gives \(BJ=u/24\). The same order conditions give
\[
 \mathbf b^{\mathsf T}\mathbf P=u/3,\qquad
 \mathbf b^{\mathsf T}\!C\mathbf P=7u/24.
\]
Since \((C-wI)\mathbf P=(1-w)J\mathbf e_4\), it follows that
\[
 b_4(1-w)=B(7-8w).
 \tag{10}
\]
We have \(w\ne1\), because otherwise (10) would force \(B=0\).

Finally, evaluating the polynomial \(x(x-u)(x-v)\) at the abscissae and pairing with \(\boldsymbol\ell^{\mathsf T}\) gives
\[
 Z\coloneqq10uv-5u-5v+3=60B(1-u)(1-v).
 \tag{11}
\]
The two relations that will control the sizes of the coefficients are (10), forcing \(B\) small when \(w\) is close to one, and the chain identity \(BzD=1/120\), which prevents both \(z,D\) from being small.

## 2. Four remaining order-five residuals are explicit

For any exact-H tableau, define
\[
 L\coloneqq50uv-20u-20v+9.
 \tag{12}
\]
The four residuals
\[
\begin{aligned}
 5\mathbf b^T\mathbf c^4-1&=-(w-1)L/12,\\
 10\mathbf b^T\!C^2\mathbf d-1&=(20v-9)(w-1)/12,\\
 15\mathbf b^T\!CA\mathbf c^2-1&=(10u-3)(w-1)/4,\\
 30\mathbf b^T\!CA\mathbf d-1&=-3(w-1)/4
\end{aligned}
\tag{13}
\]
follow from (7)–(11) by support considerations, detailed below. The last remaining residual is
\[
 Q\coloneqq20\mathbf b^T\mathbf d^2-1=20(b_3D^2+b_4E^2+b_5F^2)-1 .
 \tag{14}
\]
In particular \(|w-1|\le4\delta/3\), unconditionally inside this class.

For the last line in (13), use the support of \(A\mathbf d\) and (10):
\[
 \mathbf b^T\!CA\mathbf d
 =w/24+(1-w)b_4zD=(7-3w)/120 .
\]
For the third, apply \(\mathbf b^T\!C\) to \(A\mathbf P=a_{54}J\mathbf e_5\):
\[
 \mathbf b^T\!CA\mathbf c^2
 =u/8+(2-5u)\mathbf b^T\!CA\mathbf d+wu/24.
\]
For the second, note that \((C-vI)(C-wI)\mathbf d\) is supported only in coordinate 4. Hence
\[
 \mathbf b^T\!C^2\mathbf d=(v+w)/8-vw/6
              +(7-8w)(3-5v)/120.
\]
For the first, \(C^2\mathbf P=(1+w)C\mathbf P-w\mathbf P\), so
\[
 \mathbf b^T\mathbf c^4
 =u/4+(2-5u)\mathbf b^T\!C^2\mathbf d+u(7-w)/24.
\]
These four evaluations yield (13) on substitution.

One more consequence of (7) and (10) is useful when checking repeated clocks:
\[
 b_3(v-w)D=\frac18-\frac w6-b_4(1-w)E
          =\frac{10vw-10v-2w+3}{60(v-1)} .
 \tag{15}
\]
If \(v=w\), it follows that \(10v^2-12v+3=0\).

## 3. Rational coordinates where the abscissae are generic

We now give a parametrization for the generic part of the exact-H class. Its purpose is twofold: to provide an approaching family with a quadratic rate, and to evaluate \(Q\) precisely in the limiting cases needed for the lower bound. We do **not** use genericity to exclude a degenerate tableau.

Assume \(0,u,v,1,w\) are pairwise distinct and \(u\ne2/5\). Let
\[
 S\coloneqq Z+(w-1)L .
 \tag{16}
\]
Then (7)–(11) and \(BzD=1/120\) force
\[
\begin{gathered}
 D=\frac{v(v-u)}{2-5u},\quad B=\frac{Z}{60(1-u)(1-v)},\\
 z=\frac1{120BD},\quad E=\frac{3-5v}{120(1-v)B},\\
 a_{32}=D/u,\quad a_{42}=(E-zv)/u .
\end{gathered}
\tag{17}
\]
Equation (15), (10), and the evaluation of \(x(x-u)(x-v)\) with \(\mathbf b^{\mathsf T}\) determine \(b_3,b_4,b_5\):
\[
\begin{aligned}
 b_3&=\frac{(5u-2)(10vw-10v-2w+3)}
                 {60v(u-v)(v-1)(v-w)},\\
 b_4&=\frac{(8w-7)B}{w-1},\\
 b_5&=-\frac S{60w(u-w)(v-w)(w-1)},\\
 b_2&=(1/2-b_3v-b_4-b_5w)/u,\\
 b_1&=1-b_2-b_3-b_4-b_5 .
\end{aligned}
\tag{18}
\]
Here \(Z,S\ne0\) since \(B,b_5\ne0\). The remaining tableau entries are forced by the evaluations of \(\boldsymbol\ell^{\mathsf T}\) and the stage sums:
\[
\begin{gathered}
 \ell_3=1/[60(1-v)D],\qquad \ell_2=(1/6-\ell_3v-B)/u,\\
 a_{54}=B/b_5,\quad a_{53}=(\ell_3-b_4z)/b_5,\\
 a_{52}=(\ell_2-b_3a_{32}-b_4a_{42})/b_5,\\
 a_{21}=u,\quad a_{31}=v-a_{32},\\
 a_{41}=1-a_{42}-z,\quad a_{51}=w-a_{52}-a_{53}-a_{54}.
\end{gathered}
\tag{19}
\]
Conversely whenever the denominators in (17)–(19) are nonzero, these entries give an exact-H tableau. This is checked by direct rational identities in the accompanying script, with all twelve conditions verified separately.

The moment \(\mathbf b^T\mathbf d=1/6\) now gives
\[
 F=\frac{w(u-w)(20vw-15v-9w+6)}{2S}.
\]
Substituting into (14), the rational expression
\[
 N(u,v,w)\coloneqq12(5u-2)ZS\,Q
 \tag{20}
\]
cancels to an integer polynomial. Its degree in \(v\) is at most three, and
\[
 N(u,v,1)=-5u^2(5v-2)(40uv-15u-15v+6).
 \tag{21}
\]
Both assertions follow by expansion, reproduced exactly by `exact_H.py`. In particular, this expression is necessary for every generic exact-H tableau, since each formula above was forced.

## 4. Proof of the matching lower exponent

We prove (2) by excluding a sequence of exact-H tableaux with \(\delta M^2\to0\). By compactness of real bounded subsets in the finite-dimensional tableau space, if \(M\) had a bounded subsequence, it would limit to a genuine order-five tableau in this class. Such a tableau cannot exist even by (13) alone: \(\delta=0\) would imply \(w=1\), forbidden by (10). Thus we may take \(M\to\infty\).

Equation (13) implies \(w\to1\). For all sufficiently late terms, \(|8w-7|\ge1/2\). Equation (10) therefore gives
\[
 |B|=\frac{|b_4||w-1|}{|8w-7|}\le\frac83M\delta,\qquad
 M|B|\longrightarrow0.
\]
Since \(|z|\le M\), the chain identity forces
\[
 |D|=\frac1{120|Bz|}\ge\frac1{120M|B|}\longrightarrow\infty .
 \tag{22}
\]
We show that (22) is impossible. Pass to a subsequence in which \(u,v\) each converge in the extended real line, allowing either sign of infinity. In every case \(B\to0\).

**Both \(u,v\) bounded.** Equation (8) and \(|D|\to\infty\) force \(u\to2/5\), while (11) gives \(Z\to0\), hence \(v\to1\). At all sufficiently late terms, the generic formulas in Section 3 are valid. Indeed \(v=1\) is impossible by (7), \(u=2/5\) would force \(v=0\) or \(v=2/5\) by (8), and \(v=w\) would force \(10v^2-12v+3=0\) by (15). None of these alternatives can occur arbitrarily close to the indicated limits; the other distinctness conditions follow immediately.

Now \(N(u,v,w)\to N(2/5,1,1)=-12/5\), while \((5u-2)ZS\to0\). Equation (20) contradicts \(Q\to0\).

**Both \(|u|,|v|\to\infty\).** Divide (11) by \(uv\). Its left side tends to 10, and its right side tends to zero, a contradiction.

**\(|u|\to\infty\), \(v\) bounded.** Divide (11) by \(u\), obtaining \(v\to1/2\). But (8) now gives
\[
 D=\frac{v(v/u-1)}{2/u-5}\longrightarrow1/10,
\]
contrary to (22).

**\(u\) bounded, \(|v|\to\infty\).** Divide (11) by \(v\), obtaining \(u\to1/2\) and \(Z/v\to0\). All generic denominators and distinctness assumptions are valid eventually since \(w\to1\), \(u\to1/2\), and \(|v|\to\infty\). Since \(S/v=Z/v+(w-1)L/v\to0\), the denominator of (20) divided by \(v^2\) tends to zero.

On the other hand, (21) gives \(N(u,v,1)/v^2\to-125/4\). The degree bound \(\deg_v N\le3\) implies, uniformly for bounded \(u,w\),
\[
 |N(u,v,w)-N(u,v,1)|=O\bigl(|w-1|(1+|v|^3)\bigr).
\]
Here \(|v|\le2M\) by the third-stage row sum, and \(|w-1|M\to0\). Thus the difference divided by \(v^2\) tends to zero. The numerator of (20) divided by \(v^2\) tends to \(-125/4\ne0\), contradicting \(Q\to0\).

All possibilities lead to contradiction. Hence the infimum of \(\delta M^2\) is positive over the entire exact-H class, proving (2).

## 5. A family attaining the exponent

To achieve \(\delta=O(M^{-2})\), choose generic abscissae for which \(Z\) is small, \(w-1\) is quadratic in \(Z\), and \(Q=0\). Equations (13) then make all remaining residuals quadratic, while (17)–(19) allow the large entries to grow only reciprocally.

Fix \(\lambda>0\), and let \(\varepsilon>0\) tend to zero. Set
\[
 Z=\varepsilon,\qquad w=1+\lambda\varepsilon^2,\qquad
 u=\frac{\varepsilon+5v-3}{10v-5}.
 \tag{23}
\]
By (21),
\[
 N\left(\frac{5v-3}{10v-5},v,1\right)
 =-\frac{(5v-3)^2(5v-2)(10v^2-12v+3)}{5(2v-1)^3}.
\]
Both roots
\[
 v_0=\frac{6\mp\sqrt6}{10},\qquad
 u_0=\frac{6\pm\sqrt6}{10}
\]
are simple roots of this rational function, with denominator nonzero. The real implicit function theorem gives an analytic \(v(\varepsilon)\) near zero with \(v(0)=v_0\) for which \(N(u,v,w)=0\). Here \(u,v\) tend to distinct nonzero numbers different from \(1,2/5,1/2\), and \(S=\varepsilon+O(\varepsilon^2)\). Thus all generic denominators are nonzero for small positive \(\varepsilon\), and (20) gives \(Q=0\) exactly. For algebraic \(\lambda,\varepsilon\) the resulting tableaux have algebraic real coefficients.

We calculate the size of the tableau to obtain the constant in (3). Define the limiting quantities
\[
 D_0\coloneqq\frac{v_0(v_0-u_0)}{2-5u_0},\quad
 z_0\coloneqq\frac1{20D_0},\quad
 E_0\coloneqq\frac{3-5v_0}{20(1-v_0)},\quad
 y_0\coloneqq\frac{E_0-z_0v_0}{u_0}.
 \tag{24}
\]
Since \((1-u_0)(1-v_0)=1/10\), we have \(B/\varepsilon\to1/6\). By (17)–(19),
\[
\begin{aligned}
 \varepsilon(a_{41},a_{42},a_{43})&\longrightarrow(-y_0-z_0,y_0,z_0),\\
 \varepsilon(a_{51},a_{52},a_{53},a_{54})
     &\longrightarrow(-y_0-z_0,y_0,z_0,0),\\
 \varepsilon\mathbf b&\longrightarrow(0,0,0,1/(6\lambda),-1/(6\lambda))^{\mathsf T}.
\end{aligned}
\]
All other scaled tableau entries tend to zero. In the last identity, cancellation of the last two weights in the first moment determines the limits of the first two scaled weights. In particular
\[
 A_0\coloneqq\max(|z_0|,|y_0|,|y_0+z_0|),\quad
 \varepsilon M\longrightarrow\max(A_0,1/(6\lambda)).
\]
Equations (13) and \(L(u_0,v_0)=0\) give
\[
 C_0\coloneqq\max\left(\frac{|20v_0-9|}{12},\frac{|10u_0-3|}4,\frac34\right),
 \qquad \frac\delta{\varepsilon^2}\longrightarrow\lambda C_0 .
\]
Choosing \(\lambda=1/(6A_0)\) balances the two contributions to \(M\) and minimizes the limit of \(\delta M^2\) among these choices of \(\lambda\). For \(u_0=(6+\sqrt6)/10,v_0=(6-\sqrt6)/10\),
\[
 A_0=\frac13+\frac{\sqrt6}8,\qquad C_0=\frac{3+\sqrt6}4,
 \qquad \lambda=\frac{16-6\sqrt6}5 .
\]
Hence the limit is \(A_0C_0/6=7/96+17\sqrt6/576\), as stated in (3). The other branch gives the slightly larger constant \(1/12+5\sqrt6/192\).

For the coefficient-capped optimum, the construction works for every sufficiently small \(\varepsilon>0\), with \(\varepsilon M\) tending to a positive constant. Taking \(\varepsilon=K/M_{\rm cap}\) for a fixed sufficiently large \(K\) makes its actual coefficient size at most \(M_{\rm cap}\). Thus the upper \(\Theta\)-bound holds for all sufficiently large caps, not just a subsequence. The lower \(\Theta\)-bound is (2).

### Exact rational replay

The certificate `exact_H.py` also constructs rational tableaux on a nearby branch with \(\lambda=1/4\). It uses rational bisection on the polynomial numerator of \(N\) to approximate the branch parameter \(v\) within \(\varepsilon^6\). All twelve H identities hold exactly for these rational tableaux. Their \(Q\) need not be zero exactly, but their \(\delta\) is quadratic: taking \(\varepsilon=10^{-3},10^{-4},10^{-5},10^{-6},10^{-8}\), every rooted-tree weight through order five is evaluated in exact fractions. The product \(\delta M^2\) approaches \(0.1513747\) for this choice of \(\lambda\).

## 6. Coefficient size is not the whole conditioning story

The improved approximation rate is a statement about algebraic order residuals and the largest tableau coefficient. It does not imply an improvement in floating-point numerical accuracy. For instance, the relative coefficient perturbation sensitivity of \(2\mathbf b^T\!A\mathbf1\) to independent relative perturbations in \(A\) is
\[
 \kappa_{2,A}\coloneqq 2\sum_{i>j}|b_i a_{ij}|,
\]
and the corresponding sensitivity of \(20\mathbf b^T\mathbf d^2\) to independent relative perturbations in the weights alone is
\[
 \kappa_{Q,b}\coloneqq20\sum_i|b_i d_i^2|.
\]
These are exact worst absolute first-order residual changes per unit relative perturbation, with the respective other coefficients fixed. For perturbations of \(\mathbf b\) alone the formula is exact at finite perturbation size as well. Along the first balanced branch,
\[
 \delta\kappa_{2,A}\longrightarrow\frac7{12}+\frac{17\sqrt6}{72},
 \qquad
 \varepsilon^3\kappa_{Q,b}\longrightarrow\frac15+\frac{\sqrt6}{80}.
\]
The second limit arises because \(d_4,d_5\) have the same leading \(E_0/\varepsilon\) while \(b_4,b_5\) have opposite leading \(1/(6\lambda\varepsilon)\). The exact order moment remains bounded by cancellation, yet its worst perturbation grows cubically.

In particular, if the nominal residual is \(O(\varepsilon^2)\) and a worst-case independent relative weight error of size \(\eta\) is allowed, the grade-five moment (14) can suffer \(O(\eta\varepsilon^{-3})\) absolute residual. Balancing these two scales gives the power \(\eta^{2/5}\) along this construction. This is a perturbation-model statement, not a claim about deterministic rounding-to-nearest, not a universal ODE error estimate, and not a minimax result over other tableaux.

## Reproduction

Run `python exact_H.py`. Requires Python and SymPy. No numerical optimizer, binary-floating residual tests, large data files, or Lean build is needed. The script checks the twelve exact rational conditions, the generic and necessary residual identities, the degree and two limit obstructions, the exact algebraic constants, and all rooted-tree conditions for five rational approximation examples. The all-tableau lower bound rests on the subsequence proof above, not the finite examples.

The separate bounded-coefficients result is recorded in `../bounded-coefficients/` (source hash in `INPUTS.sha256`). All claims here are written mathematical proofs with exact symbolic/rational replay; they are not yet Lean-native.
