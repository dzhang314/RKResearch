# Without a cubic alignment hypothesis, only finitely many numerical abscissae can occur in the resonant-Gaussian donor-first chart

**Theorem.** In the real nineteen-stage thirteen-clock minimal-donor chart, suppose both cubic-varying labels are nonfixed, the resonant one \(e=2s\) is Gaussian, and the first positive fixed stage is the minimal donor \(t\). Then the pure dirty abscissa \(f=c_2\) is the prescribed nonfixed half clock. Apart from the seven fixed abscissae, the three Gaussian sites \(e,sa,sb\), the label \(s\), and \(f\), there is just one numerical abscissa \(sx\). For fixed donor, choice of \(e\), next distinct positive fixed label and choice of the layout below, \(x\) is a root of a **nonzero** polynomial over the fixed Gaussian number field, of degree at most 1118 (946 in the second layout). This makes the entire numerical clock list finite on this branch. No claim of coefficient finiteness, existence, or complete exclusion is made.

No ordinary Gaussian cubic value is assigned in this result. A second positive fixed stage provides a further necessary evaluation beyond the two rank tests for the [aligned subchart](../erk12-late-surplus-one-adjoint-thirteen-two-fibre-primitive-exclusion/README.md).

## An additional functional from the second distinct fixed abscissa

The [donor-first chronology](../erk12-late-surplus-one-adjoint-thirteen-two-fibre-first-fixed/README.md) puts all five nonfixed clean abscissae, with both cubic classes at each changing label, in the first nine physical stages. For a column \(v\) of five numerical values let \(T_v\) be its unique polynomial of degree at most five through these values and through zero at the origin. At normalized \(z\) write \(E_zv=T_v(z)\), \(I_zv=\int_0^z T_v(w)\,dw\); \(Jv\) denotes the primitive evaluated on the five numerical labels. Let \(D\) be their diagonal matrix. The fifth-grade defects \(g=(Z-hI)(Z-2I)\mathbf v\) and \(\psi\) are fibrewise constant, vanish on fixed and dirty sites, and are independent on the five nonfixed clean sites. Their values belong to \(W=\langle g,Dg,\psi,D\psi\rangle\), as do \(Jg,J\psi\) by the chronological primitive argument. Their Gaussian means vanish. The preceding primitive proof also puts \(m=(F(sz_i))_i\) in \(W\), with \(F(v)=v(132v^5-330v^4+300v^3-120v^2+20v-1)\).

Write \(T=t/s\) and let \(Y\) be the normalized abscissa of the **first distinct positive fixed numerical label after \(t\)**. For either defect \(v=g,\psi\), its interpolant agrees at the origin and all nonfixed clean predecessors of the first \(Y\)-row. At fixed predecessors its value is zero as a defect; the only previous positive fixed numerical label is \(t\). The fixed row's dirty coefficients sum to zero, it integrates \(T_v\) exactly, and it annihilates \(v\). Therefore
\[
                      I_Y v=\eta E_T v,\qquad v=g,\psi ,
\]
where \(\eta\) is the total incoming coefficient from all prior stages at \(t\). No condition is imposed on the sign or nonvanishing of \(\eta\). Eliminate it without division: the numerical row
\[
                        \rho=(I_Yg)E_T-(E_Tg)I_Y
\]
annihilates both \(g,\psi\), even if both displayed multipliers vanish.

Form the four-by-five matrix with rows \(g^\top,(Dg)^\top,m^\top,(Jg)^\top\), and let \(\ell\) be its signed-maximal-minor column. If the matrix has rank four, then \(W=\ker\ell^\top\); if its rank is smaller, \(\ell=0\). In either case all five rows
\[
                  \ell^\top,\quad \ell^\top D,\quad
                  \ell^\top J,\quad\omega^\top,\quad\rho
\]
annihilate the two independent columns \(g,\psi\). Thus every four-by-four minor vanishes. This necessity also covers special abscissae or amplitudes making the first rank smaller.

## Two layouts with only one unknown amplitude

The ordinary Gaussian abscissae \(sa,sb\) both have nonzero \(g\)-values by the [nonzero Gaussian support theorem](../erk12-late-surplus-one-adjoint-thirteen-two-fibre-balanced-prefix/README.md). Write \(\omega_a,\omega_b\) for their nonzero Gaussian weights. The second changing abscissa cannot also be Gaussian.

* If it is distinct from \(s\), it is \(sx\). In the numerical order \((1,2,x,a,b)\), its known zero at \(x\), zero at 2, first-stage cubic at 1, and zero Gaussian mean give
\[
             g=((1-x)/4,\ 0,\ 0,\ u,\ -u\omega_a/\omega_b),\qquad u\ne0.
\]
* If the second changing abscissa is \(s\), the five clean labels are the Gaussian triple, \(s\) and an ordinary \(sx\). In the order \((a,2,1,x,b)\) rescale \(g\) by its nonzero value at \(a\). All preceding linear statements are invariant under this scaling. Then
\[
                       g=(1,\ 0,\ 0,\ u,\ -\omega_a/\omega_b).
\]
Here \(u=0\) is allowed.

In both cases the univariate amplitude \(u\) is free. Select the five four-by-four minors formed by omitting one of the five rows above and deleting the first numerical column; take first the one using the first four rows. They necessarily vanish. The first component \(g_1\) is nonzero under all stated noncollision hypotheses.

## Why the computations bound the characteristic-zero parameters

For clarity, the following degree counts apply before choosing the abscissa \(x\). Clear the scalar interpolation denominators with
\(\delta(x)=x(x-1)(x-2)(x-a)(x-b)\); the remaining fixed-constant denominators are nonzero. The four fixed-node Lagrange polynomials have numerator coefficients of degree at most five in \(x\) after multiplication by \(\delta\); for the variable-node basis polynomial this numerator is constant in \(x\). Thus \(\delta J\) has degree at most eleven (integration gives powers of the target of degree at most six). At the fixed targets \(T,Y\), \(\delta E_T,\delta I_Y\) have degree at most five. One may use \(\delta Jg\) in the first matrix, then \(\delta\ell^\top J\) and \(\delta^2\rho\) in the second. The degrees in \(x\) of the first matrix's rows are then at most \(1,2,6,12\); the five rows of the second have degrees at most \(21,22,32,0,11\). All five minors are polynomials of degree at most 86 in \(x\). These row clearings are valid on the actual chart where \(\delta\ne0\).

For the first layout \(\ell\) has degree at most three in \(u\), and is componentwise divisible by \(u\): subtract the first row from the second in its defining matrix, using \(Dg-g\) supported only at \(a,b\). Every selected minor uses at least two of the first three rows of the second matrix, so all are divisible by \(u^2\) in characteristic zero. Divide by this known nonzero factor. No such division is made in the second layout; there \(\deg_u\ell\le2\), since \(Dg-xg\) is independent of \(u\).

There is one more degree saving: for each set of four rows, its full cofactor column is proportional to \(g\) over the rational function field, or is identically zero. This is an identity in the trial parameters, since all five rows annihilate \(g\) by construction, independently of existence of a method. The fourth component of \(g\) is \(u\) and its first is nonzero and independent of \(u\). Therefore the selected minor deleting the first column has degree in \(u\) at least one lower than the trivial bound on the cofactor deleting the fourth. After the indicated saturation, the first polynomial \(f_0\) has degree at most 6 in layout one and 5 in layout two; the other four \(f_1,\dots,f_4\) have degrees at most 7 and 6 respectively.

For five choices of \(t\), three choices of \(e\), five choices of \(Y\), and **every** one of the five possible physical half clocks assigned provisionally to \(sx\), the fixed-field verifier checks all divisions at the compatible place above \(10{,}000{,}019\). In all 375 cases per layout \(f_0\) retains its full degree and the gcd of the five polynomials is 1. If any of these half clocks occurred in characteristic zero, the unit leading coefficient of \(f_0\) would make an actual root \(u\) integral at an extension of this place. Its reduction would solve all five polynomials, impossible. No unit assumption on \(u\) at that place was made in dividing by \(u^2\): the division is an exact polynomial identity used only in the layout where the actual \(u\) is nonzero in characteristic zero.

Finally fix one of those half clocks as a *witness specialization*, not as the unknown \(sx\). If \(d=\deg_u f_0\) at the specialization, choose an integer \(j\in\{0,\ldots,3d\}\) making \(f_0\) coprime at the place to \(Q=f_1+j f_2+j^2f_3+j^3f_4\); the replay exhibits such an integer. Indeed at each of at most \(d\) roots at most three \(j\)'s fail. Now use these same polynomial coefficients and this \(j\) with \(x\) left free. The Sylvester determinant in \(u\), padded to the two proved degree bounds, is nonzero at the witness place and hence not the zero polynomial in \(x\). Padding the second polynomial causes no problem since the first retains full degree. The determinant must vanish at every actual common root, including any degree-drop specialization. Its degree in \(x\) is at most \(86(6+7)=1118\) or \(86(5+6)=946\).

This excludes all half clocks for the remaining clean label and gives a finite algebraic restriction for any other value. The Gaussian triple and \(s=e/2\) also avoid every possible half clock, while the clock catalogue requires one. The sole remaining abscissa is the dirty one, proving the assertion about \(f\). The bound concerns the degree of a necessary polynomial over the fixed field; individual Butcher coefficients and even the cubic amplitude at exceptional roots have not been shown finite.

Run the shared verifier and the exact Python replay using SymPy and python-flint.
