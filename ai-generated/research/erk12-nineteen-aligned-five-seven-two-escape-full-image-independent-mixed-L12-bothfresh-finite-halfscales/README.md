# Mixed nonzero pool \(L=12\), both-fresh inlet half scales lie in a finite algebraic set

**Scope.** Retain the full ordinary-image independent fifth endpoint-marker real width-nineteen ERK12 chart with nonuniform square \(v^2=vR+mQ\), \(Q\ne0\), nonzero numerical \(Bv\)-pool, \(L=12\) distinct nondirty labels, and **both genuine inlets fresh**. We prove that all possible half-scale pairs \((t,u)\) lie in a finite algebraic set. This is an exact finiteness theorem on the half scales, including every lost denominator stratum. It is not an exhaustive root enumeration or a theorem that all full coefficient fibers above exceptional half scales are finite. No unrestricted real stage bound changes (ERK12 remains **19--20**). Exact algebraic proof and rational/modular certificate, not native Lean.

## 1. The known pair clock and tail curve

The [mixed \(L=12\) count](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-mixed-L13-exit-and-L12-hulls/README.md) proves that there is exactly one complete middle pair, with clock \(\lambda=n(t,u)/l(t,u)\in(0,1)\) after orienting the pair first. The three double labels are precisely \(p=2t,\ q=1-2u,\lambda\), all distinct and nonfixed. All six early harmonic singleton occurrences are actual singleton labels.

The [both-fresh causal tail theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-zero-pool-complete-causal-tail-exit/README.md) gives the true half-scale equation
\[
T_0(t,u)=0
\]
with \(T_0\) a primitive integer polynomial of bidegree \((23,18)\), obtained by an exact guard quotient of the resultant of two displayed tail equations. That proof used only the genuine both-fresh model and strict middle pair, so its hypotheses and all earned guard divisions hold here.

Recall its construction. Write \(\bar\rho\) for the reflected fresh derivative inlet parameter and \(\pi\) for the scalar right null model, with coefficient column \(B_J^{-1}\ell_r^{\mathsf T}\), \(\ell_{r,j}=j(2u)^{j-1}-\bar\rho\,\delta_{j1}\). Thus \(\pi\) is affine in \(\bar\rho\), with known rational polynomial coefficients in \(u\). The genuine first-pair label is \(p=2t\) and \(D=D_5\). The two tail equations are
\[
\begin{aligned}
D(p)\pi(\lambda)-\pi(p)D(\lambda)&=0,\\
((\lambda-p)\pi(p)-\lambda pD(p)\pi'(0))\pi'(p)
+\lambda p\pi(p)D'(p)\pi'(0)&=0.
\end{aligned}
\]
Clear \(l^5\) and the nonzero \(\lambda-p\) in the first as in the earlier theorem to obtain the integer polynomial \(C_1(t,u,\bar\rho)\) affine in \(\bar\rho\); clear \(l\) in the second to obtain \(C_2\) quadratic. The exact resultant in \(\bar\rho\) has the already earned nonzero guard \(tu^2D(p)n^2(pl-n)\), whose primitive residual is \(T_0\). The replay reconstructs these polynomials independently using rational integration for \(n,l\).

We also have the necessary rank-three scalar equation
\[
\pi'(p)=\rho\,\pi'(0),
\]
where \(\rho\) is the actual nonzero forward fresh derivative parameter. No division by either derivative has yet been made.

## 2. \(T_0\) is irreducible over \(\mathbb Q\)

The calculation below needs genuine nonidentity on the entire algebraic curve, not simply nonidentity at an arbitrary parameter value. We first prove irreducibility directly.

The total degree of \(T_0\) is 41 and is retained modulo 13. As a polynomial in \(t\) with coefficient polynomials in \(u\) over \(\mathbb F_{13}\), the gcd of its 24 coefficients is one. Thus no nonconstant factor can depend only on \(u\).

At the three specified \(u\)-specializations, its \(t\)-degree 23 is retained and its exact squarefree factor partitions are:
\[
\begin{array}{c|l}
u\bmod13&\text{irreducible degrees}\\\hline
1&1,1,5,7,9\\
3&2,21\\
8&4,9,10
\end{array}
\]
The replay verifies the actual finite factorizations, their exact products and every irreducible factor by the standard Rabin criterion. For any factor of the bivariate polynomial of positive \(t\)-degree, its \(t\)-degree must be retained at each of these specializations: product degree 23 is retained and no factor degree can increase on specialization. Consequently its possible degree is a subset sum of each of the three partitions. Their intersection is exactly \(\{0,23\}\). Together with the coefficient gcd this proves irreducibility of the bivariate reduction.

As the characteristic-zero polynomial is primitive and its total degree is unchanged in reduction, a nontrivial characteristic-zero factorization could be taken over the integers and reduced without either factor becoming zero or a constant: otherwise the product would lose total degree. Thus \(T_0\) is irreducible over \(\mathbb Q\).

## 3. Rational functions for the generic inlet and the additional singleton gate

Work on the irreducible affine curve \(T_0=0\). On the locus where the coefficient of \(\bar\rho\) in \(C_1\) is nonzero, \(C_1=0\) determines \(\bar\rho\) rationally as minus its constant coefficient divided by that coefficient. On the further locus \(\pi'(0)\ne0\), the actual forward fresh parameter is determined rationally as \(\rho=\pi'(p)/\pi'(0)\).

The true fresh marker relations give the harmonic cubic hulls rationally in these parameters and the half scales. For the forward end,
\[
h=20t-2-\frac{tD'(2t)}{\rho},\qquad m=\rho-1+2h,\qquad
H_f=(X-t)\left(X^2-\frac{4th}{m}X+\frac{4t^2}{m}\right).
\]
Indeed the two new normalized fresh labels \(z,y\) satisfy \(h=1/z+1/y\), \(1/(zy)=m/4\). Their physical clocks are \(tz,ty\). The reflected harmonic hull \(H_r\) is the monic version of the same expression with \(t,\rho,X\) replaced by \(u,\bar\rho,1-X\). The true fresh nonzero and distinct harmonic label conditions ensure \(\rho,\bar\rho,m,\bar m\ne0\) whenever these actual formulas are applied.

The [mixed singleton-amplitude theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-mixed-singleton-amplitude-gate/README.md) supplies one more necessary rational function, as follows. The monic double hull \(H_d=(X-p)(X-q)(X-\lambda)\) is known, and the exact degree-four remainder \(Z\) is defined by
\[
Z\equiv42X^2(1-X)^2D'H_d^{-1}\pmod D.
\]
Its inverse exists at the actual double hosts. Let \(F=X^2(p-X)\), \(G=(1-X)^2(X-q)\), and let the unique quadratic remainders modulo the forward harmonic hull be \(T_Z\equiv ZF^{-1}\), \(T_D\equiv DF^{-1}\). The inverse exists on the true harmonic roots. Reduce the four columns
\[
G T_Z,\ G T_D,\ -Z,\ -D
\]
modulo \(H_r\), obtaining a \(3\times4\) coefficient matrix \(E\). Its signed minors \(N_i=(-1)^{i+1}\det E_{\hat i}\) obey the actual necessary scalar equation
\[
\mathcal N=N_1N_4-N_2N_3=0.
\]
Thus on the generic locus the candidate half scales must satisfy a rational function \(\mathcal N(t,u)=0\) on the irreducible curve \(T_0=0\). We still need to prove that this is not identically zero.

## 4. Exact nonidentity certificate at one regular residue point

Use the specified arithmetic point
\[
(t,u)=(7,1) \quad\text{in }\mathbb F_{13}.
\]
This point lies on the reduction of \(T_0=0\). It is only a witness for polynomial nonidentity, not a candidate real method. The replay verifies every coefficient and denominator directly:
\[
\lambda=2,\quad \bar\rho=12,\quad \rho=11 .
\]
The specialized \(C_1\) has ascending coefficients \([11,11]\), so its leader is a unit and its root is the stated \(\bar\rho\). The specialized \(C_2\) vanishes at that root. The recovered \(\pi'(0)\) in the fixed integer scaling is 4, a unit. The actual formulas for the two harmonic hulls specialize to the monic ascending coefficient vectors
\[
H_f=[11,4,6,1],\qquad H_r=[0,12,12,1].
\]
The fresh denominators are nonzero; the polynomial inverses modulo the double and harmonic hulls are all checked by exact extended gcd. In particular the residue computation does not divide by a zero polynomial or by a lost leading coefficient.

The specified remainders have ascending coefficients
\[
Z=[6,9,12,12,6],\quad T_Z=[5,9,12],\quad T_D=[1,3,3].
\]
The matrix \(E\) and signed minors are
\[
E=\begin{pmatrix}5&1&7&1\\9&3&12&6\\12&3&3&6\end{pmatrix},
\qquad (N_1,N_2,N_3,N_4)=(1,7,9,3)\pmod {13}.
\]
Therefore \(\mathcal N=1\cdot3-7\cdot9=5\ne0\pmod {13}\).

Here is why this proves the characteristic-zero rational nonidentity. All indicated rational operations can be expressed using integer polynomials and inverses of their scalar denominators: in particular a polynomial inverse modulo a monic polynomial is a linear system inverse with the appropriate nonzero resultant determinant. The replay has exhibited a point on the reduced curve at which every such denominator is a unit. If any of their characteristic-zero numerator classes vanished identically on \(T_0\), after clearing preceding denominators its primitive integer numerator would be divisible by the primitive polynomial \(T_0\) (Gauss's lemma). Its reduction would vanish at this point, contradiction. The same argument for the final numerator of \(\mathcal N\) uses the explicitly nonzero residue 5. Thus **all** denominators of the generic construction are nonzero rational functions on the characteristic-zero curve, and \(\mathcal N\) is not its zero rational function.

No inference about real roots is obtained just by counting finite-field points. The finite point certifies the exact required polynomial nondivisibility.

## 5. Finiteness, including exceptional half-scale strata

For any integer polynomial not divisible by \(T_0\), its common zero set with \(T_0\) in the complex affine plane is finite. One elementary proof uses the nonzero resultant in \(u\): irreducibility of \(T_0\) and nondivisibility give a nonzero resultant over \(\mathbb Q[t]\), confining \(t\) to finitely many algebraic values. As an irreducible polynomial involving \(u\), \(T_0\) has no nonconstant common factor of all its \(u\)-coefficients in \(\mathbb Q[t]\); hence it never vanishes identically as a polynomial in \(u\) at any one such value of \(t\). There are therefore finitely many \(u\) above each.

In particular:

* If the coefficient of \(\bar\rho\) in \(C_1\) vanishes, the half scales lie in a finite algebraic subset of \(T_0\), by the nonidentity certificate for that coefficient.
* On its complement \(\bar\rho\) is the stated rational function. If any subsequent denominator or necessary inverse in the generic construction is undefined, the half scales lie in the zero set of the numerator of one of the finitely many preceding nonzero rational functions. Each such intersection is finite by the same argument. This includes the possible \(\pi'(0)=0\) stratum, without guessing its actual forward derivative parameter.
* On the remaining open locus the actual inlet parameters are the rational functions determined above, and every tableau must satisfy \(\mathcal N=0\). Its numerator is not divisible by \(T_0\), by §4, so these half scales too lie in a finite algebraic set.

The union of these finitely many finite sets contains every possible real half-scale pair \((t,u)\) in the stated chart. In the generic locus the two true derivative parameters and the unordered harmonic roots are also recovered from each pair. The exceptional derivative/other coefficient fibers, exact finite candidate enumeration, and final original-row exclusions are subsequent separate tasks. This finiteness theorem should not be read as a completed stage lower bound.

## Replay

The cold exact replay reconstructs the \(n,l,C_1,C_2,T_0\) polynomials, verifies the three finite specialization factor partitions and Rabin tests, and evaluates the regular residue point and every relevant polynomial inverse and minor exactly. No numerical root finding or approximate rank is used. Measured cold exact runtime 0.312 s, exit 0.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python replay.py | diff -u replay.expected.txt -
