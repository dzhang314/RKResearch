# The visible cubic is impossible on the strict active-pair trace

**Exact scope.** Consider a real ordinary lower triangular twenty-stage
Runge–Kutta tableau of order fourteen with original ranks
\[
 (e_6,\ldots,e_{12})=(12,14,15,16,18,19,20),\qquad
 \dim U=0,\qquad f_5=4 .
\]
Grade is rooted size minus one, \(M_j=\operatorname{Ann}E_{13-j}\),
and \(U\) is the maximal clock-invariant subspace of \(M_4\).
Use the strict cyclic support \(R=\operatorname{supp}\xi\) and true
\(M_2\) generator \(q=m(C)\xi\), with the affine \(m\) vanishing at
the actual two-raw pole block of \(R\), exactly as in the
[visible-pair origin restriction](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-active-pair-visible-cubic-origin-restriction/README.md).
If the original cubic \(g=Ac^{\odot 2}-c^{\odot 3}/3\)
has nonzero trace on \(R\), no such tableau exists.
The proof excludes the scalar complement in every 5-adic case;
it does not enumerate the previously bounded parameter spectrum.

## 1. The exact inherited hull and the three centered coefficients

The origin restriction gives five ordinarily weighted exterior raws,
one the literal first row of clock zero. By
[the finite-spectrum theorem, §§1–2](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-active-pair-visible-cubic-finite-spectrum/README.md),
the other four actual clocks \(a,b,u,t\) are distinct and nonzero.
This list is in **physical forward order**, with \(a,b\) the first
two proper clean reads, not necessarily increasing numerically.
With \(L_j(X)=P_j(2X-1)\) the shifted Legendre polynomials
normalized by \(L_j(1)=1\), set \(H=(L_6+L_7)/X\).
The true \(E_7\) scalar model of the weighted origin axis is
\(b_0K_6(X,0)+\gamma L_7(X)\), where \(b_0\ne0\) is the ordinary
origin weight and \(K_6(X,0)=(7/2)H(X)\). The parameter is exactly
\(\lambda=-2\gamma/(7b_0)\ne0\), not a reparametrization. The original
grade-six supported inputs and their grade-seven clean reads in that
theorem give the identity
\[
 Q_\lambda(X)=a_7(X-a)(X-b)(X-u)(X-t)\,p_{a,b}(X),\qquad
 Q_\lambda=H-\lambda L_7,\qquad a_7=-\lambda\,\operatorname{lc}(L_7),
\]
with the monic complement
\[
 p_{a,b}(X)=X^3-\frac{8a+5b}{7}X^2+
                 \frac{2a^2+5ab}{7}X-\frac{a^2b}{7}.
\tag{1}
\]
This is a factorization on four specified actual clean slots; the
three remaining slots are the roots of the monic complement,
with multiplicities. No premise about distinctness of those three
slots, or numerical order of any roots, is needed here.
The same theorem proves that \(\lambda\) is algebraic, using its
unexpanded nonzero rational norm. We use only algebraicity, not its
degree or any values. All seven roots are then algebraic too.
Fix a splitting field containing the actual scalar factorization and
embed it in \(\overline{\mathbb Q}_5\). Work in its finite complete
local extension with valuation \(v(5)=1\), reducing integral elements
to the residue field. This transports the already established scalar
equations with their original labels, not the real tableau or its
inequalities. Other tableau coefficients need not be algebraic.

Put \(Y=2X-1\), \(A_*=2a-1\), \(B_*=2b-1\). Denote the centered
monic cubic by
\[
 \Pi(Y)=8p_{a,b}((1+Y)/2)=Y^3+\pi_2Y^2+\pi_1Y+\pi_0 .
\]
Indeed its terms before collecting are
\[
 (1+Y)^3-\frac{2(8a+5b)}7(1+Y)^2+
 \frac{4(2a^2+5ab)}7(1+Y)-\frac{8a^2b}7 .
\]
Substituting \(2a=1+A_*,\ 2b=1+B_*\) gives
\[
\begin{aligned}
 7\pi_2&=8-8A_*-5B_*,\\
 7\pi_1&=2-7A_*-5B_*+2A_*^2+5A_*B_*,\\
 7\pi_0&=A_*^2-A_*+B_*(-1+3A_*-A_*^2).
\end{aligned}
\tag{2}
\]
In particular, when \(A_*,B_*\) are integral, the residues satisfy
\[
 \overline{\pi_2}=4(1-\bar A_*),\quad
 \overline{\pi_1}=1-\bar A_*+\bar A_*^2,\quad
 2\overline{\pi_0}=\bar A_*^2-\bar A_*-\bar B_*(\bar A_*+1)^2.
\tag{3}
\]

For the full hull put
\[
 S=429Y^6-495Y^4+135Y^2-5,\qquad
 T=429Y^6-693Y^4+315Y^2-35,\qquad D_\lambda(Y)=16Q_\lambda((1+Y)/2).
\]
Here \(16P_7(Y)=YT(Y)\) and \(16P_7'(Y)=7S(Y)\). The exact
Legendre identity \(7(P_6-YP_7)=(1-Y^2)P_7'\) gives
\(Q_2((1+Y)/2)=(2/7)(1-Y)P_7'(Y)\). Therefore
\[
 D_\lambda(Y)=2(1-Y)S(Y)-(\lambda-2)YT(Y).
\tag{4}
\]
Its constant, seventh and sixth coefficients are respectively
\(-10,-429\lambda,858\). These also give the leading and constant
guards needed below.

## 2. Unit and negative valuation: at most two nonzero root residues

If \(v(\lambda)=0\), the leading coefficient in (4) is a unit.
If \(v(\lambda)<0\), use \(D_\lambda/\lambda\), again with
integral coefficients and unit leader. In both cases every root is
integral: for a nonintegral root the highest-degree term would have
strictly smallest valuation. Thus their reductions are the roots,
counted with multiplicity, of the reduction of the appropriate
polynomial. Directly, \(S\equiv4Y^6\) and \(T\equiv4Y^6+2Y^4\)
modulo 5, so these reductions are
\[
 \begin{array}{c|l}
 v(\lambda)=0 &Y^5(\bar\lambda Y^2+3Y+3\bar\lambda+4)\\
 v(\lambda)<0 &Y^5(Y^2+3).
 \end{array}
\tag{5}
\]
In particular at most two slots have nonzero residue, whether or not
the final quadratic has a repeated residue root. The factorization
by slots counts the actual four clean labels and the three
complement slots together, also when residues collide.

If \(\bar A_*=0\), (3) gives \(\overline{\pi_1}=1\).
A nonzero pairwise root-product sum forces at least two nonzero
complement slots, so both nonzero slots of (5) must be in the complement.
Its negative root sum is \(\overline{\pi_2}=4\).
In the negative-valuation case the two nonzero residues sum to zero,
a contradiction. In the unit case the negative sum is
\(3/\bar\lambda\), so \(\bar\lambda=3/4=2\) in characteristic 5.
The quadratic then is \(Y(2Y+3)\), which has just **one** nonzero
slot. This contradicts the two needed.

If \(\bar A_*\ne0\), the clean slot \(a\) uses a nonzero residue.
The complement has at most one, so \(\overline{\pi_1}=0\).
By (3) this implies \(\bar A_*^2-\bar A_*+1=0\);
in particular \(\bar A_*\ne1\). Now
\(\overline{\pi_2}=4(1-\bar A_*)\ne0\) forces one nonzero
complement slot. No further nonzero slot is available to \(b\),
hence \(\bar B_*=0\). Equation (3) now gives
\(2\overline{\pi_0}=-1\), contradictory to the zero
complement root product. This finishes both valuation cases.

## 3. Positive valuation: exactly one far root and its possible slots

Let \(v(\lambda)>0\). In (4) the coefficients are integral,
and its reduction is \(Y^5(3Y+4)\); it loses the degree-seven
term. To account for that term take the **exact** reciprocal
\(Z^7D_\lambda(1/Z)\), whose reduction is \(Z(3+4Z)\).
The simple zero \(Z=0\) lifts by Hensel to a root \(Z_f\) of
positive valuation. Its constant term \(-429\lambda\) is nonzero,
so \(Z_f\ne0\). The linear coefficient is \(858\), a unit.
All higher summands at \(Z_f\) have valuation greater than
\(v(Z_f)\), proving \(v(Z_f)=v(\lambda)\) by comparison with
the constant term. Set \(Y_f=1/Z_f\).

The exact factorization is \(D_\lambda(Y)=(1-Z_fY)D_6(Y)\).
If \(d_i\), \(h_i\) are the respective coefficients of
\(D_\lambda,D_6\), then \(h_0=d_0\) and
\(h_i=d_i+Z_fh_{i-1}\) for \(1\le i\le6\). Thus \(D_6\)
is integral and reduces to \(Y^5(3Y+4)\), with unit leader.
There is exactly one far slot \(Y_f\), with negative valuation.
Among the other six slots exactly one has nonzero residue
\(2=-4/3\) and the other five have residue zero, counted
with multiplicity. This accounts for the lost leader rather
than filtering out the nonintegral root.

* If \(Y_f\) is in the complement, then \(A_*,B_*\) are integral
  and (2) makes \(\pi_2\) integral. But the negative sum of the
  three complement roots has strictly negative valuation from
  its one far summand.
* If \(Y_f=A_*\), \(-8A_*\) is the only negative-valuation
  term in \(7\pi_2\). The complement now has all integral roots,
  so this too is impossible.
* If \(Y_f=B_*\), the coefficient \(-1+3A_*-A_*^2\) of \(B_*\)
  in \(7\pi_0\) is a unit: its residue is
  \(-(\bar A_*+1)^2\) and \(\bar A_*\) is \(0\) or \(2\).
  The other term \(A_*^2-A_*\) is integral. Thus \(\pi_0\)
  has strictly negative valuation, but the complement is integral.
* If \(Y_f\) is one of the \(u,t\) slots, the complement is
  integral with at most one nonzero residue, so
  \(\overline{\pi_1}=0\). Equation (3) gives
  \(\overline{\pi_1}=1\) or \(3\) for \(\bar A_*=0\) or \(2\),
  respectively.

These are all seven slots. Together with §2, the exact complement
identity is impossible. In particular numerical one is covered
(\(Q_\lambda(1)=2-\lambda\)); no separate fixed-fiber run is used.

## Verification and limits

Check the two pinned theorem manifests and their README payloads.
The proof uses only their original scope and scalar factorization.
It adds no spectrum expansion, resultant, numerical or Lean run.
It does not address the hidden cubic, another pole multiplicity,
the regular case, another rank tuple, or an unrestricted stage bound.
