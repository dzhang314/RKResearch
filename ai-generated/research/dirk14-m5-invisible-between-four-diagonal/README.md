# Real DIRK14 width 19: four intervening heads force a zero earliest clean diagonal

Use exactly the real literal-terminal-one C(2), full-\(E_{11}\) escaping invisible \(M_5\) affine-pole chart of the [physical pole proof](../dirk14-m5-one-reverse-two-forward-invisible-pole/README.md), \(k=1,z=2,\ f_5=4,\ F_4\ne U_f,\ d\in U_r\), with nonzero pooled \(q\). In the [remaining chronology](../dirk14-m5-invisible-very-late-first-five/README.md) both exceptional complementary classes are strictly after the sixth weighted nonzero clean in reverse-last order, and no off-pole head is before the fifth. Here assume that exactly **four** off-pole head classes are strictly between the fifth and sixth. We prove a zero original earliest forward interior clean diagonal from actual reflected grades. This is a new cut on the four-head case, not an exclusion of that case or a new unrestricted bound.

## 1. The true mixed read with the clean-only rank component

In the [reverse-last signed class quotient](../dirk14-m5-invisible-class-reflected-contacts/README.md), write \(N'=\pi N E\), \(\beta=\pi b,\ W=\pi q\) and \(y=1-x=1-c\). Write \(X\) for the first five weighted nonzero clean clocks and \(z\) for the sixth. These are the six fixed proper roots of \(D=L_7'/56\); the original origin at \(y=1\) is the last class, and the literal terminal is at \(y=0\). Set \(F_5(y)=\prod_{r\in X}(y-r)\), \(p_5=y F_5\), \(I_5=J p_5\), \(F_6=(y-z)F_5=D/429\), \(Jf(y)=\int_0^y f\), and
\[
  g_r=\beta_r G'(1-r),\quad \rho_r=\beta_r/W(r),
       \quad G=xD,\quad r\in X\cup\{z\}.
\]
These clean values are nonzero, including if a different unweighted class shares a clean clock. The exact grade-seven projected primitive error of \(p_5\) is \(-W R_4\), \(\deg R_4\le4\). Causality and the literal zero weighted nodal input through every class before the sixth give \(R_4(r)=\rho_r I_5(r)\) at \(r\in X\) and \(R_4(\xi)=0\) at the four intervening head clocks. The five fixed \(I_5(r)\) are nonzero, so \(R_4\) is nonzero and has exact degree four, with these four distinct roots; none is in \(X\).

The [projected grade-eight rank proof](../dirk14-m5-invisible-later-pole-first-diagonal/README.md), §1, uses no early-pole placement, so it still applies here:
\[
               \pi M_8^0=W\mathcal P_5\oplus\mathbb R\mathcal K .
\]
Explicitly, \(\mathcal K\) is the barycentric covector on the seven distinct nonterminal clean \(G\)-roots, vanishing on every other class, including both exceptional classes and every off-pole head. On all six proper weighted clean classes,
\(\mathcal K(r)/W(r)=\rho_r/g_r\), since \(\mathcal K(r)=1/G'(1-r)\). Both this summand and the genuine head cap are essential.

Take \(f=R_4\) and \(p\in\mathcal P_6\) anchored by
\[
                p(0)=0,\qquad p(r)=R_4(r)/\rho_r
                     \quad(r\in X\cup\{z\}).
\]
The actual inputs \(Wf,\beta p\) match causally through the sixth proper weighted class: cleanness supplies the chosen ratios, all four preceding head inputs are zero by \(R_4(\xi)=0\), the mask has both pools zero, neither exceptional class has appeared, and the terminal uses the true anchor. Hence
\[
              Z=N'(Wf)-\big(N'(\beta p)-\beta Jp\big)
\]
equals \(\beta Jp\) throughout that prefix. In particular it is zero on the four heads. The first term belongs to \(\pi M_8^0\) from the actual \(M_7^0\) flag and its one-step advance; the second belongs to \(W\mathcal P_4\) by actual reflected grade seven. The correction across the one signed physical duplicate always advances inside \(M_4\), as before. Writing \(Z=W R_5+\gamma\mathcal K\), its four actual head zeros, with \(\mathcal K=0,\ W\ne0\) there, prove \(R_5=R_4 L\) for \(\deg L\le1\). We have the six exact clean evaluations
\[
         \rho_r Jp(r)=R_4(r)L(r)+\gamma\rho_r/g_r
                         \quad(r\in X\cup\{z\}).                   \tag{1}
\]
No division by \(R_4(z)\) is used. Also no early exceptional class, or factor \(\lambda-y\) of \(R_4\), was assumed.

## 2. Jacobi normalization and the square

The exact Lobatto identity
\[
                  g_r\,J[yF_6](r)=C_0=\frac{1}{56^2\cdot429}
                    \quad (D(r)=0)
\]
is proved in the cited [grade-eight packet](../dirk14-m5-invisible-later-pole-first-diagonal/README.md), §2, independently of its later case assumption. Equivalently it follows from
\(g_r=1/(56r L_7(r))\) via the paid \(G/(x-t)\)–\(L_7\) contact, and
\(J[yF_6](r)=r L_7(r)/(56\cdot429)\) by the shifted Legendre differential equation.

At \(0\) and the first five nodes \(p\) and \(I_5\) agree. Comparing the leading terms then gives \(I_5-p=(y/7+\ell)p_5\) for some real \(\ell\). The algebraic integration identity \(J^2p_5=yI_5-J[yp_5]\) and \(yp_5=yF_6+zp_5\) give
\[
 Jp(r)=(r-\ell-8z/7)I_5(r)-\frac{8C_0}{7g_r}
             \qquad (r\in X\cup\{z\}).                              \tag{2}
\]
On \(X\), equations (1) and (2), after dividing by \(\rho_r\ne0\), are two representations in the fixed columns \(I_5(r),\,rI_5(r),\,1/g_r\). Those columns have rank three for each real five-node set, by the replay. Therefore
\(L(y)=y-\ell-8z/7\), \(\gamma=-8C_0/7\), identically. Substituting in the true sixth equation and cancelling gives
\[
                    (-\ell-z/7)\,[\,\rho_z I_5(z)-R_4(z)\,]=0 .
\]
But the anchor of \(p\) at \(z\) also gives
\[
          \rho_z I_5(z)-R_4(z)
                 =(\ell+z/7)\rho_z p_5(z).
\]
Here \(\rho_z\ne0\) and \(p_5(z)=zF_5(z)\ne0\), so these two identities force \(\rho_z I_5(z)=R_4(z)\). The replay also checks \(I_5(z)\ne0\), so \(z\) cannot itself be any of the four intervening head clocks.

The original diagonal of the earliest forward interior clean row, at \(\alpha=1-z\), is exactly the sixth clean diagonal of \(N'\). Indeed earlier physical reverse copies cannot read the input inserted at the last representative of the same class. The full true output \(N'(\beta p_5)\) at \(z\) vanishes by the equality just established, while its unique nonzero input through this row is \(\beta_z p_5(z)\). Therefore the literal diagonal \(A_{\alpha\alpha}=0\), with the notation referring to that actual earliest representative, not a later physical copy. This deduction uses only causality and the paid mixed square.

## 3. Superseded forward assertion

The original Section 3 is not distributed here. In particular its second primitive cannot be read exactly from a physical zero: the grade-eight scalar leak need not vanish. The above mixed square uses only the actual signed primitive band and is unaffected. The precise correction and the later fully paid replacements are in the separate grade audit and final dispatcher.

## Replay

Run `python3 -B replay.py`, `lean -j1 FourHeadSquare.lean`, and `sha256sum -c SHA256SUMS`. The small replay uses the six five-node sets at both fixed splitting primes, with all weights and primitive denominators in the fixed Lobatto field. It verifies unit \(I_5(r)\) at all six proper roots, the contact constant and leak guards, and nonzero rank-three minors with products \(84629,42738\). These imply exact real nonvanishing; no unknown physical clock, fit, weight, or diagonal is reduced. The module-style Lean file verifies the ring-algebra cancellation to a square and the scalar contact factor only; the flag and physical chronology results remain mathematical.
