# The last proper offseed living site has exactly three later seeds

Let \(A\) be strictly lower triangular over a characteristic-zero field, \(N=A^{\mathsf T}\), \(\mathbf y=\mathbf1-A\mathbf1\), \(Y=\operatorname{diag}(\mathbf y)\), and
\[
 \mathbf d=2N(Y\mathbf b)-Y^2\mathbf b,\qquad
 D_j=\{\mathbf d\odot Q(\mathbf y):\deg Q\le j-1\}.
\]
A **seed site** is an original physical index at which \(d_i\ne0\). Suppose the actual reverse identities are
\[
 ND_1\subseteq D_2,\qquad ND_2\subseteq D_3,\qquad
 N(Y^{m+1}\mathbf b)-\frac{Y^{m+2}\mathbf b}{m+2}\in D_{m+1}
                      \quad(m=0,1,2). \tag{1}
\]
Let \(p\) be the physically last original offseed site with \(y_p b_p\ne0\); thus \(d_p=0\), and at every later offseed site \(y_i b_i=0\). Assume the reflected clocks of the original seed sites later than \(p\) are pairwise distinct. Then **exactly three original seeds follow \(p\)**, and the earliest of those three has reflected clock \(y_p\). Equivalently it has the same forward abscissa \(c_p\). No degree-four reflected identity, \(ND_3\) closure, positive weights or ordered field is required.

This is a local version of the [signed reverse Newton calculation](../erk16-real-minimal-reverse-flag-nonunit-offseed/README.md#1-the-general-signed-reverse-obstruction), followed by a three-seed endpoint calculation. The essential difference is that the highest tested Newton advance is needed on just its first four rows, not as a global polynomial fit.

## 1. The actual reverse seed suffix

At \(p\), (1) with \(m=0\) gives the nonzero read \(N(Y\mathbf b)_p=y_p^2 b_p/2\). Only later original seeds can contribute, since \(Y\mathbf b\) is zero at all later offseed sites. If at most two seeds followed \(p\), the vanishing original \(N\mathbf d\) and \(N(Y\mathbf d)\) entries at \(p\) would force all their taps zero, by the two distinct-clock Vandermonde rows and the nonzero \(d_i\). This contradicts that read. Thus at least three seeds follow \(p\).

Index the later seed sites in reverse physical order, with reflected clocks \(x_1,x_2,\ldots\). The latest such seed has \(d_i=-y_i^2 b_i\ne0\), because no later \(Y\mathbf b\) value is nonzero: any later nonseed contributes zero and there is no later seed. Consequently \(x_1\ne0\) and the first value of \(w_i=y_i b_i/d_i\) is \(-1/x_1\). Define the strict operator on the original suffix by \(Tf=N(\mathbf d\odot f)/\mathbf d\) there, assigning zero to nonseed inputs and using only the suffix. Strictness ensures earlier physical stages supply none of its inputs. The first two clauses of (1) make \(T1,TX\) fixed polynomials of degrees at most one and two on the suffix. For \(m=0,1,2\) the exact remaining clauses give polynomial partners of degree at most \(m\):
\[
                    T(X^m w)-\frac{X^{m+1}w}{m+2}=R_m(X). \tag{2}
\]
Here all polynomial evaluations are on actual seed clocks; the right-hand fits are single polynomials for the suffix, not individual row choices.

During the Newton calculation rescale \(w\) and \(R_m\) by \(-x_1\), so \(w\) starts with value one. Put \(\psi_j(X)=\prod_{\ell=1}^j(X-x_\ell)\); let \(L_j(m)\) be the top coefficient of the interpolating polynomial of the values \(x_i^m w_i\) on the first \(j+1\) seeds. On the first \(j+2\) output rows only the first \(j+1\) seed inputs can occur. For \(i<j\le2\), the actual \(T\psi_i\) has degree at most \(i+1\) by the \(T1,TX\) bounds. For \(i=j\), its first \(j+1\) outputs vanish by strictness and the roots of \(\psi_j\). Its interpolant on the **first \(j+2\) rows only** is therefore \(\tau_j\psi_{j+1}\), irrespective of any later output. Taking the coefficient of degree \(j+1\) in (2), using \(L_{j+1}(m+1)=L_j(m)+x_{j+2}L_{j+1}(m)\), gives
\[
            ((m+2)\tau_j-1)L_j(m)=x_{j+2}L_{j+1}(m)
                           \quad(0\le m\le j\le2) . \tag{3}
\]
Use a particular \(j\) only when the first \(j+2\) rows exist. This derivation spends no global degree bound on \(T\psi_2\).

## 2. Four later seeds are impossible

Write \(u=x_3\), \(h=L_1(0)\), \(\ell=L_1(1)=1+x_2h\), \(k=L_2(0)\), \(B=L_2(1)=h+uk\), and \(M=L_2(2)=\ell+uB\). The two \(j=1\) equations in (3), with \(\tau=\tau_1\), give
\[
  (2\tau-1)h=uk,\qquad (3\tau-1)\ell=uB,\qquad
  \tau(3\ell-2uh)=\ell. \tag{4}
\]
If \(h=0\), then \(\tau=1/3\), and the first two \(w\)-values are constant. If \(u=0\) and \(h\ne0\), then \(\tau=1/2\) and \(\ell=0\); \(Xw\) is constant at the first two seeds and the third reflected clock is zero. If \(u\ne0,\ h\ne0,\ \ell=0\), then \(\tau=0,\ B=0\); the Newton coefficients \(\ell,B\) show \(Xw\) is constant at the first three seeds. In the remaining case \(u h\ell\ne0\) the denominator \(\Delta=3\ell-2uh\ne0\) by (4), and
\[
              k=\frac{h(2uh-\ell)}{u\Delta},\qquad
              B=\frac{2h\ell}{\Delta},\qquad M=\frac{3\ell^2}{\Delta}. \tag{5}
\]

If four seeds exist, put \(v=x_4\) and \(\sigma=\tau_2\). Using the Newton shifts in the three \(j=2\) equations in (3) gives
\[
          \sigma(3B-2vk)=B,\qquad \sigma(4M-3vB)=M.
\]
Indeed \(L_3(1)=k+vL_3(0)=2\sigma k\), and
\(vL_3(2)=vB+v^2 L_3(1)=3\sigma vB\). Eliminating \(\sigma\) without any division gives
\[
           (B+2vk)M-3vB^2=0 .
\]
But in the case \(u h\ell\ne0\), substitution of (5) gives \(6h\ell^3(u-v)/(u\Delta^2)\ne0\). The argument divides by neither the second nor the fourth clock, so it also covers those clocks at zero. Thus four or more seeds leave only the constant and reciprocal modes above.

Return to the unscaled \(w_i=y_i b_i/d_i\). In the constant case the first two \(w\)-values are \(-1/x_1\), and the fixed polynomial \(TX\) has quadratic leading coefficient \(\tau_1=1/3\) (since \(T1\) is affine). The degree-one polynomial identity
\[
                        R_1=-TX/x_1+X^2/(3x_1)
\]
follows by testing the first two true suffix rows in (2). Strict induction using that identity gives \(Xw=-X/x_1\) on the whole suffix: if true on previous inputs, the next row gives \(x_i^2(w_i+1/x_1)=0\), including no needed conclusion on \(w_i\) at zero. Therefore \(Y^2\mathbf b=-Y\mathbf d/x_1\) on **every** original site after \(p\), including nonseeds where both sides are zero. At \(p\), this makes \(N(Y^2\mathbf b)_p=0\) by \(ND_2\subseteq D_3\), contrary to its nonzero exact primitive in (1).

In the reciprocal case \(X^2w=-X\) at the first three nodes, including automatically if the third is zero. The degree-two polynomial identity \(R_2=-TX+X^2/4\) follows from (2) at those three actual suffix rows. Strict induction now gives \(X^2w=-X\) on the entire suffix: the next row gives \(x_i^2(x_i w_i+1)=0\). Thus \(Y^3\mathbf b=-Y\mathbf d\) on every actual site after \(p\), forcing \(N(Y^3\mathbf b)_p=0\), again contradicting the nonzero exact primitive. This rules out four or more seeds without using a fourth-degree inverse, a fourth-order fit, or any sign of \(w\).

## 3. Three later seeds force a clock coincidence

With exactly three suffix seeds, the true two zero \(\mathbf d\)-moments of the taps into column \(p\) imply
\[
 (a_{i,p}d_i)_{i>p,\ d_i\ne0}
                   =\lambda(1/\Psi'(y_i))_{i>p,\ d_i\ne0},
 \qquad \Psi(X)=\prod_{j=1}^3(X-x_j).
\]
This is the standard three-node top coefficient vector, since the two moments have rank two. Apply the three true \(p\)-primitive equations in (1) to this coefficient vector. Using the rescaled Newton values of Section 1, the same nonzero scalar multiplies \(k,B,M\) proportionally to \(y_p^2/2,y_p^3/3,y_p^4/4\), respectively. In particular all three are nonzero and
\[
             B=\frac23 y_p k,\qquad M=\frac12 y_p^2 k,
                    \qquad Mk-\frac98 B^2=0. \tag{6}
\]
If \(u=0\) then (4) gives either \(h=0\), hence \(B=h=0\), or \(\ell=0\), hence \(M=\ell=0\), both impossible. If \(u\ne0\), (4) and \(kB\ne0\) imply \(h\ell\ne0,\Delta\ne0\), so (5) is valid. Now
\[
       Mk-\frac98 B^2
         =\frac{3h\ell^2}{u\Delta^2}\Big(\frac12 uh-\ell\Big).
\]
Therefore \(uh=2\ell\). Formula (5) gives \(k=-3h/u,\ B=-2h\); their ratio in (6) yields \(y_p=u=x_3\). The third reverse seed is exactly the first original physical seed after \(p\), as claimed.

## 4. Application to the actual ERK16 supported-silent remainder

In the [original rank-one fourth-surplus fifteen-seed chart](../erk16-real-rank-seven-high-offseed-fifteen-mixed-divided-one-live-rank-one-fourth/README.md), the first reverse surplus is \(\tau=4\), so the actual \(L_1,L_2,L_3\) are \(D_1,D_2,D_3\), and \(L_4=D_4+\mathbb R\mathbf h\). The [true transpose and reflected-monomial horizons](../erk16-paid-physical-weak-ingress/README.md#1-what-transfers-without-a-numerical-exceptional-prime) give (1) in precisely these grades: \(ND_1\subseteq L_2,\ ND_2\subseteq L_3\), and the scalar residual with input \(Y^{m+1}\mathbf b\) is in \(L_{m+1}\). The fifteen original quadratic seed clocks are distinct.

Apply the lemma to the actual **last original living nonunit offseed site** \(j\), whether supported or not. Such a site exists: the nonzero endpoint Gram for the true three marked fifth polynomials, using the factor \(1-X\), ensures some original living offseed site has clock different from one. The lemma gives three seed sites after \(j\). If \(h_j=0\), then the further genuine \(N(Y^2\mathbf d)\in L_4=D_4+\mathbb R\mathbf h\) vanishes at \(j\) as well. Together with the first two zero moments in (1), the three distinct later seed clocks force every later seed tap at \(j\) to be zero. But \(N(Y\mathbf b)_j=y_j^2 b_j/2\ne0\) requires a later seed tap, since all later offseed \(Y\mathbf b\)-values vanish. This contradiction proves that \(h_j\ne0\), so \(j=p\), the unique living support. This use of the true fourth surplus is separate from the general lemma and does not require \(ND_3\subseteq D_4\).

In the genuinely divided form the support clock is not a seed label, so **the whole genuinely divided rank-one fourth-surplus fifteen-seed supported-silent remainder is excluded**, for four or five living offseed sites, independent of the origin and the earlier chronology. In the mixed localized form its unique seeded support \(s\) is the **first original seed after \(p\)**, with exactly two more original seeds after \(s\). A numerical living zero is nonunit, and repeated clocks do not change the physical ordering. These statements do not exclude the remaining mixed chart or the unrestricted width-26 chart. This is a written exact proof, with no standalone Lean theorem asserted.
