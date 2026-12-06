# Clock interpolation, recurrence, and the nilpotent defect quotient

Status: general mathematical proof with independently audited §§1–5 (including the finite completion and low-unit extensions), and exact standalone replay. No Lean compilation, no claim of a new unrestricted ordinary-order lower bound or of literature novelty. This extends the divided-power defect algebra and dual stump calculus. The clock bound and the ordinary stability-function degree bound themselves are classical; what is useful here is their common denominator-free derivation, the exact graded clock quotient, and the sharp all-ring nilpotence statement before any output weights or order assumptions.

Throughout, \(R\) is a commutative unital ring and \(A\) a finite \(s\)-stage matrix, \(s\ge1\). Write \(\mathbf c=A\mathbf1\), \(C=\operatorname{diag}(\mathbf c)\), and \(\mathbf e_j=A^j\mathbf1\). Products of columns are pointwise. Tree grade is the number of vertices minus one. In [divided-power defect algebra](../rk-divided-power-defect-algebra), the raw defect flag \(F_n\) is the span of all \(\boldsymbol\Phi_t-d_t\mathbf e_g\), \(g\le n\), where \(d_t=g!/F_t=|t|!/t!\) is an integer and \(F_t=t!/|t|\). In particular,
\[
\mathbf c^{\odot j}-j!\mathbf e_j\in F_j,\quad
\mathbf e_i\odot\mathbf e_j-\binom{i+j}{i}\mathbf e_{i+j}\in F_{i+j}.
\tag{1}
\]
Extension and multiplication by a grade-\(k\) tree send \(F_n\) into \(F_{n+1}\) and \(F_{n+k}\), respectively, with no units required. If the integers \(1,\ldots,n\) are units, \(F_n\) also equals the normalized primitive defect flag \(G_n\). If the tableau has order \(p\), then \(\mathbf b^T F_{p-1}=0\), and the scalar order conditions pay every integer through \(p\).

## 1. One denominator-free cancellation for both ordinary order ceilings

The aim is to turn a recurrence among divided powers into a defect, without any assumption on \(\mathbf b\). Suppose there is a relation
\[
\sum_{j=z}^{r} a_j\mathbf e_j\in F_r,\qquad
0\le z\le r,\quad a_r=1.
\tag{2}
\]
The same conclusion below first holds without the monic condition, with \(a_r\) retained. Set \(n=r-z\) and \(D=r+n=2r-z\). Apply \(A^k\) to (2), then multiply pointwise by \(\mathbf e_{n-k}\), for \(0\le k\le n\). The defect transport and (1) give
\[
\sum_{j=z}^{r}
 \binom{j+n}{n-k}a_j\mathbf e_{j+n}\in F_D.
\tag{3}
\]
These are a square integer-linear system for the columns \(a_j\mathbf e_{j+n}\) modulo \(F_D\). The coefficient matrix is unimodular. Indeed, put \(j=z+\ell\), \(0\le\ell\le n\), and reverse the order of the rows so their lower binomial index \(u=n-k\) increases. Its entries are \(\binom{r+\ell}{u}\). Pascal/Vandermonde convolution factors the matrix as
\[
 \binom{r+\ell}{u}
 =\sum_{i=0}^u\binom r{u-i}\binom\ell i.
\tag{4}
\]
The first factor, indexed \(u,i\), is lower triangular with diagonal one; the second, indexed \(i,\ell\), is upper triangular with diagonal one. Both have an integer inverse. Thus **every** \(a_j\mathbf e_{j+n}\) lies in \(F_D\) over the original ring. In particular
\[
                 \mathbf e_{2r-z}\in F_{2r-z}
\tag{5}
\]
under the monic assumption. This also covers \(n=0\).

For an actual monic chain recurrence \(\sum_{j=z}^r a_j A^j\mathbf1=0\), (2) holds automatically, and (5) is an unconditional column statement. If order \(p\ge D+1\) were imposed, the chain of grade \(D\) would give \((D+1)!\,\mathbf b^T\mathbf e_D=1\), whereas the defect condition gives zero. Thus \(p\le D\) in any nonzero ring. Cayley–Hamilton gives \(r=s,z=0\), or \(z=\ell\) for a triangular matrix having \(\ell\) zero diagonal entries: its characteristic polynomial is divisible by \(X^\ell\). This recovers \(p\le2s-\ell\) (in particular \(p\le s\) for ERK). Any shorter monic recurrence on \(\mathbf1\) works too. This statement does not require the minimal recurrence of the scalar output sequence or infer an optimal rational approximation.

Now let \(m\) be the number of distinct values of the abscissae, and let \(\epsilon\) be one if zero is one of them, zero otherwise. Their monic polynomial
\[
 P(X)=\prod_{\xi\ {\rm distinct\ clock}}(X-\xi)
     =\sum_{j=\epsilon}^m p_j X^j
\tag{6}
\]
annihilates the actual column \(\mathbf c\), even if some differences are nonunits or zero divisors. By (1), \(\sum_{j=\epsilon}^m p_j j!\mathbf e_j\in F_m\). The nonmonic version of (3)–(4), now with \(n=m-\epsilon,D=2m-\epsilon\), proves
\[
          m!\mathbf e_D\in F_D,\qquad
          \mathbf c^{\odot D}\in F_D .
\tag{7}
\]
The second inclusion follows from (1) and \(m!\mid D!\) in the integers. Thus order \(p\le2m-\epsilon\) by the degree-\(D\) bush condition. This is the familiar clock-quadrature count, but (7) is stronger than just the scalar obstruction, holds before assuming order, and is completely denominator-free. In particular no positivity of a polynomial square or distinction between real and complex clocks is needed. One may even use any monic polynomial of degree \(m\) annihilating \(\mathbf c\) and divisible by \(X^\epsilon\); distinct values are only a way of obtaining (6).

## 2. The full raw defect quotient is nilpotent off its constant part

Let \(E=\operatorname{span}_R\{\boldsymbol\Phi_t\}\) in \(R^s\), and \(E^+\) the span of the nonleaf tree weights. The tree product makes \(E\) a commutative unital subalgebra, \(E^+\) a (possibly nonproper) ideal, and the raw union \(F=\bigcup_n F_n\) an ideal of \(E\) stable under \(A\). The latter follows directly by multiplying raw defects by tree weights and extending them. All raw defects lie in \(E^+\); grade zero contributes only the zero difference.

Let \(B=E/F\) and \(I=E^+/F\). Equations (1) hold as exact divided-power products in \(B\), and \(I\) is spanned by the images of \(\mathbf e_j\) for \(j\ge1\), because the raw quotient replaces every tree of grade \(j\) by \(d_t\mathbf e_j\). By the monic Cayley–Hamilton instance of (5) and \(A\)-stability of \(F\), all \(\mathbf e_j\), \(j\ge2s\), vanish in \(B\). A product of \(2s\) positive-grade divided powers is an integer times a divided power at least that high. By multilinearity,
\[
                            I^{2s}=0 .
\tag{8}
\]
More generally \(I^{2r-z}=0\) under (2), including \(I^{2s-\ell}=0\) for a triangular matrix with \(\ell\) zero diagonal entries. The explicit case has \(I^s=0\). The clock-polynomial version gives \(I^{2m-\epsilon}=0\) too whenever \(m!\) is a unit, by (7). In each of these cases, write \(D\) for its respective exponent: the stronger graded conclusion is \(\mathbf e_j\in F_j\) for all \(j\ge D\), by extending the grade-\(D\) relation. In particular every tree of grade \(j\ge D\) is already a raw defect at its own grade. This is an ideal-nilpotence bound, not merely pointwise nilpotence of individual trees. It holds over every commutative ring, including arbitrary non-Noetherian rings. It needs neither a rank nor localization argument. The full quotient is generated as an \(R\)-module by \(\mathbf e_0,\ldots,\mathbf e_{r-1}\) when the recurrence is an actual monic recurrence (by its shifted copies); this finite generation does not require the actual tree span to be finitely generated.

In particular \(\sqrt F=\sqrt{E^+}\) as ideals of \(E\). Moreover \(E=R\mathbf1+E^+\), so after killing its nilpotent ideal \(I\), \(B\) is just \(R/J\), with \(J=\{a\in R:a\mathbf1\in E^+\}\). Thus its reduced quotient is the reduced quotient of \(R/J\). These assertions do not say the shape ideal is radical over a general ring.

Over a **field** of arbitrary characteristic, \(E\) is the algebra of stage profiles constant on each class of equal full tree-weight evaluations. To prove this without assuming an infinite field, for each pair of distinct classes choose a tree whose values distinguish them; normalize the difference from the unwanted value by the nonzero difference, and take a finite product to get each class indicator. It follows that \(E\) is a finite product of copies of the coefficient field. Every ideal quotient of such an algebra is reduced, so (8) forces \(I=0\), i.e.
\[
                             F=E^+.
\tag{9}
\]
There is either no profile with all nonleaf weights zero, or a single such profile class (the origin profile). In the former case each class indicator is a product of a nonleaf weight nonzero on that class with a suitable multiple of its indicator, hence \(E^+=E\). In the latter case \(E^+\) consists precisely of functions zero on the origin class by the same argument on the other classes. Thus the full shape quotient over any field is either zero or one-dimensional, represented exactly by the origin profile. Every ordinary ERK with at least one stage has such a profile, as its first row is zero. A zero clock by itself need not be the origin profile for a general tableau.

There is also a finite-grade version of (9) in any characteristic, independent of the field size or the invertibility of factorials. Suppose \(\mathbf e_D\in F_D\) as in (5) (for example \(D=2s\)). For \(1\le g<D\) set \(k=\lceil D/g\rceil\). By repeated divided-power multiplication and the graded conclusion, \(\mathbf e_g^{\odot k}\in F_{kg}\). At the nonzero coordinate values \(u\) taken by \(\mathbf e_g\), interpolate the values \(u^{1-k}\) with a polynomial \(f\) of degree at most \(s-1\). If those values form an empty set the column is already zero. Otherwise \(\mathbf e_g=\mathbf e_g^{\odot k}\odot f(\mathbf e_g)\) (also true at all its zero coordinates), so stump transport puts \(\mathbf e_g\) in \(F_{(k+s-1)g}\). For these \(g\), \(kg\le D+g-1\), and therefore \((k+s-1)g\le(s+1)(D-1)\). All higher \(\mathbf e_j\) are already in \(F_j\). Thus in a field of arbitrary characteristic,
\[
 F_a=\operatorname{span}\{\boldsymbol\Phi_t:1\le |t|-1\le a\}
 \quad\text{for } a\ge (s+1)(D-1).
\tag{9a}
\]
The case \(D=1\) is included, since every positive-grade chain is then already a defect. This is a quadratic uniform upper bound on the completion grade for the raw shape space; it is not a bound on the grade of full tree-span stabilization. The much sharper clock interpolation below uses low paid units.

## 3. Exact finite interpolation of the clock part

Now suppose the integers through \(D=2m-\epsilon\) and all nonzero clock values and all their pairwise nonzero differences are units in \(R\). Write the nonzero clocks in an arbitrary fixed order \(x_1,\ldots,x_n\), \(n=m-\epsilon\), and
\[
 P(X)=X^\epsilon\prod_{i=1}^n(X-x_i),\qquad
 Q_k(X)\coloneqq\int_0^X P(t)t^k\,dt,\quad 0\le k<n .
\tag{10}
\]
The integral is the formal polynomial antiderivative with zero constant, using only the paid integer inverses. Since \(P(\mathbf c)=0\), the primitive defects \(\mathbf q_j=jA\mathbf c^{\odot(j-1)}-\mathbf c^{\odot j}\) imply
\[
 Q_k(\mathbf c)=-\sum_{j=\epsilon}^m\frac{p_j}{j+k+1}\mathbf q_{j+k+1}
 \in F_{m+k+1}.
\tag{11}
\]
(Indeed the \(A\)-terms sum to \(A[P(\mathbf c)\odot\mathbf c^{\odot k}]=0\).) The right-hand side only uses primitive defects, before transporting them by \(A,C\) or multiplying them together.

The exact evaluation determinant is
\[
 \det\bigl(Q_k(x_i)\bigr)_{\substack{1\le i\le n\\0\le k<n}}
 =
 \frac{(-1)^{n(n+1)/2}}{(2m-\epsilon)!}
 \left(\prod_{i=1}^n x_i^{\,2+\epsilon}\right)
 \left(\prod_{1\le i<j\le n}(x_j-x_i)^3\right).
\tag{12}
\]
The empty matrix at \(n=0\) has determinant one. A direct proof tracks the full confluent Vandermonde determinant, so no rank argument or real Rolle theorem is needed:

Consider polynomials with monomial basis \(X^{1+\epsilon},\ldots,X^{2n+\epsilon}\). Form their confluent evaluation matrix whose rows are, for each successive \(i\), the value and then derivative at \(x_i\). Its determinant is \(\prod x_i^{2(1+\epsilon)}\Delta(x)^4\). This follows from the standard confluent Vandermonde identity for exponents \(0,\ldots,2n-1\) (replace each second evaluation by the difference quotient with the first, which is polynomial, then specialize its node to the first). Multiplying each polynomial by \(X^{1+\epsilon}\) acts on each paired row block by a triangular two-by-two matrix with both diagonal factors \(x_i^{1+\epsilon}\). Both identities are polynomial identities and hold over an arbitrary ring by specialization.

Replace the monomial columns, in increasing degree order, by
\[
 \int_0^X t^{\epsilon+j}dt \ (0\le j<n),\qquad
 Q_k(X)\ (0\le k<n).
\]
The triangular coefficient change has determinant \(1/(2n+\epsilon)!\), since the leading coefficients are the inverses of the successive degrees \(1+\epsilon,\ldots,2n+\epsilon\) (omitted \(\epsilon!\) is one). Next gather all derivative rows first, then all value rows, preserving their index orders. The sign is \((-1)^{n(n+1)/2}\). The top-right derivative block is zero, while the top-left derivative block has determinant \(\prod x_i^\epsilon\Delta(x)\). Comparing the block determinant and dividing these paid units proves (12). Alternatively the same formula is an identity in the universal localization of the polynomial ring in the \(x_i\) at the factorial, using cancellation there, and so is valid even without the clock-difference units.

Consequently these \(n\) primitive combinations form a basis of the clock-polynomial columns that vanish at the origin (value zero on every zero-clock row, if there are any; all clock-polynomial columns if there are none). Polynomial interpolation and the unit differences identify the clock-polynomial subalgebra with \(R^m\), including the appropriate class indicators. The vectors \(Q_0(\mathbf c),\ldots,Q_k(\mathbf c)\) are independent and a direct summand of that algebra for every \(k<n\).

In fact the low units through \(D\) already suffice for all subsequent grades, with no further characteristic assumption. If \(1\le g<D\), (11)–(12) put \(\mathbf c^{\odot g}\) in \(F_D\), and (1) lets us cancel the unit \(g!\) to put \(\mathbf e_g\) in \(F_D\). Equation (7) gives \(\mathbf e_D\in F_D\) by the unit \(m!\); extending it puts \(\mathbf e_g\in F_g\) for every \(g\ge D\) even if higher factorials fail to be units. The raw tree decomposition now proves
\[
 \boxed{F_a=\operatorname{span}_R\{\boldsymbol\Phi_t:
              1\le |t|-1\le a\}\quad(a\ge D).}
\tag{13}
\]
The units stated at the start of this section, not units through the possibly larger grade \(a\), are all that is needed. In characteristic-zero fields the finite completion grade \(D\le2s\) always applies. If the clock differences are not units, the adjugate of (12) still gives every nonzero-clock indicator multiplied by the displayed determinant in \(F_D\); no unscaled interpolation is claimed in that case. For example, in \(R=\mathbb Q[\tau]/(\tau^2)\) with the one-stage matrix \(A=(\tau)\), every raw defect is zero, but the nonleaf tree weight \(\mathbf c=(\tau)\) is not zero. Here \(2!\) is a unit and the single nonzero clock is not a unit, and (13) would be false. The separate denominator-free identities in §1–2 need none of these unit hypotheses.

## 4. Sharp clock-saturated quotient profile, including rings

Suppose the tableau has ordinary order \(p=D=2m-\epsilon\), in a nonzero commutative ring. If \(\epsilon=1\), assume additionally an actual origin profile (some row on which every nonleaf weight vanishes). This is automatic for ERK, but not for arbitrary zero clocks. No separation of values is assumed in advance.

Let \(\beta_i\) be the sum of the output weights over each of the \(m\) clock classes (include the zero clock if present). The moment Hankel matrix of size \(m\) on degrees \(0,\ldots,m-1\) is
\[
 H_{ij}=\mathbf b^T\mathbf c^{\odot(i+j)}=(i+j+1)^{-1}.
\]
All these equations and the integer units are paid by \(p\ge2m-1\). The Hilbert determinant is a unit by the Cauchy formula (all numerator differences and denominator integers are at most \(2m-1\)). The factorization \(H=V^T\operatorname{diag}(\beta_i)V\) through the \(m\) clock evaluations has determinant \((\det V)^2\prod_i\beta_i\). A product which is a unit in a commutative ring has all its factors units. Hence every clock difference and every \(\beta_i\) is a unit. In the case \(\epsilon=1\) the nonzero clocks are thus units as well. In the case \(\epsilon=0\) the shifted size-\(m\) moment Hankel matrix (degrees \(i+j+1\)) is paid by \(p=2m\); the same argument with weights \(\beta_i x_i\) forces every clock a unit. This justifies all the separation hypotheses of §3 automatically at saturation.

Write \(E_a=\operatorname{span}_R\{\boldsymbol\Phi_t:|t|-1\le a\}\), and \(\mathcal P_a=\operatorname{span}_R\{\mathbf1,\mathbf c,\ldots,\mathbf c^{\odot a}\}\). For \(a\le p\), paid normalization gives \(E_a=\mathcal P_a+F_a\). At \(a\le m-1\) the \((a+1)\)-by-\((a+1)\) moment Hilbert matrix is paid by \(2a+1\le p\) and has unit determinant. Each probe \(\mathbf b^T C^j\) for \(0\le j\le a\) annihilates \(F_a\). Hence \(\mathcal P_a\cap F_a=0\), \(\mathcal P_a\) is free of rank \(a+1\), and \(E_a/F_a\simeq R^{a+1}\).

For \(m\le a\le p\), let \(\mathcal P=\mathcal P_a\), the full clock-polynomial subalgebra \(R^m\). Write \(k=p-a\). The \(k\) probes \(\mathbf b^T C^j\), \(0\le j<k\), kill \(F_a\); when \(k=0\) this is an empty list. If \(\epsilon=1\), evaluation on an actual origin profile also kills every raw defect, and, on \(\mathcal P\), is precisely evaluation at the zero clock. Define
\[
 W_a\coloneqq\operatorname{span}_R\{Q_j(\mathbf c):0\le j<a-m\}.
\tag{14}
\]
This is a direct summand of \(\mathcal P\) by (12), with free quotient of rank \(2m-a=k+\epsilon\). By (11), \(W_a\subseteq F_a\cap\mathcal P\). The \(k\) probes together with the origin evaluation (when applicable) are a surjective linear map \(\mathcal P\to R^{k+\epsilon}\): for \(\epsilon=0\), select any \(k\) clocks, and their weighted Vandermonde minor is a unit; for \(\epsilon=1\), select any \(k\) nonzero clocks for these probes and add the zero-clock class/its evaluation for a unit block minor. There are enough nonzero clocks because \(a\ge m\). The map kills \(W_a\), so induces a surjection between free modules of the same finite rank. Such a map over a commutative ring is an isomorphism (a right inverse gives a unit determinant). Thus
\[
 F_a\cap\mathcal P=W_a,\qquad E_a/F_a\simeq R^{2m-a}
                    \quad(m\le a\le p).
\tag{15}
\]
The proof includes \(k=0\). Combined with the lower grades,
\[
 E_a/F_a\simeq R^{\min(a+1,\,2m-a)}
                      \qquad(0\le a\le2m-\epsilon).
\tag{16}
\]
For \(\epsilon=1\) without an origin profile, (14) and the upper bound still apply, but the extra origin functional is unavailable, so equality is not asserted. The distinction is necessary: the real tableau
\[
 A=\begin{pmatrix}1&-1\\0&2/3\end{pmatrix},\qquad
 \mathbf b^T=(1/4,3/4)
\]
has order three with the two clocks \(0,2/3\), but its zero-clock stage is not the origin (\((A\mathbf c)_1=-2/3\)). At grade two the nonzero vector \(\mathbf q_2=(-4/3,4/9)^T\) is a clock-polynomial defect, so \(E_2/F_2\) has dimension one rather than two. For a field, (16) is a precise triangular rank profile; over general rings it identifies the free quotient, not the freeness of \(F_a\) itself. In particular at maximal clock quadrature order the entire clock-projection defect flag is fixed by (11): there cannot be an additional independent clock-only defect at any paid grade. The remaining difficult stage-count restrictions concern the actual shape directions, support chronology, and their interaction with this fixed polynomial part.

## 5. Sharpness of the general all-ring nilpotence and interpolation budget

The bound \(2s\) in (8) is sharp over all commutative rings, even among algebras over the reals. The clock completion grade in (13) is also sharp both with and without an origin, over the reals. Here is a self-contained existence argument for the two ordinary quadrature-saturated test tableaux.

For \(m\ge1\), choose the monic degree-\(m\) polynomial orthogonal to degrees \(<m\) under integration on \([0,1]\). Its existence follows from the positive definite moment Gram matrix, and its \(m\) zeros are distinct in \((0,1)\): if it had fewer than \(m\) sign-changing roots in that interval, multiplication by their product would be a polynomial of degree \(<m\) giving a strictly signed nonzero integral, contradicting orthogonality. Alternatively choose zero and the \(m-1\) roots of the monic degree-\((m-1)\) polynomial orthogonal under the weight \(x\) on \([0,1]\) (empty list for \(m=1\)). The same argument proves those roots distinct and in the interior. The respective node polynomial is orthogonal to degrees \(\le m-1\) or \(\le m-2\).

In either case let \(\ell_j\) be the ordinary Lagrange polynomials at the chosen clocks, and define
\[
 a_{ij}\coloneqq\int_0^{c_i}\ell_j(x)\,dx,\qquad
 b_j\coloneqq\int_0^1\ell_j(x)\,dx .
\tag{17}
\]
The row sums are indeed the clocks. Polynomial division by the node polynomial gives exact quadrature through degree \(2m-1-\epsilon\), where \(\epsilon=0\) for the first construction and \(1\) for the second. Interpolation gives \(\mathbf q_d=0\) for \(d\le m\). Direct integration, then exact quadrature, gives
\[
 \mathbf b^T C^j A = \frac{\mathbf b^T(I-C^{j+1})}{j+1}
                    \quad(0\le j\le m-\epsilon-1).
\tag{18}
\]
Indeed the integrand \(x^j\int_0^x\ell_k\) has degree at most \(2m-1-\epsilon\) in this range. Swapping the integrations gives \((1-x^{j+1})\ell_k(x)/(j+1)\), also in that quadrature range. 

To check full order \(D\), use the exact primitive-defect flag recurrence from the prior result. The first potentially nonzero primitive seed has grade \(m+1\), so products of two defects cannot contribute in grades \(\le D-1\). All these defects are linear combinations of words in \(A,C\) applied to \(\mathbf q_d\), of total grade \(d+\text{word length}\le D-1\) and \(d\ge m+1\). The word length is at most \(m-\epsilon-2\). Reading such a word by \(\mathbf b^T\), (18) reduces all factors to a linear combination of \(\mathbf b^T C^j\) with \(j\) no larger than the word length (one degree per operation). Each \(\mathbf b^T C^j\mathbf q_d=0\) by (18) and the two exact clock moments of exponents \(d-1,d+j\):
\[
 \frac{d}{j+1}\left(\frac1d-\frac1{d+j+1}\right)-\frac1{d+j+1}=0 .
\]
If the range is empty no defects are present. Thus the quadratures and all paid defects hold, proving order at least \(D\), and §1 proves it is exactly \(D\). The second construction has a literal zero first row at clock zero. These are the standard Gauss and left Radau collocation tableaux; no external order theorem is needed here.

At \(a=D-1\), if \(D\ge2\), \(\mathbf b^T\mathbf c=1/2\) and \(\mathbf b^TF_a=0\), so not all clock vectors vanishing at the origin are yet in \(F_a\). For \(D=1\) the nonzero-clock subspace is already zero (trivial one-node origin case); the sharp completion assertion is only for the nonempty positive-clock subspace. This verifies the nontrivial grade threshold examples for (13).

For sharpness of (8), take the first construction with \(m=s,D=2s\), over the ring \(R=\mathbb R[\tau]/(\tau^{2s})\), and replace its matrix by \(\tau A\). Every tree weight and raw defect of grade \(g\) is \(\tau^g\) times the corresponding original one. All defects of grade \(g\ge2s\) are zero in this ring, and the remaining ones are annihilated by the original output row \(\mathbf b^T\) since it has order \(2s\). But \(\mathbf b^T(\tau\mathbf c)^{\odot(2s-1)}=\tau^{2s-1}/(2s)\ne0\), so the image of this product in \(I^{2s-1}\) is nonzero modulo the whole raw ideal. Hence (8) cannot uniformly be improved over rings. This construction is about the stage defect algebra; the scaled matrix with the old output is **not** asserted to have ordinary order \(2s\) over the nilpotent ring.
