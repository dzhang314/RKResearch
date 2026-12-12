# The grade-five normal at a first weighted fourth debut

**Theorem.** Consider the normalized real width-twenty DIRK14 seven-pair chart with ranks \((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\), eight ordinary nonzero weights, a weighted literal first class, and one ordinarily weighted exterior singleton. Assume the four-dimensional pure mask \(U=F_6^0\) is not clock-invariant. Suppose the first physically weighted nonorigin raw is itself the fourth proper retained debut. Then it is physical stage \(10\). Its scaled literal prefix is an order-seven DIRK tableau. The ghost tap at its terminal row is a multiple of the true mask covector, and two proper-clock scalar primitives determine when that multiple is nonzero and the grade-five rank is nine, as specified below.

This is an adjoint and rank statement for a specified prefix, not an exclusion. In particular neither the equality of the first weighted raw with the fourth debut nor its zero diagonal is inferred in the general all-live chart.

## 1. The actual ten rows and their order-seven equations

The first three proper debuts are live, by the [dead-prefix theorem](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-dead-prefix/README.md) and the [dead second](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-dead-second-complete/README.md) and [dead third](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-dead-third-complete/README.md) exclusions. The [tail theorem](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-exterior-ghost-tail/README.md) then puts all five exterior ghosts strictly before the first nonorigin physically weighted raw. There are no unweighted dirty classes in this one-exterior chart. No pair has completed strictly before the fourth proper retained debut, by the [physical mask flag](../dirk14-width-twenty-low-fifteen-nineteen-seven-pair-mask-prefix/README.md#3-prefix-mask-compensation-and-first-possible-completion), including the origin pair. Under the present hypothesis the fourth debut is itself the first weighted proper raw; it cannot already complete a pair at its new class. The exact physical prefix is therefore the literal origin, the first three distinct proper raw debuts, the five ghosts, and the weighted fourth proper raw at its end. That count is ten. This reasoning does not say that any proper class debut must be physically weighted in another placement.

Let \(r\ne0\) be the original clock of this terminal raw. Divide the literal leading coefficient block and its terminal row by \(r\), to obtain \(A\) and \(\boldsymbol\beta^{\mathsf T}\). Set \(\mathbf c=A\mathbf1\). The five normalized non-ghost clocks are \(0,a,b,c,1\), where \(a,b,c\) label the first three proper raws in physical order, and are pairwise distinct with \(a,b,c\notin\{0,1\}\). Let \(\delta\) be the normalized terminal diagonal, also the terminal output entry \(\beta_{10}\). The weighted row has zero \(F_7\) values, so its \(A\)-output on each actual rooted weight vector through rooted order seven equals the corresponding exact scalar primitive. Triangularity and weight homogeneity restrict these identities to this actual prefix, and the division by \(r\) yields rooted order seven, including when \(r<0\). In particular \(\boldsymbol\beta\) is exact on scalar polynomials of degree at most six. There is no deletion in this construction.

All of \(F_5\) is supported on the five actual ghost axes and is three-dimensional. Write \(\alpha\) for the row on these coordinates with \(U=\ker\alpha\). Since \(U\) is noninvariant, the true ghost flag in the physical mask theorem gives \(F_5=\ker(\alpha,\alpha C)\) there; scaling the time units preserves that kernel. The \(A\)-advance of \(U\) lies in \(F_7\) and vanishes at the weighted terminal raw. Thus the actual normalized output taps into the five ghosts are a single multiple \(\kappa\alpha\), including the possibility \(\kappa=0\).

## 2. The scalar moment test and the grade-five rank

Set
\begin{equation}
 \begin{split}
   G(x)&\coloneqq x(x-a)(x-b)(x-c),\qquad P(x)\coloneqq (x-1)G(x),\\
   J f&\coloneqq\int_0^1 f(x)\,dx,\qquad
   M_0\coloneqq JP,\qquad M_1\coloneqq J(xP).
 \end{split}
\tag{1}
\end{equation}
The two scalar input degrees are five and six. They vanish at every non-ghost raw of the actual prefix, including the terminal raw at \(1\). Consequently
\begin{equation}
        (M_0,M_1)=\kappa\,(\alpha P(\mathbf c),\,\alpha C P(\mathbf c)),
\tag{2}
\end{equation}
where the two right-hand evaluations use the ghost coordinates only. In particular \(\kappa=0\) implies \(M_0=M_1=0\), with no assumptions on the terminal diagonal or readings at another prefix.

The grade-five space on the normalized prefix is the true \(F_5\) plus the scalar polynomial vectors of degrees at most five. Indeed the exact pure differences subtract precisely their scalar polynomials from the rooted vectors of this grade; the scalar powers themselves are the elementary bush weight vectors. The three-dimensional \(F_5\) restriction keeps its rank because all five ghost axes are present. If a scalar polynomial of degree at most five has its vector in \(F_5\), it must vanish at all five distinct non-ghost clocks. Its only possible nonzero direction is \(P\). Therefore the actual grade-five rank is eight if the ghost vector \(P(\mathbf c)\) lies in \(F_5\), and nine if not. This statement does not claim that scalar evaluation itself is injective on all ten coordinates: a possible scalar zero vector is included in that intersection.

In particular, if \((M_0,M_1)\ne(0,0)\), equation (2) gives \(\kappa\ne0\) and the ghost vector \(P(\mathbf c)\notin F_5\), so the exact grade-five rank is nine. Even if \(\kappa\ne0\) and both moments vanish, the rank is eight by (2) and the two-moment kernel. If \(\kappa=0\), the rank must be decided by the ghost kernel itself, not by the scalar moments.

For clarity, the simultaneous-moment failure has a very small proper-clock form, independent of the adjoint restriction below. Let \(s_1,s_2,s_3\) be the elementary symmetric polynomials in \(a,b,c\). Direct polynomial integration gives
\begin{equation}
         60M_0=10s_3-5s_2+3s_1-2,\qquad
         420M_1=35s_3-21s_2+14s_1-10 .
\tag{3}
\end{equation}
Equivalently the simultaneous zero condition is \(7(s_1-s_2)=6\) together with \(60M_0=0\). For original unscaled early clocks \(u_i=ra_i\) with \(a_1=a,a_2=b,a_3=c\), write \(e_i\) for their elementary symmetric polynomials. Since \(r\ne0\) the exact homogeneous tests are
\begin{equation}
       7r e_1-7 e_2-6r^2=0,\qquad
       10 e_3-5r e_2+3r^2 e_1-2r^3=0 .
\tag{4}
\end{equation}
All four original labels are actual distinct nonzero [ordinary-class hull roots](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-parametric-chronology/README.md), as each retained proper debut belongs to a weighted class; the row need not itself carry ordinary weight at the first three. No reduction, positivity of ordinary weights, or fixed node interval is used in (4). The product of the first homogeneous factor over a distinguished endpoint root and an unordered triple of the other proper roots gives a symmetric norm of degree at most \(100\): at most one root grows with the ordinary parameter, and a growing root is used in 20 endpoint roles with exponent at most two or 60 earlier roles with exponent at most one. The norm is a route for testing (4), not an asserted exclusion here.

## 3. The unique first-adjoint normal when the rank is nine

Now suppose \((M_0,M_1)\ne(0,0)\) so the rank and nonzero ghost tap above are paid. A row annihilating the actual grade-five space must annihilate \(F_5\); its ghost coefficients therefore have the form \(\beta_i \ell(c_i)\) for an affine polynomial \(\ell\), using \(\beta|_{\rm ghosts}=\kappa\alpha\) with \(\kappa\ne0\). Its scalar test on \(P(\mathbf c)\) requires \(J(\ell P)=0\). This confines its affine polynomial to the line of
\begin{equation}
                        \ell_0(x)\coloneqq M_1-M_0x .
\tag{5}
\end{equation}
For each normalized non-ghost clock \(s\in\{0,a,b,c,1\}\) let \(L_s\) be the ordinary degree-four Lagrange polynomial on those five clocks, with \(L_s(s)=1\). Define the actual grade-five annihilator generator by
\begin{equation}
 \boldsymbol\sigma_i\coloneqq
 \begin{cases}
        \beta_i\ell_0(c_i),&i\text{ is a ghost},\\
        \beta_i\ell_0(s)-J(\ell_0L_s),&i\text{ is the non-ghost raw at }s .
 \end{cases}
\tag{6}
\end{equation}
This follows by testing the annihilator on \(L_s(\mathbf c)\) and using the exact output integral of \(\ell_0 L_s\), which has degree at most five on the ten-stage tableau. Conversely these five tests and the test of \(P\) span the scalar tests through degree five, and \(\boldsymbol\sigma\) also annihilates \(F_5\) by the ghost kernel formula. It is nonzero because \(\ell_0\ne0\) and \(\alpha,\alpha C\) are independent on the physical ghost axes. Thus (6) describes the whole one-dimensional normal, without divisions by any individual ghost or non-ghost weight.

For the true first adjoint discrepancy
\begin{equation}
        \boldsymbol\rho^{\mathsf T}\coloneqq
             \boldsymbol\beta^{\mathsf T} A-\boldsymbol\beta^{\mathsf T}(I-C)
\tag{7}
\end{equation}
rooted order seven implies annihilation of the grade-five space. For a tree of order \(j\le6\), applying \(A\) to its weight gives exact elementary weight \(1/((j+1)t!)\); multiplying that original weight vector by \(C\) gives \(j/((j+1)t!)\). Subtraction from \(1/t!\) yields the same value as applying \(A\). So \(\boldsymbol\rho=\lambda\boldsymbol\sigma\) for a scalar \(\lambda\). In the **actual final column**, \(\rho_{10}=\beta_{10}A_{10,10}-\beta_{10}(1-1)=\delta^2\) by lower triangularity and stiff accuracy. With
\begin{equation}
             A_j\coloneqq J(x^jG)\quad(j=0,1,2),
             \qquad \Gamma\coloneqq A_0 A_2-A_1^2 ,
\tag{8}
\end{equation}
the non-ghost Lagrange polynomial \(L_1=G/G(1)\) makes the terminal equality
\begin{equation}
         \delta^2=\lambda\left[
                  \delta(M_1-M_0)-\frac{\Gamma}{G(1)}\right].
\tag{9}
\end{equation}
Indeed \(M_0=A_1-A_0,\ M_1=A_2-A_1\), so
\(J((M_1-M_0x)G)=M_1 A_0-M_0 A_1=\Gamma\).
Thus the sign and the square in the terminal relation come from the actual last coefficient, not from a guessed endpoint reflection.

When \(\delta\ne0\), the bracket in (9) is necessarily nonzero. When \(\delta=0\), its zero-weight terminal stage can be deleted without changing any rooted weight on retained rows or any elementary method weight. In this case the new width-nine prefix has grade-five rank nine exactly when \(\Gamma\ne0\): the kernel of the coordinate deletion on the old grade-five space is its intersection with the terminal axis, and \(\sigma_{10}=-\Gamma/G(1)\) detects whether that axis is in the space. In particular the first adjoint rows both before and after the deletion vanish if \(\delta=0\) and \(\Gamma\ne0\). There is no deduction here that \(\delta=0\). The Gram guard in this last implication is separate from the simultaneous-moment failure in (4): that failure implies \(\Gamma=0\), but (9) is the paid rank-nine statement for nonzero moment pair and does not assume \(\Gamma\ne0\).

## Replay

This packet is source-only. It verifies the parent endpoint manifests and contains no parameter sweep or Lean run.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
~~~
