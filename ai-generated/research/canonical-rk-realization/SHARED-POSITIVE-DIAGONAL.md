# Polynomial stage count by sharing a geometric clock grid

The fully nonnegative prescribed-diagonal construction need not
unfold into a large tree of repeated subproblems. Choose every donor
clock from one rational geometric grid. Products of donor ratios
then add exponents, so a single stage can serve all requests at one
clock. This preserves the sharp logarithmic scale of feasible
positive common diagonals. A [matching stage lower bound](NONNEGATIVE-STAGE-COMPLEXITY.md)
shows that the \(\Theta(p^3\log p)\) scale is optimal under nonnegativity.
No finite-order stage minimum is asserted.

**Theorem.** For \(p\ge2\), put
\[
  \delta=\frac1{128p^2},\qquad r=1-\delta,\qquad
  N=\min\{j\ge1:r^j\le\delta\}.
\]
Over any ordered field, for every prescribed
\[
                   0<\gamma\le \delta r^{(p-1)N},
\]
there is a strict SDIRK tableau of exact ordinary order \(p\)
with nonnegative \(A,b\), at most \(1+(p-1)N=O(p^3\log p)\)
stages, and coefficients in \(\mathbb Q(\gamma)\).
The logarithm of the sufficient diagonal threshold is
\(-2p\log p+O(p)\), matching the leading scale of the
[necessary bound](PRESCRIBED-POSITIVE-DIAGONAL.md). The
explicit version uses exactly the same construction with \(\gamma=0\).

## Three rational moment rules on one mesh

Let \(x_j=r^j\), \(1\le j\le N\), and \(I(P)=\int_0^1P\).
Every gap in the grid augmented by endpoints \(0,1\) is
at most \(\delta\). If a real polynomial \(P\) of degree at most
\(p\) is nonnegative at the actual mesh nodes, then
\(\int P_-\le\delta\int |P'|\), integrating on successive gaps
and using a nonnegative value at one end of each. The
\(L^1\) Markov inequality on \([0,1]\) with constant \(24p^2\)
(proved below) yields
\[
 I(P)\ \ge\ (1-48p^2\delta)\|P\|_1,\qquad
 |P(1)|\ \le\ (1+24p^2)\|P\|_1 .
\]
Thus both \(I(P)\) and \(I(P)-\delta P(1)\) are strictly positive
for every nonzero such \(P\). The latter assertion only needs
degree at most \(p-2\). Moreover
\(\lvert[X^p]P\rvert\le24^p p!\,\|P\|_1\) by iterating
the same derivative bound. Hence
\[
             I_{\rm out}(P)=I(P)+\frac{[X^p]P}{8\cdot24^p p!}
\]
is also strictly positive on the sampled nonnegative polynomials
of degree at most \(p\). It deliberately misses the degree-\(p\)
moment while paying all lower ones.

Finite cone separation against the evaluation rows now gives
nonnegative quadrature weights \(w^0,w^1\) for \(I\) and
\(I-\delta\,\mathrm{ev}_1\) through degree \(p-2\), and weights
\(b\) for \(I_{\rm out}\) through degree \(p\), all on \(x_1,\ldots,x_N\).
Indeed a separated target would be a polynomial nonnegative on
all mesh nodes with nonpositive target value. The cone is closed:
its rows have constant coordinate \(1\), so coefficients stay
bounded along a convergent sequence of combinations. Since all
data are rational, a minimum-support solution can be chosen
rational: dependent active rows permit a null adjustment removing
one, and independent rows give a rational linear solve. This also
bounds each rule's support by its number of moment constraints.
The real argument therefore supplies exactly the same rational
rules over any ordered field.

## Pay each stage once

Use one stage at each clock \(x_k\) for
\(1\le k\le(p-1)N\), with guaranteed grade
\(g_k=p-\lceil k/N\rceil\) (tree grade is order minus one).
Order these stages by decreasing \(k\), after one pure
\(\gamma\) stage. At stage \(k\), put \(\gamma\) on its
diagonal and send the strict coefficients
\[
        x_k\bigl((1-\theta_k)w^0_j+\theta_k w^1_j\bigr),
        \qquad \theta_k=\frac{\gamma}{\delta x_k},
\]
to clock \(x_{k+j}\). If \(k+j>(p-1)N\), send that
coefficient instead to the common pure stage. In this case
\(g_k=1\), so this donor is used only on the constant leaf
column. Aggregating these weights changes no required moment.
All coefficients are nonnegative by the diagonal bound. The
mixture, together with endpoint coefficient \(\gamma\), integrates
the normalized local moments; in particular the row sum is \(x_k\).

For a tree of grade at most \(g_k\), a root child has grade at
most \(g_k-1\). Each actual donor \(k+j\) has
\(g_{k+j}\ge g_k-1\); the self term uses that smaller child
at \(k\). Induction on tree size, simultaneously at all eligible
stages, therefore gives the stage column
\(x_k^{|t|-1}/F_t\), where \(F_t=t!/|t|\). Indeed the child's
monomial of degree \(|u|-1\le p-2\) is integrated by the
exact local rule, contributing \(x_k^{|u|}/u!\) to its
parent's product. At the output the first \(N\) clocks have
grade \(p-1\), so \(b\) pays every order-\(\le p\) tree.
The next bush reads the known physical clocks and fails
by the chosen rational moment perturbation.

Finally \(N=O(p^2\log p)\), and
\(r\delta<r^N\le\delta\) gives
\(\log(\delta r^{(p-1)N})=-2p\log p+O(p)\).

## A short proof of the integral Markov bound

For a polynomial of degree \(d\ge1\), set
\(T(\phi)=P((1+\cos\phi)/2)\), an even trigonometric polynomial
of degree at most \(d\). The trigonometric \(L^1\) Bernstein
inequality follows directly from Riesz interpolation: at
\(\phi_\nu=(2\nu-1)\pi/(2d)\) use the cardinals
\(\sin(d(\phi-\phi_\nu))\cot((\phi-\phi_\nu)/2)/(2d)\).
The interpolation error is a multiple of \(\cos(d\phi)\),
whose derivative at zero vanishes. Differentiating the
cardinals there gives alternating signs, and the test
\(\sin(d\phi)\) shows that the absolute coefficients sum to \(d\).
Translation and integration give \(\int_0^\pi |T'|\le
d\int_0^\pi|T|\), by evenness of the absolute values.

Write \(J=\int_0^\pi|T|\). The Fourier coefficients give
\(\|T\|_\infty\le(2d+1)J/\pi\). The two endpoint strips of
length \(\pi/[4(2d+1)]\) can carry at most \(J/2\).
On their complement \(\sin\phi\ge1/[2(2d+1)]\).
Consequently \(J\le 4(2d+1)\int_0^\pi |T|\sin\phi\).
Changing variables back gives
\(\|P'\|_1\le8d(2d+1)\|P\|_1\le24d^2\|P\|_1\).

## Exact examples

The [replay](check_shared_positive_grid.py) verifies rational tableaux
on coarser meshes through order nine, including the deliberately failed
next bush condition. At order five the 60-stage pruned tableau has
common diagonal about \(4.775\cdot10^{-6}\), compared with about
\(3.349\cdot10^{-7}\) for the earlier 256-stage algebraic example.
The finite examples do not use the conservative mesh spacing in the
theorem and do not establish minimal stage counts. This is a written
proof, not a Lean certificate.
