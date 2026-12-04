# A single early zero vector excludes the sixteen-mark Lobatto curve

On the [sixteen-mark square-factor branch](../dirk14-sixteen-mark-square-factor-and-lobatto-rigidity/README.md), **none** of the six remaining reduced real curves admits a completion to order fourteen on the specified inlet. The obstruction already occurs at the sixth row. No trace formula, clock order, additional nonvanishing minor, or choice of coefficient is needed for rows seven onward.

## A chronological cut

Consider a formal linear combination of rooted trees, with physical weight vector `E` and exact polynomial weight `p`. If the first six coordinates of `E` are zero, lower triangularity makes the same coordinates of `AE` zero. Suppose that scalar and marked test polynomials `K,S` satisfy
\[
 b_i(K(c_i)-f_i S(c_i))=0\qquad (i>6).
\]
Then \(\mathbf b^\top K(C)AE=\ell S(C)AE\), where \(\ell=\mathbf b^\top\operatorname{diag}(\mathbf f)\). If the admitted tree orders evaluate the two sides respectively as \(\int_0^1 K(x)(Jp)(x)\,dx\) and zero, the integral must vanish. This is ordinary order applied to products and unary extensions; it does not equate the stage coordinates with their exact polynomial values. Here \((Jp)(x)\coloneqq\int_0^xp(t)\,dt\).

## Apply the cut before the first adjustable rough row

Keep the physical six-row single-defect Lobatto inlet with scale \(s\): the unmarked measured stages 1 and 6 are at 0 and \(s\), stage 2 has zero output weight and a separately accessible nonzero singleton defect \(h\), and stages 3–5 are marked at \((1-u)s,us,s\), with \(u=(5-\sqrt5)/10\). The marks at stages 3 and 4 are nonzero. Both \(h\) and \(f=Ah\) are formal defects with zero exact polynomial; \(f\) has size at most five. Keep the predecessor's low-column hypothesis that \(c^3 f\) is available through size seven with zero exact model. At all later weighted rows, either \(f_i=P(c_i)/Q(c_i)\), or the row is unmarked at 1. Here \(P=T/[X(X-s)(X-1)]\), \(T=L_8-L_6\) in shifted Legendre notation, \(s\) is an interior zero of \(T\), and \(Q\) is quadratic and nonzero at each individual marked site.

These last curve hypotheses are not asserted for a general DIRK method. The predecessor deduces them from sixteen distinct individually weighted marks, three unmarked measured clocks \(0,s,1\), the stated low defect, and the complete adjoint condition \(d_2=\gamma\ell\), \(\gamma\ne0\). Once the curve and low-grade condition hold, the following cut needs no further adjoint hypotheses.

Take \(p(X)\coloneqq X(X-s)\). Choose the affine polynomial \(a\) prescribed by \(a(r)=-r/f(r)\) at the two distinct rough clocks \(r=(1-u)s,us\); define
\[
 q(X)\coloneqq(X-s)a(X),\qquad E\coloneqq p(\mathbf c)+q(C)\mathbf f+\lambda\mathbf h.
\]
The first and sixth coordinates vanish since \(p\) is zero there and they are unmarked. The fifth vanishes since both \(p(s)\) and \(q(s)\) are zero. The two interpolation values kill the third and fourth coordinates. Finally choose \(\lambda\) to cancel the second coordinate, the only place supported by \(h\). The scalar model of \(E\) is \(p\), and \(E\) has size at most seven: multiplying the size-five defect by \(q(C)\) adds at most two leaf children. Thus \(W=AE\) has size at most eight with scalar model \(Jp\); lower triangularity kills its first six entries.

Use \(K(X)\coloneqq(X-1)P(X)\) and \(S(X)\coloneqq(X-1)Q(X)\). On each later weighted row \(K=fS\). The degree of \(K\) is six, so \(\mathbf b^\top K(C)W=\int KJp\) at order fourteen. For the other side, \(S(C)f\) has size at most seven and zero scalar model: for its cubic term use the admitted size-seven representation of \(c^3 f\). Its componentwise product with \(W\) has size at most \(7+8-1=14\). Hence \(\ell S(C)W=0\) at that same order.

But eight-node Lobatto quadrature is exact on \(KJp\), whose degree is nine. At the six nodes other than \(0,s\) the polynomial \(K\) vanishes. Also \(Jp(0)=0\), whereas \(Jp(s)=-s^3/6\). With \(w_s\) the Lobatto quadrature weight, this leaves
\[
                 \int_0^1 K(x)(Jp)(x)\,dx=-w_s K(s)s^3/6\ne0.
\]
Indeed \(K(s)\ne0\) by the simplicity of the root of \(T\), and \(w_s>0\): apply the quadrature to \(x(1-x)\prod_{t\ne s,\ t\text{ interior}}(x-t)^2\), nonnegative, nonzero, and vanishing at every other node. This contradicts the necessary cut identity. The same proof works with the two interior inlet clocks interchanged.

The six numerical checks in `python -B replay.py` certify the zero inlet coordinates and independent outward enclosures for the two evaluations of the nonzero integral. The argument is mathematical, not Lean native. Higher-codimension adjoints, other marked supports, changes to the inlet, and the unrestricted 20-stage order-fourteen existence question are not settled by this result.
