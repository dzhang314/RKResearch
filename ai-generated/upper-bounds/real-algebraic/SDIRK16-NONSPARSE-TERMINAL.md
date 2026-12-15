# A fixed-head terminal reduction with nonzero quadratic-defect mean

**Result.** Keep the real fixed-head causal sixteen-stage
three-port chart, with six distinct live sites, the three
distinct old clocks \(1,a,b\), nonzero pooled masses and
fresh shares, the three protected columns isolated in the reverse bank,
all live sites off the protected hull, and the exact feed and weighted
adjoint.
Assume ordinary order ten, \(M\mathbf g\ne0\), and \(g_2=0\)
on the old block. Then \(a=2\pm\sqrt2\), \(g_3\ne0\), and
the two endpoints \(T,\tau\) leave at most 12 ordered
\((b,T)\) and 36 ordered \((b,T,\tau)\) clock tuples, shared
by both signs of \(a\). Neither endpoint is \(a\).
This reduces clock placements only; it is not a tableau
exclusion, and it leaves other nonzero-mean cases open.

The central point is that a single kernel direction turns the
other two old sites into the very same evaluation constraints
already used in the sparse independent-mean terminal proof.
No fixed decoder or actual reverse square is assumed.

## Which moment is paid

Use the main chart's spaces: \(W\) is the four-dimensional
space of zero-model vectors through reverse word length four;
its old projection has rank three by the invertible old block
of the reverse commutator. Together with the five
clock monomials it spans all nine unprotected inputs.
Write \(q_i\) for the pooled measure including the head hull,
and \(B_6\) for the live hull. Put
\begin{equation}
 D_i\coloneqq q_i B_6'(x_i),\qquad
 \mathbf u\coloneqq M\mathbf g,\qquad
 \mathbf h\coloneqq L\mathbf g .
 \tag{1}
\end{equation}

The actual size-five head-null source \(P\) gives the
\(\mathbf q^\mathsf T\) contraction. The source \(YP\) is
also head-null of size at most five, so supplies one clock
mark at no extra tree-size cost. On the length-two
zero-model \(\mathbf g\), use either \(P\) or \(YP\) and
at most three further clock marks. These are genuine
root extension/root leaf-attachment contexts of size at most
ten. Therefore the weighted moments of \(\mathbf u\) of
degrees \(0,1,2,3,4\) vanish. On the length-three
zero-model \(\mathbf h\) the same argument pays degrees
\(0,1,2,3\). The dimension-four statement about \(W\)
uses only the usual five paid rows of the main chart; no
length-five vector is being put in \(W\).

Cardinal interpolation now gives \(D_i u_i=\lambda\),
with \(\lambda\ne0\), and \(D_i(M\mathbf h)_i\) affine
in \(x_i\). The first assertion follows by taking the
degree-five interpolant of \(D_i u_i\): its five weighted
moments successively kill coefficients of degrees five
through one. In particular \(\mathbf u,X\mathbf u,
X^2\mathbf u\) are independent. They span \(MW\) because
the first three paid rows already impose a three-dimensional
upper bound.

## The kernel certificate

The mean kernel on \(W\) has dimension one. By the affine
statement there are real \(\alpha,\beta\) for which
\begin{equation}
 \mathbf k\coloneqq\mathbf h-\alpha\mathbf g-\beta X\mathbf g
 \tag{2}
\end{equation}
has zero mean. Its second old value is
\(h_2=(a-1)/2\ne0\) because \(g_2=0\) and \(a\ne1\).
It is of length at most three, so \(X\mathbf k\) is also
in \(W\), with zero mean. Hence \(X\mathbf k=a\mathbf k\):
the kernel is supported at the repeated site \(a\).
Also
\[
 W=\operatorname{span}\{\mathbf g,X\mathbf g,X^2\mathbf g,\mathbf k\}.
\]
Its old rank three implies \(g_3\ne0\); otherwise every
vector of this basis would vanish in the third old coordinate.
The usual second old row gives \(a^2-4a+2=0\).

For either of the two old sites \(c=1,b\), the mean on
\(W\) at \(c\) equals the old read at \(c\) times
\(\rho_c=u_c/g_c\). One has \(\rho_c\ne1\): if equality
held the two linear functionals would also agree on the
five clock monomials, and hence everywhere, contradicting
the nonzero fresh share. For an old-null input of model \(K\)
its mean at \(c\) is accordingly \((1-\rho_c)K(c)\).
Its zero-model means form the line of \(Q(X)\mathbf u\),
where
\begin{equation}
 Q\coloneqq(X-1)(X-b).
 \tag{3}
\end{equation}
Indeed the vanishing old coordinates \(1,b\) force the
two roots on the quadratic mean numerator, and \(\mathbf k\)
clears the old value at \(a\).

This evaluation and zero-model line argument in fact
works whenever the nonzero-\(M\mathbf g\) kernel is supported
at a single **nonfirst** old label. In the present claim
(2) proves exactly that. No assertion is made when the kernel
does not have such support.

## The same endpoint rows as before

The normalized terminal mean unit vector has the model
\(R_T\) from the five-moment system of the sparse terminal
proof. Thus either \(T=1\) or \(R_T(1)=0\), and either
\(T=b\) or \(R_T(b)=0\). For \(T=1\) there are four quartic
root intervals for the other site. The two roots of the
quadratic \(R_T(1)=0\) each allow \(b=T\), or one of the
three cubic roots of \(R_T(X)/(X-1)\). These give 12
enclosed \((b,T)\) pairs.

If the penultimate label \(\tau\) is outside \(1,b\),
its model is \(QH\) with \(H\in\mathcal P_2\). The
unit mean at \(\tau\) cannot lie on the zero-model mean
line (which is nonzero at all four nonlabelled sites).
The five paid moment rows give
\begin{equation}
 \mathcal D_T(QH)\coloneqq
    \mathcal M((X-T)(J(QH)-QH))=0 .
 \tag{4}
\end{equation}
This follows since the grouped primitive changes that unit
mean only at \(T\). If \(T\in\{1,b\}\), use the three
other nonlabelled sites excluding \(\tau\). On them
\(D_iH(x_i)\) is constant by (3). More precisely, subtract the
clock evaluation of \(QH\) and use the zero-model line;
both distinguished old values of the model are zero.
Their cardinal moments under \(\mathcal M(Q(X)(X-\tau)\cdot)\)
then give
\(\mathcal M(Q(X)(X-\tau)H)=
\mathcal M(XQ(X)(X-\tau)H)=0\).
The three necessary rows on \(H\) are dependent, giving the
same quadratic in \(\tau\) as in the sparse terminal proof.

If \(T\notin\{1,b\}\) and \(\tau\notin\{1,b\}\), apply the
two-site version of that argument to the terminal and
penultimate models divided by \(Q\), excluding both endpoint
clocks. Their models are independent: a two-coordinate
mean cannot lie on the four-site line. Thus the rows
\(\mathcal M(Q(X)(X-T)(X-\tau)\cdot)\) and
\(\mathcal D_T(Q\,\cdot)\) on \(\mathcal P_2\) are
proportional. The same separated minor as in the sparse
terminal proof fixes at most one such \(\tau\).

The six distinguished-terminal pairs have at most three
penultimate sites each (the other distinguished site and
two quadratic roots). The six other pairs also have at most
three each (the two distinguished sites and one normalized
minor root). The replay separates every root and excludes
\(2-\sqrt2,2+\sqrt2\) from both endpoint slots.

## An optional first-two-row consequence

For \(K\in\mathcal P_3\), clear the first and third old values
of \(K\) using \(\mathbf g,X\mathbf g\), and the middle old
value with the length-three \(\mathbf k\). The resulting
model mean is
\[
 \mathbf F(K)=EK-\mathbf u\,E L_K,\qquad
 L_K=\operatorname{Interp}_{1,b}\bigl(K(1)/g_1,K(b)/g_3\bigr).
\]
The primitive of this corrected input costs at most four.
Thus the difference \(S\mathbf F(K)-\mathbf F(JK)\)
lies on the line (3), exactly as an old-null zero-model
vector. If a distinguished site \(z\in\{1,b\}\) is the first
live clock, its line entry vanishes and the two choices
\(K=1,X\) would require both \(z-1=0\) and \(z^2/2-z=0\).
This is impossible because \(\rho_z\ne1\). If \(z\) is
second live after \(y\), take \(K=(X-y)Q\). Its corrected
mean vanishes at \(y,z\), and the line vanishes at \(z\).
Thus \(J(XQ)(z)-yJQ(z)=0\). The exact terminal enclosures
separate \(JQ(z)\) for either distinguished \(z\), so the
first clock is uniquely determined in this case.

**Replay.** Run the sibling `sdirk16-nonsparse-terminal.py`
with assertions enabled. It reuses the existing sparse
terminal provider, including its sealed head and generic
penultimate moment functions; there are no duplicated root
or moment data. Standalone elapsed time was 3.11 seconds.
This is an exact clock reduction, not Lean certification,
tap uniqueness, existence, or a new global stage bound.

## Both endpoints outside the distinguished labels are impossible

**Result.** Keep the real, fixed-head, causal three-port
hypotheses and the nonzero-mean singleton subcase
\(M\mathbf g\ne0,\ g_2=0\) of the
terminal reduction above.
If the old clocks are \(1,a,b\), neither \(T\) nor \(\tau\)
equals \(a\), and it is impossible for both endpoints to
be outside the distinguished pair \(1,b\). The cases with
one or two distinguished endpoints are not treated here.
This is a chart exclusion, not a stage lower bound.

## The remaining early placements

For the six terminal–penultimate pairs under consideration and
either root \(a=2\pm\sqrt2\), the five distinct prescribed
clocks \(1,b,a,T,\tau\) determine the sixth clock \(w\) by
\(\mathcal M(XB_5)/\mathcal M(B_5)\). The replay separates
the cardinal divisor and all clock differences.

Write \(Q=(X-1)(X-b)\). The first live clock \(y\) cannot
be \(1\) or \(b\) by the previous transport argument, so
\(y=a\) or \(w\). If a distinguished site \(r\) is second
live, apply the paid cubic transport to
\(K=(X-y)Q\). Its early evaluations vanish and the
one-dimensional zero-model mean has zero \(r\)-coordinate.
The necessary \(J(XQ)(r)-yJQ(r)=0\) separates in every
case. Thus the first two live clocks are \(y,z\), the two
orders of \(a,w\). The third live clock is now a
distinguished label \(r\in\{1,b\}\).

## Remove both unknown mean scales without fitting taps

Use \(D_x=\mathcal M(B_6/(X-x))\) and write
\(u_x=\lambda/D_x\) for the nonzero mean profile. Define
\begin{equation}
 \ell_1(X)\coloneqq (X-b)/(1-b),\qquad
 \ell_b(X)\coloneqq (X-1)/(b-1),\qquad
 A\coloneqq\lambda/g_1,\quad B\coloneqq\lambda/g_3 .
 \tag{1}
\end{equation}
For any \(K\) of degree at most three, its old-null
representative has mean
\begin{equation}
 F(K)_x=K(x)-
   \frac{A\ell_1(x) K(1)+B\ell_b(x)K(b)}{D_x}.
 \tag{2}
\end{equation}
The same representative formula is valid for degree four
using the line ambiguity, and
\(S\mathbf F(K)-\mathbf F(JK)\) lies on the line
\((X-1)(X-b)\mathbf u\) for cubic \(K\).
This follows by clearing old values with
\(\mathbf g,X\mathbf g,\mathbf k\) through length three
and taking one primitive, using the actual size-five
\(P,YP\) source and the five paid moment rows. In
particular the cubic input plus primitive stops at word
length four; no statement on the zero-model mean of a
length-five word is used.

At the distinguished third row \(r\), that line vanishes.
The only two earlier taps must produce
\((1-\rho_r)\mu_r(K)\), where \(\mu_r(K)=(JK)(r)-K(r)\)
and \(\rho_r=u_r/g_r\ne1\). Thus as functionals on
\(\mathcal P_3\), \(\mu_r\) is a combination of the two
rows \(F(\cdot)_y,F(\cdot)_z\). Take its four Lagrange
coefficients \(c_y,c_z,c_1,c_b\) at the nodes \(y,z,1,b\).
Since the coefficient of evaluation at \(y\) in
\(F(\cdot)_y\) is one and in \(F(\cdot)_z\) is zero, and
vice versa for \(z\), the two row coefficients are
exactly \(c_y,c_z\). Comparison at the other two nodes
therefore gives, with
\begin{equation}
 d_t\coloneqq c_y \ell_t(y)D_z+c_z\ell_t(z)D_y
 \qquad(t=1,b),
 \tag{3}
\end{equation}
\[
 d_1 A+c_1D_yD_z=0,\qquad d_b B+c_bD_yD_z=0 .
\]
No division by either \(d_t\) is needed.

Finally take \(K=(X-y)Q\) again. Its mean at \(y\) is
zero, so the strict second tap contributes nothing.
Eliminate the same one-dimensional correction between
the first and second rows. The resulting equation is
\(E_0+E_1A+E_bB=0\), with
\begin{equation}
 \begin{aligned}
 E_0&\coloneqq -D_yQ(z)\mu_y(K)+D_zQ(y)\mu_z(K),\\
 E_t&\coloneqq [Q(z)\ell_t(y)-Q(y)\ell_t(z)](JK)(t)
       \qquad(t=1,b).
 \end{aligned}
 \tag{4}
\end{equation}
The three linear equations now give the single necessary
determinant
\begin{equation}
 E_0d_1d_b-D_yD_z(E_1 c_1d_b+E_b c_bd_1)=0 .
 \tag{5}
\end{equation}
This does not reconstruct a strict tap or even assume
that the two scales can be solved individually.

The replay `sdirk16-nonsparse-both-fresh.py` uses the
existing nonsparse terminal provider. It checks 48
second-root cuts and all 48 third-root determinants (5).
Their minimum separated absolute bounds are
\(0.413625612357\) and \(0.000000960364\), respectively,
in the indicated normalizations. Python assertions are
required. The complete exact replay took 3.39 seconds.
