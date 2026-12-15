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

## A single fresh endpoint is impossible

**Result.** Keep the real, fixed-head, causal three-port chart
and the assumptions \(M\mathbf g\ne0,\ g_2=0\) of the
nonsparse terminal reduction above. If the old clocks are \(1,a,b\),
the live endpoints \(T,\tau\) cannot consist of one site
from \(1,b\) and one genuinely fresh site. Combined with
the both-fresh exclusion, this leaves both endpoints
distinguished. It is not an unrestricted sixteen-stage result.

The same filter covers either endpoint chronology. Normalizing
the distinguished endpoint fixes one output correction scale.
Two cubics remove the other scale from the first-two-row
test, and their divided differences give a projection of degree
three, two, or one. The final test restores the omitted scale
by elimination, without fitting a lower-triangular matrix.

## The scale determined by an endpoint

Write \(r\) for the distinguished endpoint, \(s\) for the
other of \(1,b\), and \(e\) for the genuinely fresh endpoint.
Thus the fixed live sites are \(r,s,a,e\), and the two free
clocks are \(t,w\). Keep the live hull \(B_6\), its cardinal
numerators \(D_x\), and the zero-model line \(Q(X)\mathbf u\),
where \(Q=(X-r)(X-s)\) and \(u_x=\lambda/D_x\).
For \(j=r,s\) let \(\ell_j\) be the two affine Lagrange
polynomials at \(r,s\), and put
\(\delta_j=\lambda/g_j\), where \(g_j\) here is the value
on the corresponding **old** row. For a model \(K\) write
\begin{equation}
 F(K)_x\coloneqq K(x)-
 \frac{\delta_r\ell_r(x)K(r)+\delta_s\ell_s(x)K(s)}{D_x}.
 \tag{1}
\end{equation}
An old-null cubic has this representative through length
three, clearing old values with \(\mathbf g,X\mathbf g,\mathbf k\).
The primitive costs one letter. The resulting relation
\(S\mathbf F(K)-\mathbf F(JK)\in\mathbb R Q(X)\mathbf u\)
is therefore paid by the genuine size-five \(P,YP\) sources.
No transport rule for a length-five zero-model vector is used.

Let \(P_r\) be the model of the normalized mean unit at the
endpoint \(r\). If \(T=r\), then \(P_r=R_r\). If \(\tau=r\),
then \(P_r=R_r+kV_T\), with \(k\) determined by \(P_r(s)=0\);
the replay separates \(V_T(s)\). Here \(V_T\) has ordinary
moments \(0,0,0\) and primitive moments \(1,T\).
Evaluating \(P_r\) in its own mean coordinate, where the
old-null zero-model line vanishes, gives
\begin{equation}
 \delta_r\coloneqq D_r-\frac{B_6'(r)}{P_r(r)} .
 \tag{2}
\end{equation}
The denominator is separated in every endpoint fiber.
This is the only scale fixed in advance.

The first live clock \(y\) cannot be distinguished. If the
second is \(s\), the transport on \((X-y)Q\) determines
\(y=J(XQ)(s)/JQ(s)\). It differs from the four fixed sites
in all the enclosed cases, hence determines the other free
clock by scalar precision. On \(\mathcal P_2\) let
\(c_y,c_r,c_s\) be the coefficients of
\(\mu_s=E_s(J-I)\) in the Lagrange evaluations at \(y,r,s\).
The second row requires \(\mu_s\) to be proportional to
\(F(\cdot)_y\); compare its coefficients at \(y,r\) to obtain
\[
 c_rD_y+c_y\delta_r\ell_r(y)=0 .
\]
This separates all 48 such cases.

## Cubics that remove the unknown scale

For the remaining cases let \(y,z\) be the first two
nonlabelled clocks. Choose \(K_i=(X-s)f_i\) with
\begin{equation}
 f_1\coloneqq X-s/3,\qquad f_2\coloneqq X^2-s^2/6,\qquad
 p_i\coloneqq f_i-JK_i/(X-s).
 \tag{3}
\end{equation}
The quotients are actual polynomials:
\(JK_1=X(X-s)^2/3\) and
\(JK_2=X(X-s)^2(3X+2s)/12\). Thus
\(K_i(s)=JK_i(s)=0\), so the other scale
\(\delta_s\) is absent from both early rows.
For \(x=y,z\) define
\begin{equation}
 G_x(f)\coloneqq
   \frac{D_x f(x)-\delta_r f(r)}{x-r},\qquad
 \Delta(f)\coloneqq\frac{G_z(f)-G_y(f)}{z-y}.
 \tag{4}
\end{equation}
Then \(D_xF(K_i)_x/Q(x)=G_x(f_i)\), and the same
formula with \(p_i\) holds for the difference of model
and primitive means. Eliminate the first-row line
coefficient using the ratio \(Q(z)D_y/(Q(y)D_z)\).
The strict second tap has one coefficient common to both
choices of \(i\); eliminating it gives
\begin{equation}
 G_y(f_1)\Delta(p_2)-G_y(f_2)\Delta(p_1)=0 .
 \tag{5}
\end{equation}

To project (5), evaluate the quotients by their exact divided
differences, not numerically by subtracting equal-site rows.
Put \(W=B_6/((X-r)(X-y)(X-z))\) and
\[
 U=\mathcal M(W),\quad V=\mathcal M((X-r)W),\quad
 Z=\mathcal M(X(X-r)W),\quad W_r=W(r)/P_r(r).
\]
From (2) and the cardinal hulls,
\begin{equation}
 \begin{aligned}
 G_y(f)&=(Z-zV)f[y,r]
    +[\mathcal M(XW)-zU-(r-z)W_r]f(r),\\
 \Delta(p)&=Zp[y,z,r]+V[p[y,r]-yp[y,z,r]]+(U-W_r)p(r).
 \end{aligned}
 \tag{6}
\end{equation}
The bracketed multiple of \(V\), for a cubic \(p\), is
\(p_1+r p_2+(r^2-yz)p_3\), with ordinary spatial coefficients
\(p_j\). This is useful when \(y\) is a free clock.

## Small exact norms

Let \(m_j=\mathcal M(X^j B_4)\), where \(B_4\) is the hull
of \(r,s,a,e\). Scalar precision gives
\[
 tw=\alpha h-\beta,\qquad h=t+w,\quad
 \alpha=m_1/m_0,\quad\beta=m_2/m_0.
\]
The replay separates \(m_0\). The three possible patterns are
\((y,z)=(a,t),(t,a),(t,w)\); names \(t,w\) are freely
interchangeable. In each pattern the four expressions in
(6) used in (5) are bilinear in \(t,w\). If one early clock
is \(a\), \(W\) contains only the other free clock, and
the displayed formula for the multiple of \(V\) gives
bilinearity even in the cubic case. If both are free,
\(W\) is fixed. Substitute \(tw=\alpha h-\beta\) and
\(w=h-t\); this gives affines in \(h,t\). Reduce the
quadratic determinant modulo \(t^2-ht+\alpha h-\beta\)
to \(A_0(h)+A_1(h)t\). Its norm is
\begin{equation}
 P(h)\coloneqq A_0^2+hA_0A_1+(\alpha h-\beta)A_1^2 .
 \tag{7}
\end{equation}
This is a polynomial of degree at most four and uses no
cardinal divisor that could vanish as \(h\) varies.

In fact its degree is at most \(3,2,1\), respectively,
in the three patterns. As \(|h|\) grows, one free root
is \(h-\alpha+O(1/h)\) and the other is
\(\alpha+O(1/h)\). The large root \(x\) has
\(D_x=m_1-m_0 x_{\rm small}=O(1/h)\). If \(y\) is large,
(4) gives \(G_y(f_i)=O(1)\), while
\(G_y(p_i),G_z(p_i)=O(h)\) and therefore
\(\Delta(p_i)=O(1)\). If \(z\) is large, then
\(G_y(f_i)=O(h)\) and \(\Delta(p_i)=O(1)\) by the
divided difference in (4). If neither early clock is
large, all four expressions in (5) are \(O(h)\).
For the product over the two choices of the free root,
these give \(O(h^3),O(h^2),O(h)\). Thus the exact degree
drops hold before any interval computation.

## The final equation without a tap

After lifting a covered \(h\) to its two real distinct
clocks, use the full first-two equations. Define the
known part of the first coordinate by
\[
 A(K)=D_yK(y)-\delta_r\ell_r(y)K(r)
\]
and write their eliminated form as
\[
 E(K)+\delta_s C(K)
  =k_0\,[A(K)-\delta_s\ell_s(y)K(s)] .
\]
Here \(E(K)\) is the difference of the two known
mean-minus-primitive rows weighted by \(Q(z),-Q(y)\)
and their respective \(D_y,D_z\), and
\(C(K)=[Q(z)\ell_s(y)-Q(y)\ell_s(z)]\mu_s(K)\).
For a selected \(K_i\) in (3), put \(f=A(K_i),e_0=E(K_i)\),
so \(e_0=k_0f\). Take \(K_3=X-s\), \(K_4=1\), and
\(N=e_0 A(K_3)-fE(K_3)\).
Since \(K_3(s)=0\), one has \(N=f C(K_3)\delta_s\).
Substitution into the equation for \(K_4\) gives
\begin{equation}
 [fE(K_4)-e_0A(K_4)]\, fC(K_3)
       +N[f C(K_4)+e_0\ell_s(y)]=0 .
 \tag{8}
\end{equation}
This is necessary without division by \(f\), \(C(K_3)\),
or either unknown. The replay checks both choices of \(i\)
and uses the larger separated bound.

**Exact replay.** Run `sdirk16-nonsparse-one-fresh.py`
with assertions enabled. It uses the original sealed head
and a verified radius-\(2^{-300}\) re-enclosure; the finite
endpoint families are recalculated in that enclosure. Besides
the 48 distinguished-second tests, the full real covers and
clock lifts give \(106,56,48\) tests of (8) for the three
patterns, all separated. The respective uniform residual
bounds for the distinguished and other second-row tests are
\(2^{-17}\) and \(2^{-28}\) in these normalizations.
Standalone replay completed in 3.25 seconds.

## Both distinguished endpoints are impossible

**Result.** Keep the real fixed-head causal three-port chart
and \(M\mathbf g\ne0,\ g_2=0\) from the nonsparse terminal
reduction above. No tableau in this chart can have the two
distinguished labels \(1,b\) as its terminal and penultimate
clocks, in either order. Together with the one-fresh and
both-fresh exclusions, this closes the specified
**nonzero-mean, \(g_2=0\)** chart. It does not address the
unrestricted sixteen-stage problem or the general case
\(M\mathbf g\ne0,\ g_2\ne0\).

The two labelled endpoints determine the two mean correction
scales. One tap-free primitive relation and two proportionality
relations then suffice. Regardless of the early placement of
the second old clock, only cubic one-variable projections
remain.

## A shared divided-difference row

Use \(r=T,\ s=\tau\), so \(\{r,s\}=\{1,b\}\).
Let \(P_r=R_T\), and \(P_s=R_\tau+kV_T\) be the models of
the normalized terminal and penultimate mean units. Determine
\(k\) from \(P_s(r)=0\), with \(V_T(r)\ne0\) in the replay.
For \(j=r,s\), let \(\ell_j\) be the affine Lagrange polynomial
at \(j\) among \(\{r,s\}\). As in the one-fresh proof,
let \(D_x\) be the live cardinal numerator and \(B_6\) the
live hull. At both distinguished endpoints the zero-model
line vanishes, so the own-coordinate normalizations give
\begin{equation}
 \delta_j\coloneqq D_j-\frac{B_6'(j)}{P_j(j)}
 \qquad(j=r,s).
 \tag{1}
\end{equation}
The replay separates all endpoint model divisors.

The first two live clocks \(y,z\) are now both nonlabelled:
\(r,s\) occupy the last two slots. Put \(Q=(X-r)(X-s)\),
\(W_2=B_6/((X-r)(X-s)(X-y)(X-z))\), and \(W=QW_2\).
For a polynomial \(K\) of degree at most four let \(H_K\)
be the quotient in its Euclidean division by \(Q\), and put
\(c_r(K)=K(r)/(r-s)\), \(c_s(K)=K(s)/(s-r)\).
Define the linear moment rows
\begin{equation}
 \mathcal N_j(F)\coloneqq\mathcal M(F)-F(j)/P_j(j)
 \quad(j=r,s),\qquad A_0\coloneqq\mathcal M(W),\quad
 A_1\coloneqq\mathcal M(XW).
 \tag{2}
\end{equation}
For \(x=y,z\), set \(\Psi_x(K)=D_x F(K)_x/Q(x)\),
where \(F\) is the old-null model mean from the singleton
transport. For example, the \(\delta_r\) term after division
is \((D_y-\delta_r)/(y-r)=
\mathcal N_r((X-s)(X-z)W_2)\) by (1). Thus
\begin{equation}
 \begin{aligned}
 \Psi_y(K)&=(A_1-zA_0)H_K(y)
    +c_r(K)\mathcal N_r((X-z)(X-s)W_2)
    +c_s(K)\mathcal N_s((X-z)(X-r)W_2),\\
 \Xi(K)&\coloneqq\frac{\Psi_z(K)-\Psi_y(K)}{z-y}\\
 &=A_1H_K[y,z]+A_0\bigl(H_K(y)-yH_K[y,z]\bigr)
    +c_r(K)\mathcal N_r((X-s)W_2)
    +c_s(K)\mathcal N_s((X-r)W_2).
 \end{aligned}
 \tag{3}
\end{equation}
Here \(H_K[y,z]\) is the ordinary divided difference.
For the quadratic \(H_K=h_0+h_1X+h_2X^2\), its bracket
in the \(A_0\) term is \(h_0-h_2yz\).
This polynomial form also makes sense at equal arguments;
the actual live clocks are distinct throughout.

The paid size-five \(P,YP\) sources and the singleton
correction through length three give
\(S\mathbf F(K)-\mathbf F(JK)\) on the one-dimensional
zero-model mean line for every cubic \(K\). The primitive
costs one letter, not two. The first two rows of this
identity say that \(\Xi((J-I)K)\) is proportional to
\(\Psi_y(K)\) as a functional on the cubics. No higher-order
transport claim is needed.

Write \(\mu=J-I\) and \(D_y=A_1-zA_0\). In particular,
\(\Psi_y(Q)=D_y\), and \(\Psi_y(XQ)=yD_y\). Thus the
following three expressions must vanish:
\begin{equation}
 \begin{aligned}
 L&\coloneqq\Xi(\mu(XQ))-y\Xi(\mu Q),\\
 N_1&\coloneqq D_y\Xi(\mu1)-\Psi_y(1)\Xi(\mu Q),\\
 N_X&\coloneqq D_y\Xi(\mu X)-\Psi_y(X)\Xi(\mu Q).
 \end{aligned}
 \tag{4}
\end{equation}

## When the old clock \(a\) is first or second

Let \(t\) be the other early clock, and write
\(W_2=X^2-hX+p\). The two unknown coefficients \(h,p\)
are constrained linearly by scalar precision and \(L=0\).
With \(m_i=\mathcal M(X^i Q(X-a)(X-t))\), denote by
\(L_i\) the value of \(L\) when \(W_2=X^i\).
The equations are \(m_2-m_1h+m_0p=0\) and
\(L_2-L_1h+L_0p=0\). Put
\begin{equation}
 d\coloneqq m_0L_1-m_1L_0,\quad
 n_h\coloneqq m_0L_2-m_2L_0,\quad
 n_p\coloneqq m_1L_2-m_2L_1 .
 \tag{5}
\end{equation}
If \(d=0\), both numerators must vanish. The replay
separates at least one in each covered singular box.
Otherwise replace \(W_2\) in (3) by the scaled hull
\(dX^2-n_hX+n_p\). The last two requirements in (4)
give two polynomial cuts in \(t\).

Here is the exact reason these cuts are **cubic**, despite
the uncondensed determinant. For each \(W_2=X^i\),
\(\Xi(\mu(Q))\) is independent of \(y,z\), since its
quotient by \(Q\) is affine. The quotient of \(\mu(XQ)\)
has leading spatial coefficient \(1/4\).
If \(y=a\), the coefficient of \(t\) in \(L_i\) is
\(\mathcal M(X^i Q(X-a))/4\); adding \(m_i/4\) to
\(L_i\) makes it constant and leaves (5) unchanged.
The scaled hull has coefficient growth \(O(t)\).

If instead \(z=a,\ y=t\), every \(L_i\) is affine,
so the scaled hull has coefficient growth \(O(t^2)\).
In both cases the scaled hull itself satisfies the scalar
constraint and \(L=0\) identically, by (5).
In the first case \(D_z=O(1)\) by the scalar constraint;
in the second case \(D_y=O(t)\). To see both statements,
for the variable early label omit its factor \(X-t\)
from the full hull. If the moment of the resulting
degree-five hull is \(D_t\), scalar precision gives
\(tD_t\) equal to its first moment, so \(D_t\) grows one
degree slower than the scaled hull coefficients.

For \(y=a,z=t\), the first-row expressions
\(D_y,\Psi_y(1),\Psi_y(X)\) are at most \(O(t^2)\).
In (3), the only potentially quadratic term of
\(\Xi(\mu K)\) for a fixed cubic \(K\) is proportional to
\(t(A_1-a A_0)=t D_z\); hence \(\Xi(\mu K)=O(t)\).
For \(y=t,z=a\), \(D_y=O(t)\), both \(\Psi_y(1),\Psi_y(X)\)
are \(O(t^2)\), and \(\Xi(\mu K)=O(t^2)\) by the same
coefficient calculation with \(tD_y\) instead. Moreover,
\(L=0\) gives \(\Xi(\mu Q)=\Xi(\mu(XQ))/t=O(t)\).
Thus in either pattern both final cuts have degree at most
three. This is an algebraic degree bound, not a numerical
leading-coefficient decision.

The replay covers the linear/quadratic \(d\), giving
22 singular cuts. It covers the first cubic in (4) and
separates the second on all 50 projected boxes.

## When \(a\) is third or fourth

Now \(W_2=(X-a)(X-w)\) for the remaining free clock \(w\).
In (3), for each of \(K=1,X,Q\) the quotient of \(\mu K\)
by \(Q\) has degree at most one, so
\[
 f=\Xi(\mu1),\qquad g=\Xi(\mu X),\qquad c=\Xi(\mu Q)
\]
are affine functions of \(w\), independent of \(y,z\).
The quotient of \(1\) or \(X\) by \(Q\) itself is zero.
Thus \(\Psi_y(1)=u_1-zv_1,\ \Psi_y(X)=u_X-zv_X\),
with the four coefficients also affine in \(w\). The
last two equations in (4) become
\[
 A_1 f-c u_1=z(A_0f-cv_1),\qquad
 A_1 g-c u_X=z(A_0g-cv_X).
\]
Their determinant has the exact factor \(c\). The
remaining polynomial is the cubic
\begin{equation}
 A_1(gv_1-fv_X)+A_0(fu_X-gu_1)+c(u_1v_X-u_Xv_1).
 \tag{6}
\end{equation}
This is necessary even if \(c=0\): then both \(f,g\)
must vanish, since the actual \(D_y\) is nonzero.
No root of the factor \(c\) has been silently dropped.

The replay covers (6), recovers \(z\) from a separated
coefficient of one of the two linear equations, and
completes \(y\) by scalar precision on the five known
distinct clocks \(r,s,a,w,z\). All 36 projected boxes
lift with these guards, and all 36 fail the original
tap-free equation \(L=0\) in (4). The relative order of
\(a,w\) is immaterial once they are the third and fourth
clocks.

**Replay.** Run `sdirk16-nonsparse-both-distinguished.py`
with assertions enabled. It shares the one-fresh provider's
sealed head and endpoint models. The 22 singular cuts,
50 early-\(a\) regular cuts, and 36 late-\(a\) cuts have
absolute lower bounds \(2^{-14},2^{-41},2^{-9}\) respectively
in their replay normalizations. The complete exact replay
took 3.86 seconds. All constructions here are clock-only
necessary conditions with independently checkable arithmetic;
no physical strict taps are fitted, and no Lean or global
stage-bound claim is made.

The [paid third-old kernel](SDIRK16-THIRD-OLD-KERNEL.md) changes the
distinguished pair and gives separate endpoint restrictions when the
second old defect is nonzero. It does not cover all such tableaux.

For the [complementary old pair without an early mean kernel](SDIRK16-COMPLEMENTARY-OLD-PAIR.md),
the endpoint and first-row conditions exclude the masked cases and
constrain the unmasked case by a polynomial. This is not a closure
of the unmasked case or of the other old-pair family.
