# All five seen: eliminate the first positive score at physical thirteen

**Result.** In the normalized real strict nineteen-stage ordinary rooted
ERK12 protected aligned full-spread two/five, zero-marker, two-layer,
rank-two \(L_3\) chart with six clean effective heads, one dirty effective
head, and active \(AU\) on scores, suppose all five positive clean raw
mates precede the first positive score. There cannot be exactly one
of the two extra raw rows before the first score. This is the literal
first-score-13 branch. The two-extras-late first-score-12 branch is
not part of this result.

The actual positive normalization and \(h\)- and \(s\)-structure are those of
the [one-dirty axes theorem](../erk12-nineteen-protected-two-five-zero-marker-one-dirty-axes/README.md)
and the [two late low adjoints](../erk12-nineteen-protected-two-five-zero-marker-one-dirty-third-score/README.md#2-the-original-low-adjoints-on-those-four-rows).
The [physical \(q/u\) ingress](../erk12-nineteen-protected-two-five-zero-marker-one-dirty-active-q-u-earliest/README.md)
puts all five first dirty representatives by row 8, the original origin
being row 1. The first score therefore follows these six rows, five
positive raw mates and exactly one extra. The remaining two raw types
are the unweighted clean origin mate (reflected clock 1) and the later
dirty peer (possibly reflected clock 0). Both extras have \(b=0,s\ne0\);
their distinct clocks are outside the five fixed reflected interior
labels \(\mathcal X\). Write \(\theta\) for the late extra's reflected clock
and \(x\in\mathcal X\) for the reflected clock of the actual first
positive score, at physical 13. The literal terminal has \(Y=0,s=0\).
The scores \(b_y>0\) and the clean mates at each \(y\in\mathcal X\)
have nonzero \(s\). Physical 11 and 12 can only be positive raw
mates or the early extra.

## 1. Two original support cuts

Write \(Y=1-C\) on the tableau, \(P_d\) for scalar polynomials of degree
at most \(d\), \(Jf(Y)=\int_0^Y f(X)\,dX\), and put
\[
 T(Y)=\prod_{y\in\mathcal X}(Y-y),\qquad
 V_y=-\frac{s_y(y-\theta)}{b_y},\qquad
 \ell_i(f)=\sum_{y\in\mathcal X}\frac{y^i f(y)}{V_y T'(y)},\qquad
 m_j=\ell_0(Y^j).
\]
Here \(s_y,b_y\) denote the scored reads, so \(V_y\ne0\). For
\(\rho\in YP_3\) use \(b\rho(Y)+sP(Y)\), with \(P\in P_3\),
genuinely paid for all old profiles through rooted grade seven
(size minus one). Namely, \(sP_3=\operatorname{Ann}E_7\) and multiplying
an ordinary grade-seven profile by degree at most four is still paid.
Its actual advance is \(bJ\rho(Y)+sQ(Y)\), \(Q\in P_4\).
This follows from Fubini against each genuine grade-six model of an
old profile: ordinary unary extension integrates the profile forward,
so the original row advance integrates the density from the reflected
origin. The separate \(bJ\rho(Y)\) has total grade at most \(6+5=11\);
the residual lies in \(W=\operatorname{Ann}E_6=sP_4(Y)\).
These are original tableau rows, not ordinary order of any prefix.

For support through physical 13 we require \(P=(Y-\theta)R\)
with \(R\in P_2\), and \(\rho(y)/V_y=R(y)\) on the four scores
\(y\ne x\) which are still later. The terminal is automatically zero.
Interpolation on the four later scores gives the single condition
\[
                  (\ell_1-x\ell_0)(\rho)=0 .
\]
This is a nonzero functional on \(YP_3\): anchored evaluation there
onto the four nonzero distinct clocks is an isomorphism, and each
coefficient of their interpolation test is nonzero. Strictness of the
advance removes physical 13 itself. Thus \(Q\) has the root \(\theta\)
and \(J\rho(y)/V_y\) on all five scores interpolates in \(P_3\).
Consequently \(\ell_0\circ J=\gamma(\ell_1-x\ell_0)\) on \(YP_3\)
for some real \(\gamma\), which gives
\[
          ((j+1)\gamma-1)m_{j+1}=(j+1)\gamma x m_j
                             \quad(1\le j\le4).                \tag{1}
\]
For support through physical 12 all five scores are omitted;
\(\rho(y)/V_y\in P_2\) is now equivalent to
\(\ell_0(\rho)=\ell_1(\rho)=0\). Similarly, at any cutoff below,
a positive last retained raw mate \(\delta\) with nonzero \(s\)
forces \(J\rho(\delta)=0\) by applying strictness first to that raw
row in the advance, then reading its still omitted scored partner.
A last raw extra forces its reflected clock to be a root of the
advance correction, since its actual \(b=0,s\ne0\).

## 2. Physical 12 is the early extra

Let its clock be \(\tau\notin\mathcal X\), \(\tau\ne\theta\), and
define \(n_j=\ell_\tau(Y^j)\) using
\[
                \ell_\tau(f)=\sum_{y\in\mathcal X}
                         \frac{f(y)}{(y-\tau)V_yT'(y)}.
\]
The advance from cutoff 12 has both correction roots \(\theta,\tau\).
Its quotient after these factors interpolates in \(P_2\) at all
five scores. Hence \(\ell_\tau\circ J\) vanishes on the common kernel
of \(\ell_0,\ell_1\). Through physical 11 the initial correction has
the additional root \(\tau\), equivalent to \(\ell_\tau(\rho)=0\)
on that same kernel, by the interpolation value at \(\tau\).
Physical 11 is a positive raw mate at some \(\delta\in\mathcal X\).
Therefore there are real \(A,B\) with
\[
 n_{j+1}=(j+1)(A m_j+B m_{j+1}),\qquad n_{j+1}=m_j+\tau n_j,
\]
and the vector with entries \(\delta^{j+1}/(j+1)\), \(j=1,\ldots,4\),
belongs to the span of the three component vectors
\((m_j),(m_{j+1}),(n_j)\). These assertions also cover dependent
moment functionals: a functional vanishing on a common kernel
lies in their span.

If \(\gamma=0\), equation (1) gives \(m_2=\cdots=m_5=0\);
then \(n_3=n_4=n_5=0\). For \(\tau\ne0\) we also get \(n_2=0\),
and for \(\tau=0\) we have \(n_j=m_{j-1}\). In either case the
three vectors cannot span the four strictly nonzero components
of \(J_\delta\). Now set \(z=1/\gamma\). Then
\(m_j=(j+1-z)m_{j+1}/[(j+1)x]\), so
\(n_{j+1}=((j+1)A'+B')m_{j+1}\) for fixed \(A',B'\).
If \(\tau\ne0\), \(n_j\) is also a componentwise multiple of
\(m_{j+1}\); all \(m_2,\ldots,m_5\) are therefore nonzero.
Comparison of the two expressions for \(n_j\) gives
\[
 (j+1)x[(j+1)A'+B']=(j+1-z)[1+\tau(jA'+B')]
                                 \quad(j=2,3,4).
\]
This is a polynomial identity of degree at most two in \(j\).
The leading coefficient forces \(A'=0\) since \(x\ne\tau\).
Its other coefficients force \(xB'=1+\tau B'=0\) since \(z\ne0\),
a contradiction. If \(\tau=0\), then \(n_j=m_{j-1}\). The
\(j=2\) component of \(J_\delta\) forces the first nonzero moment
among \(m_1,\ldots,m_5\) to be at most \(m_3\). Equation (1)
propagates any nonzero \(m_j\) to \(m_{j+1}\). Thus at least three
of the \(m_{j+1}\) are nonzero, so
\[
                 j+1-z=(j+1)x[(j+1)A'+B']
\]
is again a quadratic identity. Evaluation at \(j=-1\)
contradicts \(z\ne0\). No division by either extra clock was made
in the branches where it is zero.

## 3. Physical 12 is a positive raw mate

Write its clock \(\delta\in\mathcal X\). Its true last-raw test
gives \(J_\delta\in\operatorname{span}(\ell_0,\ell_1)\) on \(YP_3\).
Again \(\gamma=0\) would leave zero components in this span.
With \(\gamma\ne0\), use (1) to write
\[
                      \delta^{j+1}=(D_0+D_1j)m_{j+1}
                                      \quad(j=1,2,3,4).
\]
Every \(m_{j+1}\) is now nonzero. Consecutive equations yield
\[
 \delta((j+1)\gamma-1)(D_0+D_1(j-1))
     =(j+1)\gamma x(D_0+D_1j)\quad(j=2,3,4).
\]
If \(\delta\ne x\), the leading and then linear coefficients
of this quadratic identity force \(D_1=D_0=0\).
If \(\delta=x\), coefficient comparison instead gives
\(D_1\ne0,\ \gamma=-1,\ D_0=2D_1\).
Thus row 12 is the actual \(x\)-mate and, rescaling the moment
functionals by \(D_1\), we have
\[
                         m_j=x^j/(j+1)\quad(1\le j\le5).
\]
These are exactly uniform average moments over \([0,x]\) on
polynomials without constant through degree five. Let
\[
                      B(Y)=Y^2(Y-x)^2(Y-x/2),\qquad \rho=B'.
\]
Then \(\rho\in YP_3,\ \rho(x)=0\), and
\(\ell_0(\rho)=\ell_1(\rho)=0\): integrate the derivative,
and integrate by parts using \(\int_0^x B=0\) by reflection
about \(x/2\). The matching initial correction also vanishes
at the now-omitted raw \(x\)-mate, so the genuine row is
already supported through physical 11.

If physical 11 is another positive raw mate at \(\delta'\ne x\),
its strict advance forces \(B(\delta')=0\). This would give
\(2\delta'=x\), which the exact fixed-root test below rules out.

Otherwise physical 11 is the early extra at \(\alpha\), and the
actual advance has correction \(Q=(Y-\theta)M\), \(M\in P_3\),
with \(M(\alpha)=0\). Its values at the five omitted scores
are \(M(y)=B(y)/V_y\), with the original \(V_y\) (or their uniform
rescaling consistent with the normalized moments, which changes
\(M\) by a nonzero constant only). For
\(T_y(Y)=T(Y)/(Y-y)\) the normalized coefficients give
\[
                 M(Y)=\sum_{y\in\mathcal X}
                      \frac{B(y)J[YT_y](x)}{xyT_y(y)}\,T_y(Y).
                                                                    \tag{2}
\]
Indeed \(\sum y^j/(V_y T'(y))\) has the stated moments for
\(1\le j\le5\), and the unique weights for these anchored monomials
are \(J[YT_y](x)/(xyT_y(y))\). The coefficient of \(Y^4\)
in (2) vanishes by \(\ell_0(B)=0\); also \(M(x)=0\).
If \(\alpha=1\) is the raw origin, the fixed test \(M(1)\ne0\)
is already a contradiction.

## 4. Early extra is the dirty peer; original reverse tests

Now \(\alpha\notin\mathcal X\) is the dirty clock, and the late
raw origin has \(\theta=1\). Put \(\beta=bY\). The actual
\(h=2bYA-bY^2=sH(Y)\) has \(H\) affine with its only root
at \(\alpha\). On the five positive actual scores write
\(u_y=\beta_y/h_y\ne0\). From \(V_y=-s_y(y-1)/b_y\)
and the normalized weights just proved, if
\(g_y=(1-y)J[YT_y](x)\), there is a common constant relating
\(u_y\) to \(g_y/(y-\alpha)\).
At the actual last nonunit score \(a\), physical 18 by
protection, the original strict advance gives \(u_a=-1/a\):
no later row has a nonzero \(\beta\) read.
Consequently
\[
           u_y=\frac{U_y(\alpha)}{L_y(\alpha)},\qquad
 U_y(z)=(z-a)g_y,\qquad L_y(z)=a g_a(y-z).                      \tag{3}
\]
The nonzero \(g_y\) also follow from the nonzero normalized read
\(1/(V_yT'(y))\), and are checked independently below. The actual
denominators and the \(u_y\)'s in (3) are nonzero.

In reverse physical order let \(N\) denote the original strict
transpose acting on rows. Only the actual terminal follows
physical 18 and it is silent for \(\beta,h\). The already paid
identities, not depending on \(AU\)-silence, are
\[
 N\beta=(\beta Y+h)/2,\qquad
 N(\beta Y)=\beta Y^2/3+hR(Y),\qquad Nh=hD(Y),
                          \quad R,D\in P_1.                  \tag{4}
\]
The second uses \(\operatorname{Ann}E_8=hP_1\) and its degree-three
ordinary primitive; the last uses \(E_9=\ker h\) and \(AE_8\subset E_9\).
The actual late nonterminal suffix consists of the four positive
scores besides \(x\) and the raw origin. The raw origin must be
at physical 14, 15, 16 or 17. Write \(a,b,c\), when needed, for
the successive positive scores in reverse order, so the labels
are in \(\mathcal X\setminus\{x\}\), distinct, with no assumed
numerical ordering. At \(a\), (4) gives \(R(a)=a/3,\ D(a)=0\).
At \(b\) only \(a\) is a preceding reverse \(\beta\)-donor, so
\[
                       R(b)=a/2+u_b b(a/2-b/3).               \tag{5}
\]

**Raw origin at 17.** It has \(R(1)=a/2\) since the only
preceding reverse \(\beta\)-donor is \(a\). Interpolation
together with (5) gives the polynomial gate
\[
 G_1(z)=(1-a)b(3a-2b)U_b(z)-a(b-1)L_b(z).
\]
In the original equations \(3a-2b\) cannot vanish, since
the interpolated \(R(b)-a/2\) is nonzero. The test may
equivalently use the displayed cleared identity without that division.

**Raw origin at 16.** At \(b\), \(a\) is the sole earlier
reverse \(h\)-donor as well, giving \(D(b)=-a(u_b b+1)/2\).
The raw origin sees exactly \(a,b\) as potential \(\beta,h\)
donors; at its clock the normalized \(\beta\)-tap at \(b\) is
\((R(1)-a/2)/(b-a)\). Its true \(Nh/h\) gives
\[
 D(1)=-a/2+(a+1/u_b)(R(1)-a/2)/(b-a).
\]
Inserting affine \(R,D\) and clearing the actual nonzero
denominators yields the quadratic \(G_2(z)\) obtained from
\[
 a b^2(a-1)u_b^2+(a^2b+2a^2+a b^2-6ab+2b^2)u_b+a(b-1)
\]
by multiplying by \(L_b(z)^2\) and using (3).

**Raw origin at 14 or 15.** The original \(D(b)\) is as in
the preceding case. At \(c\) the only preceding reverse
\(\beta,h\) donors are \(a,b\).
Normalize their two \(\beta\) contributions by the actual
\(h_c\), writing them \(z_a,z_b\). By (4) their moments are
\[
 z_a+z_b=(u_c c+1)/2=:r_0,\quad
 a z_a+b z_b=u_c c^2/3+R(c)=:r_1,\quad
 -a z_a+z_b/u_b=D(c).
\]
In particular
\[
 (b-a)u_b(D(c)+a r_0)-(a u_b+1)(r_1-a r_0)=0 .
\]
Use the affine interpolants of the already computed \(R,D\)
at \(a,b\), insert (3), and multiply by \(L_b(z)^2 L_c(z)\).
This is the polynomial \(G_3(z)\) of degree at most three in
the exact replay. All marks used in these cases are in (4);
none assumes any outgoing raw tap is nonzero.

## 5. Exact arithmetic, including degree drops

Run `node replay.js`. The five roots are of
\(D_5(Y)=132Y^5-330Y^4+300Y^3-120Y^2+20Y-1\);
this set is invariant under reflection. The script checks
at each split prime all 20 ordered tests \(2\delta'-x\),
all five values \(M(1)\), all signed \(g_y\) guards, and
the indicated ratio denominators. In the dirty-early case
the prospective clock \(\alpha\) is a common zero of
\(M(z)/(z-x)\) and one of \(G_1,G_2,G_3\), since \(\alpha\ne x\).
The script tests 60, 60 and 120 distinct orientations,
respectively. Precisely the padded Sylvester degrees
\((2,1),(2,2),(2,3)\) are used. A common finite root makes
the right evaluation vector of this padded matrix a nonzero
kernel vector even if any original degree drops. Nonzero
reduction of that exact determinant therefore excludes
the real common root; it does not rely on preserving
individual degrees or enumerating finite-field roots of
the unknown dirty clock.

At 1373 the three determinant products are 679, 240, 172;
the origin value, ratio guards and half-root guards have
products 672, 730, 704. At 2029 the corresponding products
are 1919, 1982, 751 and 728, 113, 1940. For a direct
characteristic-zero lift, the fixed roots are integral
at these primes after dividing by the unit leader 132.
At any place of the splitting field over a tested prime,
their reductions are distinct because \(D_5\) splits
with simple roots, then are a permutation of the five
enumerated residues. Every denominator is a unit there:
the displayed nonzero fixed roots/differences, constants
in the primitives, and checked \(g_y\) values. A zero
original padded determinant or fixed guard would reduce
to zero. No actual free amplitude, dirty clock or
presumed actual degree is reduced.

This exhausts the two possible kinds of literal physical 12,
including either extra clock being zero where allowed.
It is a scoped written proof with a standalone exact
arithmetic replay, not a Lean claim or a changed real
ERK12 interval 19–20.
