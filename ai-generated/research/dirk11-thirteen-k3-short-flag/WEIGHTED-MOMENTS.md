# Exact weighted moments on the D360 candidate

This calculation uses the *constructed* tied-clock tableau in
[the reconstruction](../dirk11-thirteen-k3-unramified-9049/replay.mjs).
It does not assume a rooted order condition or the new second-marker
identity. In particular, one may form the matrix using only its square
solves, before proving that its surplus rows pass.

Use reverse indices 0 through 12. Put $o=1/z$, and use the prescribed
labels $X=(0,j,k,l,1,r,s,t,a,X_x,X_y,a,o)$, the weights $w$, and
the matrix $N$ of the reconstruction. Here $j,k,l$ are the roots of
the old cubic $S$, $X_v=o-(o-a)v$, and $x,y$ are the distinct
roots of $10v^2-12v+3$. Expressions such as $wF(X)$ have entries
$w_iF(X_i)$. Until the row-sum proof below, $c_i=1-zX_i$ denotes
the *prescribed* clock, with indices reversed when returning to physical
coordinates. In the same coordinates $A=zN^{\mathsf T}$.
Write $IF(X)=\int_0^X F(T)\,dT$; all integrals are polynomial
antiderivatives in characteristic zero.

## Seven weighted nodes and eight vanishing moments

The rule $w$ integrates the seven cardinal polynomials for
$0,j,k,l,1,a,o$, with normalized functional $J(F)=z\int_0^o F(X)\,dX$.
It is exact through degree ten. Its monic nodal polynomial is
proportional, under $T=zX$, to
$T(T-1)[J_5(T)J_4(z)-J_4(T)J_5(z)]$. Both $J_4,J_5$ are orthogonal
to cubics for the weight $T(1-T)$ on $[0,1]$. These are exact rational
integrations of the source polynomials, independently checked in
[audit_small.py](audit_small.py). Divide by the degree-seven nodal
polynomial: the quotient has degree at most three and the remainder
at most six. Thus all eleven scalar moments hold regardless of the ghosts.

Write $R=XS$, $H_c=XJ_4(zX)$, $\delta=IR-I(XR)$, so
$\delta'=X(1-X)S$. Let $g$ be the reconstruction's vector, not the
stage primitive $E_3$. Its six unknown values at $r,s,t,X_x,X_y,o$ are
assigned by cardinal interpolation to ensure $\sum_i g_i F(X_i)=0$
for $\deg F\le5$. The two further moments also vanish **exactly**:
$$
                    \sum_i g_i X_i^6=\sum_i g_i X_i^7=0 .
$$
Indeed put $Q=(X-X_x)(X-X_y)$ and $\Omega=(\Gamma/\Gamma_3)Q(X-o)$.
The previously reconstructed distinct first, second and third ghosts
are the roots of the cubic $\Gamma$ (the second by the
[two-root wedge](../dirk11-thirteen-weighted-first-two-ghost-degree360/),
the third by its trace). For $\deg F\le7$, division by $\Omega$ leaves
a quotient $h$ of degree at most one and a remainder of degree at most
five. On $j,k,l,1$ the four-sample definition of $\Gamma$ reads
$\Gamma P_g=\delta-\varepsilon H_c$; on $a$ the same equality uses
the stage's chosen value $g_a/w_a$. It also holds after multiplication
by the weight at zero since $g_0=\delta(0)=H_c(0)=0$.
At $o$ and the two Radau ghosts the factor $Q(X-o)$ vanishes; at the
three $\Gamma$-roots the weight vanishes. It follows that
$$
 \Gamma_3\sum_i g_i\Omega(X_i)h(X_i)
    = J\big((\delta-\varepsilon H_c)Q(X-o)h\big).
$$
The integrand has degree at most ten. Its $H_c$ term integrates to
zero by $J_4$ orthogonality, since $\deg Qh\le3$. Set $f=Q(X-o)h$
and $G(X)=\int_o^X f$. Then $G(o)=G(a)=0$: under $u=(o-X)/(o-a)$
the latter integral is proportional to the integral of
$u(10u^2-12u+3)$ times an affine polynomial from zero to one,
zero by two exact rational integrations. By parts,
$J(\delta f)=-J(\delta'G)$; the boundary terms vanish by
$\delta(0)=G(o)=0$. The integrand has degree at most ten and vanishes
at **every** weighted node: $0,j,k,l,1$ kill $\delta'$, and $a,o$
kill $G$. This proves the two further moments without expanding a D360
field element.

It also determines two individual ghost masses. For $f=(X-o)h$ with
$\deg h\le3$, $\sum g\Gamma f=0$ by the eight moments. Only the two
Radau ghosts contribute to the difference between this sum and
$J((\delta-\varepsilon H_c)f)$. The $H_c$ integral is again zero.
The same integration by parts with possibly nonzero $G(a)$ gives
$$
 \sum_{v=x,y} g_v\Gamma(X_v)f(X_v)
    = w_a(a-1)R(a)\int_a^o f(X)\,dX .
$$
The three cardinal Radau weights on $[a,o]$ are exactly
$N_{x,a},N_{y,a},(o-a)/9$ at $X_x,X_y,o$. They integrate quartics
by the same two Radau identities. Interpolating independent values at
$X_x,X_y$ with $f(o)=0$ proves
$g_v\Gamma(X_v)=w_a(a-1)R(a)N_{v,a}$.
Thus the ratio called **rel(9)** in the reconstruction is
$-N_{y,a}/N_{x,a}$: the products of differences at the two Radau
nodes contribute opposite signs after factoring off $\Gamma$.

## All physical row sums and weighted stage quadrature

For $k=0,\ldots,4$ the square solves give exact vector identities
$$
 N(wX^k)=w X^{k+1}/(k+1)+g F_k(X),\qquad
 F_0=F_1=0,\quad F_2=\alpha,\quad F_3=\phi,\quad F_4=\psi .
$$
The calibration rows defining $\alpha,\phi,\psi$ give this on the
short initial rows, and the four-source solves give it on the
remaining rows. The last weighted column sets $k=0$ entry by entry.
Later ghost-column assignments do not change any of these five
reads because the affected columns have weight zero.

For $q=0,\ldots,4$ set
$e_i=(N^{\mathsf T}X^q)_i-(o^{q+1}-X_i^{q+1})/(q+1)$.
Testing against $wX^k$, the $g$ term vanishes by
$\deg(X^qF_k)\le6$. The other terms agree by monomial integration:
$$
 J(X^{q+k+1}/(k+1))=J\big(X^k(o^{q+1}-X^{q+1})/(q+1)\big).
$$
At $o$ the column is zero, so $e_i=0$; at the pure $a$, this holds
by the quartic Radau rule. The five remaining weighted nodes
$0,j,k,l,1$ are distinct. Thus the five equations in $k$ are a
nonsingular Vandermonde system for the remaining $w_ie_i$.
All weighted coordinates have exact physical stage quadrature through
degree four: $b_iE_m(i)=0$ for $m=1,\ldots,5$.
For $q=0$ the other five ghost columns have the correct sum by the
last-row assignment, and the tied dirty column has two taps
$(o-a)/2$. Hence $A\mathbf 1=\mathbf c$ on all thirteen rows.

On the two early Radau ghost rows the physical primitives $E_2,E_3$
also vanish. In units $c_a=1-za$, the dirty, $y$, and $x$ clocks are
$1,y,x$. The $y$ row has dirty and self taps
$-y^3/[6(1-y)]$ and $y/2+y^2/[6(1-y)]$. The $x$ row has dirty
tap $\rho[-y^3/(6(1-y))]$, $y$ tap
$[x^2/2-(1-x)x]/y+\rho y^2/[6(1-y)]$, and self tap $1-x$,
where $\rho=-N_{y,a}/N_{x,a}$. Substitution using $x+y=6/5$,
$xy=3/10$ checks both quadratic and cubic primitives. The dirty row
satisfies $E_2=0$, but need not satisfy $E_3=0$.

## Which primal checks follow from this lemma alone?

For $p\ge0,m\ge1$ with $m+p\le10$, $b^{\mathsf T}c^p E_m=0$.
For $m\le5$ this holds coordinatewise on the weighted support.
For $m\ge6$ we have $p\le4$: expand the physical $bc^p$ in the five
reverse weighted sources. Testing against $(1-zX)^{m-1}$ pairs $g$
only against degrees at most $p-2+m-1\le7$. The remaining polynomial
reads are scalar quadratures of degree at most ten. Equivalently,
on polynomials $q$ with $\deg q+p\le9$ this gives
$$
 (b c^p)^{\mathsf T}A q(c)
     =\int_0^1 u^p \left(\int_0^u q(v)\,dv\right)\,du
           \qquad(0\le p\le4).
$$
For $p=0,1$ there is no $g$ remainder: the exact vector identity
$A^{\mathsf T}(b c^p)=b(1-c^{p+1})/(p+1)$ holds.

* Of the two low primitive checks, this proves $E_1=0$. At $E_2$
  only three coordinates, at $r,s,t$, are not yet covered.
* All 28 padded primitive silence checks through grade nine hold.
  The six $H_m$ silence checks with padding exponent zero or one
  follow by the last vector identity, since $bE_3=0$ coordinatewise.
  This covers **34 of 37** lower-grade silence reads.
* **20 of 26** terminal reads hold: $E_{10}$; the seven padded
  primitives and their seven actions by the $p=0$ vector identity;
  and five unordered products, each having a factor $E_3,E_4$ or $E_5$.
* Among the 27 action memberships three were already tautological
  (the births $H_6,H_7,H_8$). The weighted-moment lemma alone does
  not newly count those or the seven product memberships.

The separate [full dual flag](REAL-ORDER11.md) finishes the remaining
checks with the independent second marker. For the guard ledger, all
monic polynomial divisions are universal. The remaining inverses
are the same as in the reconstruction: the Jacobi leader, $z$,
$\Gamma_3,\Gamma(a)$, the distinct cardinal nodes and all used
cardinal weights, $P(j)$, the old $g$ entries used to calibrate
$\phi,\psi$, the ghost masses and their differences, and
$x,y,x-y,1-y,o-a$. They are units at the corresponding
[tied 331 residue](../dirk11-thirteen-k3-algebraic-tower/); see also
the [exact clock and lifting guards](../dirk11-thirteen-k3-clock-field/).
Hence they are nonzero on the exact branch and its conjugates.
Finite reduction is not used to infer a characteristic-zero zero.
