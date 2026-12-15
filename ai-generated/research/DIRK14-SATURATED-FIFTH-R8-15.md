# No rank-15 eighth space with two saturated reverse axes at t = 18

**Scoped exclusion.** A normalized real ordinary order-14 DIRK
tableau of width 20 in the terminal-one \(C(2)\) chart cannot
have \(t=18,\ z=1,\ f_5=4,\ k=2,\ r_8=15\). Here \(t\) is
the last nonzero row of \((I-C)b\), \(z,k\) are the forward
and reflected invariant core dimensions, and the \(f,r\)
ranks are on the first eighteen rows. The [origin cut](dirk14-saturated-fifth-origin/README.md)
already excludes an actual origin axis escaping the fourth
square with no proper clean row. We prove its inlet, and
exclude a nonzero exceptional clock, including when there is
a clean row at that clock. This is a written exclusion with
exact arithmetic, not a Lean stage certificate; other
width-20 cells remain, and the unrestricted real interval
is still 20–21.

The same fixed norm also excludes \(r_8=14\) when the numerical
\(wH\)-pools are live and the eighth square \(v^2\) has zero scalar
part (§4). In the whole rank-14 subcell \(M_4=V\) by §5,
and §6 excludes zero pools. Only live pools with nonzero
eighth scalar part remain in this saturated rank-14 subcell.

## 1. The fourth square selects one physical block

Use the [two-terminal ranks](DIRK14-TWO-TERMINAL-ROWS.md),
[local flags](DIRK14-LAST-WEIGHTED-LOCAL-CUBIC.md#1-the-two-flags-on-the-first-eighteen-stages)
and [saturated clock bands](DIRK14-SATURATED-FIFTH-MASK.md).
On the prefix set \(w=(I-C)b\), \(M_j=\operatorname{Ann}E_{13-j}\)
and \(X=\operatorname{Ann}V\), where the clock-local core
\(V\) has dimension two. Let \(T\) be the cubic indicator
at \(\tau\), \(H\) the moving column, and \(v=HL\) a genuine
fourth column (\(L\) constant or affine, nonzero). Rescale
\(v\) to take \(L=1\) or monic affine. Then \(TH=0\),
\(F_j=\mathbb RT+H\mathcal P_{j-3}\) for \(5\le j\le7\),
and \(G(c)=G(\tau)T+HS\), with \(G=xL_7'/56\), \(\deg S\le4\).
A row is clean when \(T=H=0\), and a label active when
some row there has \(H\ne0\). The direct bands
\[
 W_j=\mathcal P_6(c)\oplus\mathbb RT\oplus H\mathcal P_{j-3},
 \qquad
 \operatorname{Ann}W_j=V\oplus q\mathcal P_{9-j}
 \quad(7\le j\le10)
\]
are the successive clock advances of \(E_7\).
Their proof only uses the flag and reduction by \(G\).
In particular \(X=W_{10}\) has local trace \(1,T,H\)
and dimension sixteen.

**Reverse ingress.** The cap puts \(0\ne M_3\subset V\);
strict growth and \(r_8=15\) give dimensions \(1,2,3\)
at \(M_3,M_4,M_5\). To see \(M_4\ne V\), use the
actual truncated reverse base \(b\) with clock \(y=1-c\).
A label is detected at the first row where the truncated
\(b\)-block is outside the corresponding truncation of
\(V\). Every nonzero \(b\)-pool is eventually detected
because \(V\) kills local constants. There are at least
seven such nonzero reflected labels by the ordinary
moments (otherwise the positive integral of \(y\) times
the squared nonzero-label hull would be missed).
Take the first two distinct nonzero detections, at \(a_1,a_2\).
At each choose a read supported on that detected clock
and prefix, vanishing on \(V\) and taking value 1 on \(b\).
For \(p=y(y-a_1)(y-a_2)u,\ \deg u\le1\), the matched
\(bp\) belongs to the truncation of \(V\) through the
second detection: it vanishes on detected clocks and
at \(y=0\), and the other blocks are undetected.
If \(M_4=V\), subtract a matching vector in \(V\).
Its true advance and the degree-four scalar discrepancy
are in \(M_5\); by causality the two reads on \(M_5/V\)
give \(-Jp(a_1),-Jp(a_2)\). These are independent:
a kernel primitive would have three double roots
\(0,a_1,a_2\) in degree at most five. But \(M_5/V\)
would have dimension one.

Thus \(M_3=\mathbb R d\) is local (otherwise \(d,Cd\)
span \(V\) in \(M_4\)), and \(M_4\) has a constant
nonzero \(q\)-component. Use the [shared lower-bank
calculation](dirk14-saturated-fifth-origin/README.md#the-shared-one-endpoint-bank)
through \(wH\in M_4\setminus\mathbb R d,\ wT\in\mathbb R d\).
That calculation uses the actual local \(d\) pivot and
the fixed cubic triple, not an origin-supported second
axis. The \(q\)-pools cannot all vanish: the clock
identity would confine the \(qH\)-pools to the roots of
\(S\), and their moments through six kill them, putting
\(q\) in \(V\) by the local trace. Here \(S\ne0\) since
there are at least eight active labels. The \(wH\)-pools
are a nonzero multiple of the \(q\)-pools, and their
moments through nine vanish. Hence there are at least
eleven active labels.

On \(X\) the form \(\langle f,g\rangle_w=\sum w_i f_i g_i\)
has radical exactly \(\mathbb RT\). Indeed \(\mathcal P_6\)
is positive definite, and the four mutually isotropic
directions \(H\mathcal P_3\) are orthogonal to it and
independent modulo the radical by the live \(wH\)-pools.
The rank is therefore at least \(7+2\cdot4=15\), and \(T\)
is already radical. In particular there is no unmasked
prefix row at clock 1: the local indicator of those rows
would be radical outside \(T\). The same paid products
give \(F_6^\perp=E_6\) within \(X\) by dimension.

**Escape and clean reduction.** If \(v^2\in X\), locality
also puts \(LH^2\) in \(X\). The nonzero \(q\)-component
of \(M_4\) then puts \(LH^2\mathcal P_2\subset W_9\):
these are genuine ninth-grade products killed by \(V\)
and by \(q\). Decompose them in \(W_9\) and compare the
two shifts in \(W_{10}\). Each scalar part has degree
at most six, vanishes at the literal origin and is
weighted-orthogonal through degree three. The shifts
multiply the scalar model by \(x\) modulo \(G\); since
\(G\) is orthogonal through degree five, the first scalar
part is orthogonal through degree five. Testing by
itself divided by \(x\) makes it zero. All scalar parts
and then all mask parts vanish. Comparing the head
parts now gives \(v=R(c)\) on active rows, \(\deg R\le4\).
The identity \(LG=SR\) follows from at least eleven
distinct reads, in degree at most eight.

We use the following fixed clean contradiction here and
below. If a true contrast has scalar model \(R\) of
degree at most four, is zero off clean rows except
possibly at zero, and its first two clock multiples
have grades at most five and six, it has a visible
proper clock: the \(wR(c)\) pairing of the first
multiple is \(\int_0^1 x(1-x)R(x)^2\,dx>0\).
At its first nonzero row of clock \(a\), the pure
grade-seven commutator of the first multiple forces
diagonal zero. The two primitives have zero output
there and give \(J[xR](a)=J[x^2R](a)=0\).
For a cubic or quartic divisor of \(G\), or an
affine factor times a cubic divisor, the
[fixed first-clean tests](dirk14-m6-original-low-core-exits/README.md#3-a-small-first-clean-gate-that-never-reaches-e8)
exclude these two zeros at \(R(a)\ne0\).
We use their scalar tests, not their width-19 premise.
Apply this to \(R(c)-v-R(\tau)T\) above; \(R\mid LG\)
and \(3+\deg L\le\deg R\le4\). Thus \(v^2\notin X\).

The local \(d\) kills \(H^2\in F_{10}\), so there is
exactly one clock \(\rho\) where an axis \(e\in V\)
detects \(v^2\) (and hence \(H^2\)); take \(e\) supported
there. Its unmasked block has at least three distinct
\(H\)-values, and \(G(\rho)=S(\rho)=0,\ L(\rho)\ne0\).
At every other block \(H^2\) belongs to the local
trace, even if \(L=0\) there. A clean indicator off
\(\rho\) thus belongs to \(X\): any unmasked nonzero
amplitude at that clean label is unique. It belongs
to \(E_6\) by the orthogonality just proved. Its
scalar model is its nonzero mass times the degree-six
\(G\)-cardinal divided by the weighted Lobatto mass
\(\omega_b=(1-b)\beta_b^0\). The mass is nonzero, else
the indicator would be radical. Taking the norm and
using the isotropy of the pure part gives the exact
mass \(\omega_b\). The true advance of a later
proper clean indicator at an earlier clean row
would contradict the [fixed cross-primitive test](dirk14-m6-one-one-node-local-constant-gram-clean-exits/README.md#5-literal-chronology-two-proper-cleans-contradict-the-fixed-primitives).
So there is at most one proper clean label outside \(\rho\).

Decompose \((C-\rho)v H\) and its first clock multiple
in \(W_9\): they are in \(F_9\) and killed by \(V,q\).
One shift gives scalar orthogonality through degree
four. The first scalar term is zero at 0 and is
either zero or nonzero at all six proper \(G\)-roots
(by the five moments on six values). It vanishes
at \(\rho\) by varying the unmasked amplitude,
and at every clean clock. Hence it is zero unless
\(\rho=0\) and there is no proper clean. The head part,
of degree at most five after comparison, is divisible
by \(x-\rho\) (again vary the amplitude at \(\rho\)).
Thus \(v=Q(c)\) on active rows off \(\rho\), with
\(\deg Q\le4\) and \(LG=SQ\) by at least ten distinct
off-block reads.

If \(\rho=0\) and there were a proper clean, the same
clean contradiction applies to \(Q(c)-v-Q(\tau)T\):
its first two clock multiples kill the origin exception.
So \(\rho=0\) implies no proper clean, and \(e(H^2)\ne0\)
gives exactly the inlet of the [origin exclusion](dirk14-saturated-fifth-origin/README.md).

For \(\rho\ne0\), any proper \(G\)-root \(r\ne\rho\)
with \(Q(r)\ne0\) must have a clean row. Test
\((C-\rho)(Q(c)-v-Q(\tau)T)\) by \(w\) times its
degree-six \(G\)-cardinal at \(r\). This contrast
is clean-only, and its fixed weighted scalar pairing
is nonzero. There can be only one such proper clean
label \(a\) outside \(\rho\). Thus \(Q\) has four fixed
roots, and after rescaling it is the monic quartic
\((G/429)/[x(x-a)(x-\rho)]\). This does not discard
a clean row at \(\rho\).

## 2. Proper exceptional labels: the same two fits

Use numerical pools \(\nu,\xi,\mu,\chi,\eta\) of
\(q,qH,wH,w,wH^2\). The clean indicators at \(0,a\)
lie in \(E_6\) and the mask has zero \(q\)- and \(w\)-sum.
In particular \(\nu\) is supported on active labels.
The identities \(L\xi=Q\nu,\ L\eta=Q\mu\) hold poolwise:
off \(\rho\) by the fit, and at \(\rho\) by summing
\(q(v-Q(c))\) and \(w(vH-Q(c)H)\), respectively.
The latter is a genuine paid ninth-grade pure difference,
and any omitted row has \(w=0\).

If affine \(L\mid Q\), write \(P=Q/L\), and let
\(\theta\) be the root of \(L\). The identity
\(\eta=P\mu\) extends there by its zeroth moment.
If \(\theta\) is inactive or has one nonzero amplitude,
then all active rows there have \(H=P(\theta)\):
in the active case the class mass is nonzero by the
radical test and there is no clean class at \(\theta\).
The contrast \((C-\rho)(P(c)-H-P(\tau)T)\) is then
clean-only with a quartic divisor as model. Its
first clock multiple still costs five by \(H\mathcal P_2
\subset F_5\), so the fixed clean test excludes it.

We are left with exactly the following regular
amplitudes \(H=P/D\) off the indicated exceptional
labels \(\mathcal R\):
\[
 \begin{array}{c|c|c|c}
 &\mathcal R&P,\ D&\text{active labels}\\ \hline
 L=1\text{ or }L\nmid Q & \{\rho\}&Q,\ L&12\\
 L\mid Q,\ \text{two amplitudes at }\theta&
 \{\rho,\theta\}&Q/L,\ 1&11
 \end{array}
\]
The counts follow from \(16=1+m+(2+|\mathcal R|)\):
one mask, one direction per active label, and extra
local units exactly at \(0,a,\mathcal R\). At other
proper grid roots the fit and absence of clean rows
leave no unmasked class; nongrid labels have their
unit in the mask/head span by the clock identity.
At \(\theta\) there are at most two amplitudes
because \(H^2\) is in the local trace off \(\rho\).
Write \(s=|\mathcal R|\), \(K\) for the active-label
hull and \(\epsilon=\deg D\in\{0,1\}\).
Here \(P,D\) are nonzero at all active labels.

The moments of \(\nu\) through nine and of \(\xi\)
through six give
\[
             \mu(r)=\kappa D(r)^\epsilon/K'(r),\quad \kappa\ne0 .
\]
On eleven labels the moments through nine suffice. With
\(L=1\), the identity \(\xi=Q\nu\) pays the tenth
moment too; with affine \(L\nmid Q\) the barycentric
numerator is affine and \(\sum\xi=0\) forces it to
vanish at the inactive zero of \(L\), using the cubic
polynomial part of \(Q/L\). These are ordinary
partial-fraction identities. Put \(p_r=P(r)/D(r)\).
At \(\lambda\in\mathcal R\), \(\eta_\lambda=p_\lambda
\mu_\lambda\) by the pool identity (and the zeroth
moment at \(\theta\)). The fraction
\(\kappa D^{\epsilon+1}/(PK)\) has degree gap at
least fourteen and reproduces the regular head
weighted masses by residues. Its residues kill
degrees zero through twelve. Comparing with the
ordinary weighted quadrature, the difference is
confined to the seven fixed nodes, so
\[
 \chi_\lambda=\omega_\lambda+\mu_\lambda/p_\lambda,\qquad
 \frac{\kappa D(r)^{\epsilon+1}}{P'(r)K(r)}=-\omega_r
 \quad(P(r)=0).
\]
No sign of an individual raw weight is asserted.

Put \(F=(x-\rho)Q=P\prod_{\lambda\in\mathcal R}(x-\lambda)\),
the monic quintic omitting \(a\) from the proper
grid. The true grade-five contrast
\(\Theta=(C-\rho)(Q(c)-v-Q(\tau)T)\) is supported on
clean 0 and \(a\). Define \(T_0=J[xF]\) and
\(S_0(x)=\int_x^1(1-u)F(u)\,du\).
The first clean \(a\) row has literal diagonal
\(\delta=T_0(a)/(aF(a))\ne0\) from \(A(C\Theta)\).
The fixed replay pays this nonzero value and
\(T_0,S_0\ne0\) at the roots of \(F\).

Before this row there is an unmasked \(\rho\) row
where \(H\ne p_\rho\): otherwise the grade-five
\(C(Q(c)-v-Q(\tau)T)\) first reads nonzero on that
clean \(a\) row and its grade-seven commutator
forces \(\delta=0\). The same argument at \(\theta\)
uses \(C(C-\rho)(P(c)-H-P(\tau)T)\), still grade
five by \(H\mathcal P_2\subset F_5\).
At each exceptional label, all earlier unmasked
rows read \(T_0(\lambda)+H_i U_4(\lambda)=0\) in
the zero forward primitive. Thus their common
amplitude \(H_e\) is nonzero and different from
\(p_\lambda\); the first distinct amplitude \(H_l\)
occurs later than the clean \(a\) row. The later
pivot may itself have \(H_l=0\); only its head
after trace projection will need to be nonzero.

In reverse order project causally to the local
trace, taking ordinary class sums at their earliest
forward representatives, and preserving \(1,H\) at
an exceptional block via those two actual pivots.
Before the second pivot the block has only the
first amplitude, so no row projects to a later
forward pivot. Keep the mask separate. The retained
matrix \(N'=\pi N\iota\) is triangular,
\(\ker\pi=V\), and \(B=\pi b,\ W=\pi(wH)\).
The two exceptional rows have reads
\[
 (1-\lambda)\sum B_i=\omega_\lambda+\mu_\lambda/p_\lambda,\quad
 (1-\lambda)\sum H_iB_i=\sum W_i=\mu_\lambda,\quad
 \sum H_iW_i=p_\lambda\mu_\lambda .
\]
In particular \(W_l\ne0\).

Let \(\Omega,\Lambda\) be hulls of the earlier and
later regular active representatives respectively,
and \(j=\deg\Omega\). The forward fit is
\(D T_0+P U_4=\Omega A_*\), \(\deg A_*\le9-s-j\)
from the earlier zero primitive with \(\deg U_4\le4\).
For the reverse fit, \(\pi(w\Theta)\) is the projected
anchored degree-six input \((1-c)F(c)b\) minus
\((C-\rho)L(C)W\); the mask term projects to zero.
The scalar discrepancy lies in padded \(M_7\),
and the moving term starts in \(M_4\) and advances
to \(M_7\) after the degree-two multiplier.
Insertion corrections lie in \(V\subset M_6\)
and advance to \(M_7\) as well. Its projected
cap is \(W\mathcal P_3\), so the true advance is
\(BS_0+W R_3,\ \deg R_3\le3\). It vanishes
at all late heads by causality: only clean \(a\)
and 0 support the input, and the origin column
is zero (its representative is the literal
first forward row). Dividing at late regular heads
therefore gives
\[
             D S_0/(1-x)+P R_3=\Lambda B_*,
                    \qquad \deg B_*\le j+s-5.
\]
The division is polynomial. At a late exceptional
pivot use \(R_3(\lambda)=-B_l S_0(\lambda)/W_l\).
The displayed trace reads give
\[
 (1-p_\lambda/H_e)
 \bigl(1-(1-\lambda)p_\lambda B_l/W_l\bigr)
        =-p_\lambda\omega_\lambda/\mu_\lambda .
\]
Substitute this at the exceptional roots of \(F\)
and the pole residues at the roots of \(P\).
In both cases, using \(D^{1-\epsilon}=1\),
\[
       \kappa A_*(r)B_*(r)=-\beta_r^0 F'(r)T_0(r)S_0(r),
                    \qquad F(r)=0.
\]
The product has degree at most four and hence is
the fixed quartic \(F_a\) interpolating these five
values. Its true degree is four by the replay,
so \(5-s\le j\le9-s\) and \(\deg A_*=9-s-j\).

## 3. The five fixed factor tests

For \(j=5-s,6-s,7-s\), fit the anchored degree-five
\(R\) with \(R(r)=T_0(r)/A_*(r)\) at the five roots
of \(F\). Then \(U=(D R-\Omega)/P\) is polynomial
of degree at most two by the forward fit on \(P=0\).
At earlier regular heads \(R=HU\); at the earlier
exceptional heads the same follows from
\(\Omega A_*=T_0(D-P/H_e)\). Thus
\(R(c)-HU-R(\tau)T\) vanishes on the strict prefix
of the clean \(a\) row, where its commutator gives
\(-\delta^2R(a)=0\). But Lagrange interpolation
divides \(R(a)\) by the nonzero \(aF(a)\) to give
the functional on \(B\propto F_a/A_*\) of degree
zero, one or two, with monomial reads
\[
 u_i=\sum_{F(r)=0}\frac{T_0(r)r^i}{rF'(r)(a-r)F_a(r)} .
\]
The replay excludes its zero for all such divisors.

For \(j=8-s,9-s\), the pure eighth commutator of
\(C\Theta\) has its scalar part on the anchored
line orthogonal through degree four; take
\(H_8=L_6+L_7\) reduced modulo \(G\).
Indeed \(E_8=W_8+\mathbb R(v^2-Q(c)v)\), the latter
pure supported only at \(\rho\) and detected by
\(e\). The scalar coefficient on this commutator
is nonzero since its literal first value is
\(-\delta^2 aF(a)\) and \(H_8(a)\ne0\).
Normalize it to one. Its earlier zeros give
\(D H_8+P U_5=\Omega C_*\), \(\deg C_*\le10-s-j\).
On the roots of \(P\), comparison with the
first primitive gives \(C_*T_0=A_*H_8\).
In the two-block case the same holds at \(\theta\),
where the eighth extra column vanishes, by
comparing the two actual earlier \(H_e\) reads.
These are four reads at the roots of \(Q\);
\(\deg C_*\le2\) requires
\[
             \sum_{Q(r)=0}\frac{A_*(r)H_8(r)}{T_0(r)Q'(r)}=0.
\]
The last two fixed tests exclude it for \(A_*\)
linear or constant.

Run `python3 -B dirk14-saturated-fifth-origin/proper.py`
from this research directory ([script](dirk14-saturated-fifth-origin/proper.py)). It checks all six \(a\)'s and thirty
ordered \(a,\rho\) choices at the four indicated
split primes. Ordinary companion determinants test
linear factors and the exterior-square action tests
pairs of root occurrences for quadratic factors.
All denominators have unit reductions; products
over the six fixed roots are symmetric, so a real
zero would make the full product zero. No moving
clock or tableau row is reduced modulo a prime.
This excludes proper \(\rho\) and completes the
announced saturated subcell exclusion.

## 4. The rank-14 scalar-free square with live weighted pools

Keep \(t=18,\ z=1,\ f_5=4,\ k=2\) in the same normalized
real terminal-one \(C(2)\) chart. This separate subcell assumes
\(r_8=14\), a numerical \(wH\)-pool vector not identically zero,
and zero scalar part of \(v^2\) in \(E_8=W_8\).
It uses the same five factor tests, including a simple pole at
which the first head moment vanishes.

**Fourth space and square.** Here \(M_5=V+q\mathcal P_1\)
and \(M_4=V\) by §5. The genuine pairings of
\(wH,CwH\) with \(E_8\) put both in \(M_5\), using
\(H,CH,C^2H\in F_5\) and the injective lifts through \(F_7\).
Comparison of the two affine multipliers modulo \(V\) gives
\(wH\equiv k_0q\bmod V\) with \(k_0\ne0\).
With \(wT\in M_3\), the live Gram and clean-indicator arguments
of §1 give radical \(\mathbb RT\) on \(X\), \(F_6^\perp=E_6\)
there, and no unmasked row at clock 1. A clean indicator at a
clock with at most one nonzero unmasked amplitude again has
fixed mass \(\omega_r\) and its degree-six \(G\)-cardinal model.

The scalar-free square is \(v^2=H R_5(c)\), \(\deg R_5\le5\)
(the mask coefficient is zero). Hence \(L^2H=R_5(c)\) on
active rows and \(L^2G=SR_5\) by at least eleven reads.
For the active hull \(K\) of degree \(m\), the numerical pools
\(\mu=wH,\eta=wH^2\) have numerators \(U_\mu,U_\eta\) over
\(K'\), of degrees \(\le m-11,\le m-8\), respectively.
The moments of \(\mu\) vanish through nine. Those of \(\eta\)
vanish through six: split \(j=i+i'\) with \(i,i'\le3\) and
pair \(Hc^i,Hc^{i'}\in F_6\) against \(w\) at weighted total
grade at most thirteen. The pool identity \(S\eta=G\mu\)
gives \(S U_\eta=G U_\mu\) identically, and thus
\(L^2 U_\eta=R_5 U_\mu\).

* For \(L=1\), \(\deg R_5\le4\) gives the fixed clean
  contradiction with model \(R_5\). Otherwise set
  \(P=F=R_5,\ D=1\), a quintic divisor model.
* For affine \(L\) coprime to \(R_5\), set \(P=F=R_5,\ D=L^2\).
  Here \(P\mid G\) is quintic and the zero of \(L\) is
  inactive. In these first two regular cases set \(s=0\)
  and \(D_{\rm in}=D\).
* If \(L^2\mid R_5\), set \(P=R_5/L^2\mid G\), cubic.
  The contrast \((C-\lambda)(P(c)-H-P(\tau)T)\), with
  \(\lambda\) the root of \(L\), clears its only exception.
  Its first two clock multiples are in \(E_5,E_6\);
  the affine-times-cubic fixed first-clean test excludes it.
* If \(L\mid R_5\) simply, set \(P=R_5/L\mid G,\ D=L\),
  \(F=LP,\ D_{\rm in}=L^2,\ s=1\). Here \(P\) is a quartic
  coprime to \(L\). If \(\lambda\) is inactive or zero,
  the fixed test on \(P(c)-v-P(\tau)T\) applies (the clock
  multiples clear the zero exception). Thus \(\lambda\) is
  proper and active; \(S(\lambda)=0\) gives \(G(\lambda)=0\).

In the remaining cases \(H=P/D\) on regular active rows and
\(U_\mu=D U_0,\ U_\eta=P U_0\). At the optional pole
\(\mu_\lambda=0\); a single nonzero amplitude there would
have zero class mass and a radical indicator outside the
mask. So there are at least two distinct nonzero amplitudes
there (a clean amplitude is not excluded).
The degree bounds give \(m\ge13-s\). The genuine grade-five
contrast
\[
             \Theta=F(c)-D_{\rm in}(C)H-F(\tau)T
\]
is clean-only, clearing the whole pole. Pairing \(C\Theta\)
with \(wF(c)\) gives \(\int x(1-x)F(x)^2\,dx>0\), so some
proper clean label \(a\) reads nonzero. In the rank-sixteen
local trace there are one mask, \(m\) head directions, extra
clean units at 0 and \(a\), and one more direction at the
optional pole. Hence \(m=13-s\), and there are no additional
clean classes outside that pole. The clean indicators at 0
and \(a\) have their fixed scalar cardinal models, so the
scalar part of \(\Theta\) vanishes at the other five proper
nodes. Take \(F\) monic by rescaling \(H,v\) together (and
rescale the fitted \(P,R_5\) accordingly). Thus \(F\) is the
same fixed quintic as in §2, and \(U_0=\kappa\ne0\) is constant.

**Transfer of the two physical fits.** Outside the fixed
nodes the weighted masses are exactly the residues of
\(\kappa D^2/(P K)\), since \(\mu_r=\kappa D(r)/K'(r)\).
The degree gap is at least fourteen, including the numerator
\(L^4\) when \(D=L^2\). Adding those residues to the fixed
weighted Lobatto rule reproduces all masses by moments
through twelve on the seven fixed nodes. The roots of \(P\)
are disjoint from \(K\) and have zero actual pooled \(w\)
(including the mask, which has zero \(w\)-sum). Therefore
\[
 \frac{\kappa D(r)^2}{P'(r)K(r)}=-\omega_r\quad(P(r)=0).
\]
At the simple pole the prospective Cauchy pole is removable:
\(\chi_\lambda=\omega_\lambda,\ \mu_\lambda=0,\
\eta_\lambda=\kappa P(\lambda)/K'(\lambda)\ne0\).

Use \(T_0,S_0\) from §2; the first clean \(a\) row again has
actual \(\delta=T_0(a)/(aF(a))\ne0\).
If the pole exists, an unmasked pole row precedes it:
otherwise the grade-five \(C(P(c)-v-P(\tau)T)\) first reads
nonzero there and its grade-seven commutator forces
\(\delta=0\). Earlier unmasked pole rows read
\(T_0(\lambda)+H_e U_4(\lambda)=0\) on the strict zero
prefix of \(A(C\Theta)\), so have one amplitude \(H_e\ne0\)
and the first different amplitude \(H_l\) occurs later.

Project reverse by sums on \((c,T,H)\)-classes at their
earliest forward reps, keeping clean and active amplitudes
at the same \(a\) separate. At the pole preserve \(1,H\)
using the two actual pivots \(H_e,H_l\), with the mask still
separate. This is causal: before the second pivot the
unmasked pole block has only the first amplitude. Then
\(\ker\pi=V,\ B=\pi b,\ W=\pi(wH)\) as in §2. On regular
heads \(W_i=(1-r)H_i B_i\) by class summation. The pole reads
\[
 (1-\lambda)\sum B_i=\omega_\lambda,\qquad
 (1-\lambda)\sum H_iB_i=\sum W_i=0,\qquad
 \sum H_iW_i=\eta_\lambda
\]
give \(B_l/(H_e W_l)=-\beta_\lambda^0/\eta_\lambda\);
\(W_l\ne0\) even if the later pivot is clean.

With the earlier/later regular head hulls \(\Omega,\Lambda\)
and \(j=\deg\Omega\), the fits of §2 are again
\[
 D T_0+P U_4=\Omega A_*,\qquad
 D S_0/(1-x)+P R_3=\Lambda B_*,
 \qquad
 \deg A_*\le9-s-j,\quad \deg B_*\le j+s-5 .
\]
The reverse input is now \(\pi(w\Theta)=\pi((1-c)bF)-D_{\rm in}W\);
the mask projects to zero. The scalar degree-six discrepancy
is padded \(M_7\); the degree-two head multiplier on
\(wH\equiv k_0q\bmod V\) is in \(M_6\) and advances to
\(M_7\), as do insertion corrections from \(V\subset M_6\).
Thus the true reverse output is \(BS_0+W R_3\), vanishing
at the later heads (the literal origin column is zero).
At roots of \(P\), the pooled residue gives the same product
\(\kappa A_* B_*=-\beta_r^0 F'(r)T_0(r)S_0(r)\).
At the pole the two numerators are \(-P T_0/H_e\) and
\(-P B_l S_0/W_l\); the actual pivot ratio,
\(K'(\lambda)=\Omega(\lambda)\Lambda(\lambda)\), and
\(F'(\lambda)=P(\lambda)\) give exactly the same product.
So \(\kappa A_*B_*=F_a\) of §2.

**Reuse of the five tests.** For \(j=5-s,6-s,7-s\), the
anchored interpolation of §3 still pays
\(U=(DR-\Omega)/P\) of degree at most two, including \(D=L^2\).
At the earlier pole the numerator \(-P T_0/H_e\) gives
\(U(\lambda)=R(\lambda)/H_e\) from the same fit.
Thus the commutator at the nonzero clean diagonal forces
\(R(a)=0\), failing the same degree \(4,3,2\) divisor tests.
For \(j=8-s,9-s\), the pure eighth commutator on \(C\Theta\)
has only the scalar line \(H_8\) on clean rows, with nonzero
coefficient as in §3 (there is no extra column in \(E_8\)).
Normalize it to one and use its earlier zeros for
\(D H_8+P U_5=\Omega C_*\), \(\deg C_*\le10-s-j\le2\).
At the roots of \(P\), \(C_*T_0=A_*H_8\).
Take these four roots if \(s=1\), or omit any one of the
five roots of \(P=F\) if \(s=0\); each is an actual choice of
omitted root in the existing norm. The third divided
difference contradicts the same linear or constant factor
test. No new replay is needed.

This excludes the rank-14 live-pool, scalar-free square.
Zero pools are treated in §6; live nonzero scalar leakage
remains open in this subcell.

## 5. The invariant fourth in the whole rank-14 subcell

Keep \(t=18,z=1,f_5=4,k=2,r_8=14\) in the same real chart
but make no assumption on the moving weighted pools or
the scalar component of \(v^2\). The inclusion \(W_8\subseteq E_8\)
is an equality since both have dimension fourteen, giving
\(M_5=V+q\mathcal P_1\) by the direct bands of §1.
We prove \(M_4=V\).

Suppose \(M_4\ne V\). By the cap and strict growth it has
a \(q\)-component. Since \(v^2\in E_8=W_8\subset X\),
localization puts \(LH^2\) in \(X\). The genuine grade-nine
products \(vH\mathcal P_2=LH^2\mathcal P_2\), paid by
\(v\in F_4,\ H\mathcal P_2\subset F_5\), are thus killed
by \(q\) as well and lie in \(W_9\). The two shifts in
\(W_{10}\) from §1 make the anchored scalar term zero and
give \(LH=R(c)\) on active rows, \(\deg R\le4\). The same
fixed first-clean test in §1 excludes \(LG=SR\) without
a pool assumption: the grade-four
\(\Theta=R(c)-v-R(\tau)T\) is clean-only with divisor
model \(R\mid LG\), \(3+\deg L\le\deg R\le4\).

Otherwise \(LG-SR\) has degree at most eight and vanishes
at all at least eight active labels, hence is a nonzero
multiple of their squarefree hull \(K\). Each label has
one nonzero amplitude: at a root of \(L\) the fit gives
\(R=0\); if also \(G=0\) the clock identity gives \(S=0\)
and a double root of \(LG-SR\). Thus \(G\ne0\) there and
\(G=HS\) fixes the amplitude. Also \(R,G\) are coprime,
since any common root belongs to the active hull and
would force the excluded common \(L,G\) root. The local
trace \(1,T,H\) is now all class indicators (separate
mask, clean and active states even at the same clock).
Rank sixteen counts one mask, eight active classes and
a clean class at every one of the seven roots of \(G\).

Pairing \(H\mathcal P_3\subset F_6\) with scalar \(\mathcal P_6\)
under the weight \(w\) gives the \(wH\) moments through nine.
They make all eight active pools zero, hence each active class
has weighted sum zero. The mask has weighted sum zero separately,
by \(w(T)=0\); also \(q(T)=0\) since \(T\in W_8\).
Clean ordinary class sums are the positive
fixed Lobatto weights \(\beta_r^0\). This does not
force the ordinary sum of an active or mask class
at forward clock 1 to vanish. The \(qH\)-pools kill
degrees through six by \(q\mathcal P_3\subset M_7\)
and \(H\mathcal P_3\subset F_6\). They are not all
zero: otherwise \(G=G(\tau)T+HS\) confines the
scalar \(q\)-pools to the seven roots, where moments
through nine kill them, and the local trace would
put \(q\) in \(V\). Therefore the eight \(qH\)-pools
are a nonzero multiple of \(1/K'\), all nonzero.
Testing \(q\mathcal P_3\) on
\(\Theta\mathcal P_2\subset E_6\) gives clean sums
\(\lambda/(R(r)G'(r))\), with \(\lambda\ne0\):
if it were zero the scalar \(q\)-moments would
kill the eight active sums too.

On clean rows \(F_8\subset W_8\) reads only its scalar part,
of degree at most six, anchored at zero and orthogonal to
\(\mathcal P_4\) for \(1-x\) by the paid pure tests. The
[shared trace calculation](DIRK14-LAST-WEIGHTED-LOCAL-CUBIC.md#4-transfer-to-the-fixed-five-forward-and-three-reverse-evaluations)
puts these reads in \(\mathbb R(L_6+L_7)\).
Apply the [two clean refunds](DIRK14-LAST-WEIGHTED-LOCAL-CUBIC.md#the-two-clean-refunds)
with \(Q=R\) at the first two distinct proper clean clocks \(a,b_*\):
\(F_7\) vanishes on every clean row and \(R,G\) are coprime. The five tests
give the cofactor below, fixing \(R\) up to scale with nonzero
quartic coordinate.

Project in actual reverse order by class sums at the
last reverse (earliest forward) representatives.
Then \(N'=\pi N\iota\) is triangular, \(\ker\pi=V\),
\(B=\pi b,\ W=\pi q\). Only anchored \(p(y)\) are used
at \(y=1-c\), since the omitted two inverse rows are
at zero. For \(\deg p\le5\),
\[
 N'(Bp)-B Jp\in W\mathcal P_2,\qquad N'W\in W\mathcal P_2 .
\]
The actual scalar discrepancy is padded \(M_6\).
For the two insertion corrections \(q,\ker\pi\)
are in \(M_5=V+q\mathcal P_1\) and advance to \(M_6\).
No fourth-space refund is used.

Let \(y_1,\ldots,y_6\) be the proper clean labels in
retained reverse order, so \(a=1-y_6,\ b_*=1-y_5\);
the origin representative is last. The ratios
\(V_i=B_i/W_i\) are proportional to
\(R(1-y_i)G'(1-y_i)\beta_{1-y_i}^0\). For
\(p=y\prod_{i=1}^3(y-y_i)\), both \(Bp\) and \(Byp\)
vanish before the fourth proper clean class. This
includes active and mask classes at \(y=0\), even if
their ordinary weight is nonzero. At an earlier active
class \(W\ne0\) and both ideal outputs vanish, so the
two quadratics fitted through \(V_i Jp(y_i)\) and
\(V_i J[yp](y_i)\) at \(i\le3\) would have a common
root. The replay rules this out in all orders.

Fit anchored \(\deg h\le4\) by \(h(y_i)=1/V_i\)
at the first four proper clean labels. Now \(Bh=W\)
through the fourth (the mask has \(W=0\) and silent
anchored input). The two quadratic caps and causality
would make the four values \(V_i Jh(y_i)\) quadratic.
Their third divided difference is nonzero in every
order, the contradiction.

Run python3 -B dirk14-saturated-fifth-origin/proper.py --invariant-fourth
from this research directory. The existing scalar
helpers check thirty forward pairs and \(6!\) reverse
orders. The products (resultants, mixed differences)
are \((1276,85),(166098,54511),(168046,154115)\) at
the split primes \(1361,202751,202987\). The fixed
roots are simple and all fitting divisors have unit
reductions; a zero at any real fixed-root assignment
would force the full product zero at a split place.
This proves the fourth-space equality, not an exclusion
of the remaining zero-pool rank-14 chart.

## 6. No zero weighted head pools at rank fourteen

Keep \(t=18,z=1,f_5=4,k=2,r_8=14\) in the same real
normalized chart, and assume the numerical \(wH\)-pools
vanish. This subcell is impossible. It suffices to
separate the literal class trace from a single exceptional
fibre. This does not address live nonzero scalar leakage
or other DIRK14 width-20 subcells.

**Actual classes and tap fits.** The \(wH^2\)-pools vanish:
the clock identity confines them to \(S=0\), and the moments
through six vanish by pairing \(H\mathcal P_3\) with itself
under \(w\). Here \(S\ne0\) since there are at least eight
active labels. The scalar \(w\)-pools are the fixed weighted
Lobatto masses by the same identity, \(w(T)=0\), and the
weighted moments through twelve. First suppose \(H^2\in X\).
On each unmasked fibre \(H^2\) is affine in \(H\), so there
are at most two amplitudes and the local trace \(1,T,H\)
gives all \((c,T,H)\)-class indicators. At a fixed root
without a clean class the one or two nonzero amplitudes
would have zero weighted mass by the two vanishing head
moments, contrary to its positive fixed mass. Thus every
fixed root has a clean class and at most one nonzero
unmasked amplitude. Off the roots \(G=HS\) fixes that
amplitude. The clean class may contain duplicates: use
its earliest forward representative throughout, and
aggregate only actual prefix taps. Since the full localized head span is
weighted orthogonal to the positive scalar \(\mathcal P_6\),
rank sixteen gives \(16=7+1+m\), so \(m=8\). Active and
mask ordinary class sums are zero except possibly at
\(c=1\), which is silent in all anchored inverse inputs.
Clean sums are the fixed positive \(\beta_r^0\).

Write \(K\) for the eight-label active hull. As in §5 the
\(qH\)-pools are \(\kappa/K'\) with \(\kappa\ne0\), and
\(q(T)=0\). The scalar \(q\)-pool fraction is
\(\kappa S/(G K)\): its off-grid residues follow from the
clock identity; shares have \(S=0\), so only simple poles
are possible. Its degree gap is at least eleven, hence
the remaining fixed-node differences vanish by moments
through nine.

At an actual proper clean row \(a\), let \(K_a\) be the
hull of active labels already occurring strictly before
it, \(m_a=\deg K_a\), and \(L_a=K/K_a\). The scalar taps
to each earlier active class, multiplied by its common
\(H\), annihilate degrees through three since
\(A(H\mathcal P_3)\subset F_7\); \(AT\in F_4\) gives zero mask tap sum.
At the first proper clean, \(m_a\le4\) would kill all the
active taps by Vandermonde and demand incompatible
diagonals \(a/2\) and \(a/3\) with only 0 and \(a\) left.
Thus \(m_a\ge5\) there and at later cuts. Let \(U_a\) be
the numerator of those \(H\)-weighted taps over \(K_a'\),
\(\deg U_a\le m_a-5\). The scalar tap fraction is the
interval-\([0,a]\) quadrature on the seven fixed \(G\)-roots
plus \(S U_a/(G K_a)\): as for \(q\) the off-grid residues
match and the shared poles are only simple. Its degree
gap is at least eight, and the actual scalar primitives
through input degree six are exact on the clean row.

Write \(I_a(r)=J[G/(x-r)](a)\) at a proper fixed root \(r\).
If \(r\) is a proper clean row later than \(a\), there is
no clean tap at \(r\) yet. At \(r\notin K_a\) this gives
\(S(r)U_a(r)/K_a(r)=-I_a(r)\); since \(I_a(r)\ne0\),
\(S(r)\ne0\) and \(r\) cannot be active anywhere. At a
share in \(K_a\), subtract the actual scalar head tap
\(U_a(r)/(H_rK_a'(r))\) from the residue comparison:
\((G'(r)/H_r-S'(r))U_a(r)/K_a'(r)=I_a(r)\).
At a share the actual \(q\)-head sum is \(\kappa/(H_rK'(r))\),
whereas the scalar \(q\)-residue is \(\kappa S'(r)/(G'(r)K'(r))\).
Subtracting gives in both cases
\[
 q_{\rm clean}(r)=-\frac{\kappa I_a(r)}
                        {G'(r)U_a(r)L_a(r)}.                 \tag{1}
\]
All divisors here are nonzero. In particular a later
proper shared clock must already have a mismatched head
before \(a\).

**One causal projection, three clean cuts.** Sum classes
at their last reverse representatives, with zero insertion
elsewhere. Write \(N'=\pi N\iota,\ B=\pi b,\ Q=\pi q,\ y=1-c\),
so \(\ker\pi=V\) and \(N'\) is lower triangular. The true
anchored inverse scalar discrepancies for degrees \(4,5,6\)
are padded \(M_5,M_6,M_7\) respectively (both omitted rows
are at \(y=0\)). The insertion from \(V=M_4\) advances into
\(M_5\). Thus the respective projected error caps are
\(Q\mathcal P_1,Q\mathcal P_2,Q\mathcal P_3\), and also
\(N'(Q\mathcal P_1)\subset Q\mathcal P_2\) by
\(q\mathcal P_1\subset M_5\).

For clean \(a\), use the monic anchored degree-six input
\(p_a=y\prod_{r\ne a}(y-(1-r))\) over the other five proper
fixed roots. Write \(F_a=\prod_{r\ne a}(x-r)\),
\(S_a(x)=\int_x^1(1-u)F_a(u)\,du\), so
\(Jp_a(1-x)=-S_a(x)\). The input \(Bp_a\) and actual
advance vanish on the strict forward suffix after \(a\).
The error \(Q P_a(c)\), \(\deg P_a\le3\), has
\(L_a\mid P_a\) by its zeros at all those late heads,
where \(Q\ne0\) and the ideal output is zero (also at
\(y=0\)). At each later proper clean \(r\),
\(q_{\rm clean}(r)P_a(r)=\beta_r^0 S_a(r)\).

The single-cut ratio cancels by Fubini:
\[
 \beta_r^0 G'(r)S_a(r)=\nu_a I_a(r),
                  \qquad \nu_a=\beta_a^0(1-a)F_a(a).
\]
Indeed integrate \((1-x)L_a^D(x)J[xL_r^D](x)\) in both
orders, with \(L_r^D=D/((x-r)D'(r)), D=G/x\).
Exact Lobatto quadrature through thirteen reads only \(a\)
in the first order and only \(r\) in the second. Therefore
(1) gives \(P_a=-\nu_a U_a L_a/\kappa\) whenever there
are more than \(m_a-5\) later proper clean reads. Also,
\([x^3]P_a\) is common across cuts: the anchored monic
degree-six inputs differ by degree at most five, and that
projected error cap is quadratic in the **same** \(Q\)
direction, nonzero on all eight active labels.

Let \(a,b,c_*\) be the first three distinct proper clean
labels. Already \(m_b\le6\) is impossible: pad \(U_a\)
by \(K_b/K_a\) and compare (1) from \(a,b\) on the four
remaining proper roots. The two affine unknowns have a
nonzero \(4\times4\) fixed determinant in every order.
If \(m_{c_*}\le7\), pad each numerator to
\(Z_i=U_i K_{c_*}/K_i\), \(i=a,b,c_*\), of common
degree cap \(d=m_{c_*}-5\le2\). The four contacts
\(I_a Z_b=I_b Z_a\) and three contacts \(I_a Z_{c_*}=I_{c_*}Z_a\)
follow from (1) at the respective later roots (the shared
clock guard keeps the cancelled factors nonzero).
The inverse fits apply at all three cuts since there are
five, four, three later clean reads. In
\(P_i=-\nu_i Z_i L_{c_*}/\kappa\), their common cubic
coefficient gives two linear equalities on
\(\nu_i[x^d]Z_i\), hence on \(\nu_i[x^2]Z_i\) after padding
to quadratics (both trivial when \(d<2\)).
The nine homogeneous contacts have nonzero \(9\times9\)
determinant in every ordered triple. Thus all eight active
classes have debuted before the third proper clean.
The mask representative is at the first nonzero forward
physical clock, where \(C(2)\) gives cubic defect
\(\tau^3/6\ne0\) (see the [local-cubic proof](DIRK14-LAST-WEIGHTED-LOCAL-CUBIC.md#5-a-one-dimensional-forward-core-forces-the-fourth-pure-rank-to-be-two)).
The origin representative is the literal first row.
So neither interleaves in the first four retained
inverse rows, which are proper clean.

**Four-read contradiction.** Call those four distinct
reflected roots \(x_i\), and put \(V_i=B_i/Q_i\ne0\) on
them by (1). For \(p_k=y\prod_{i=1}^k(y-x_i)\), \(k=3,4\),
the causal scalar caps above make \(V_iJp_3(x_i)\) affine
on the first three and \(V_iJp_4(x_i)\) quadratic on all
four. Denote the two divided-difference rows by \(A_i\)
and \(B_i^*\) (with \(A_4=0\)). A fixed unit pivot
\(A_3B_4^*\ne0\) expresses the four \(V_i\) as linear
forms \(L_i(X,Y)\), with \(X=V_1,\ Y=V_2\).

Fit anchored degree-four \(h_0,h_1\) by \(1/V_i,x_i/V_i\)
respectively. The actual prefix equalities \(Bh_0=Q\),
\(Bh_1=yQ\), and \(N'(Q\mathcal P_1)\subset Q\mathcal P_2\)
make each list \(V_i Jh_j(x_i)\) quadratic, since the
scalar degree-four error is affine. If \(l_j\) are the
four cardinal polynomials and
\(\Delta_i=\prod_{k\ne i}(x_i-x_k)\), these two third
differences say
\[
  \sum_{i,j}\frac{J[y l_j](x_i)}{\Delta_i x_j}
       \frac{V_i}{V_j}=0,\qquad
  \sum_{i,j}\frac{J[y l_j](x_i)}{\Delta_i x_j}
       \frac{x_j V_i}{V_j}=0 .
\]
Clear the actual nonzero product of the four \(V_i\)
and substitute the \(L_i\). The two homogeneous quartics
would have the common projective zero \((X,Y)\ne(0,0)\).
The eight degree-seven shifts have a nonzero Sylvester
determinant in every order, ruling out every such zero,
including at infinity. No moving value is normalized in
the fixed-root test.

**The exceptional trace.** It remains to rule out \(H^2\notin X\).
First \(wT\in M_3\subset V\) by true grade-three/grade-ten
pairing and clock locality. Also \(wH,CwH\in M_5\) by the
true \(H,CH,C^2H\in F_5\) lifts. Comparing the two affine
multipliers gives \(wH\equiv k_0q\bmod V\). If \(k_0\ne0\)
the zero \(wH\)-pools kill the scalar \(q\)-pools; the clock
identity and \(q(T)=0\) then confine the \(qH\)-pools to
\(S=0\), where their moments through six kill them. The
local trace would give \(q\in V\). Thus \(wH,wT\in V\).

We need the actual two local reverse pivots, before any
class interpretation. The first raw nonzero \(yb\) pivot
at \(s\) has diagonal \(s/2\) by \(D_2=0\), and
\(d=D_3\) first reads there as \(b_i s^3/6\ne0\).
Strict growth gives \(M_3=\mathbb R d\subset M_4=V\).
Localize \(u=d|_s\) and choose a local second axis \(e\)
with zero at the first pivot, so \(d=u+\lambda e\)
(take \(u=d,\lambda=0\) if \(V\) is all at \(s\)).
Project causally off \(u\) at the first pivot with base
\(B_s\), operator \(N_s\), \(E=\pi_s e\),
\(R=\pi_s Nu\) and \(\kappa_s=b_i/u_i\).
The actual mates are
\[
 N_s(B_s y)=B_s y^2/2-\kappa_s sR,\qquad
 N_s(B_s y^2)=B_s y^3/3+\lambda E-\kappa_s s^2R .
\]
Since \(Nd\in V\) and \(e\) has zero at the erased pivot,
\(R=\theta E-\lambda N_s E\) for some \(\theta\). Hence
\(R=0\) strictly before the first \(E\) pivot, where the
two mates disallow any earlier retained weighted row.
If the \(E\) pivot were unweighted and \(\lambda\ne0\),
the first mate would give \(R=0\) there and the second
\(E=0\). If \(\lambda=0\), \(R=\theta E\ne0\) (otherwise
the first retained weighted row has incompatible
diagonals; one exists by the preserved first moment).
Its first mate then also disallows an unweighted pivot.
Thus the second local pivot is weighted at \(t_*\ne0\).
It cannot have \(t_*=s\), when \(\lambda=0\): subtract
\(s\) times the first mate from the second there, with
zero input through that row but ideal difference
\(-B_s s^3/6\ne0\).

Because \(v^2=L^2H^2\in W_8\subset X\), any failing
\(H^2\)-trace is at the root \(\ell\) of \(L\); its
three or more unmasked amplitudes force
\(G(\ell)=S(\ell)=0\). The local axis there detects
\(H^2\), and the other one kills it. But \(d\) kills
the genuine \(H^2\in F_{10}\); thus \(d\) is local
on the other axis \(u=d\), and the exceptional axis
is exactly the second pivot \(t_*=1-\ell\).

Project causally off both axes, with zero reinsertion
at their two pivots. For anchored \(p\) through degree
three the true scalar error is padded \(M_4=V\).
The insertion differences are fixed pivot ratios of
\(bp\), thus fixed multiples of \(d\,p(s)\) and
\(e\,p(t_*)\). Precisely the first ratio is \(\kappa_s\) and the second
is \(\kappa_*=(B_s)_{i_*}/E_{i_*}\) at the second pivot.
The first term advances to zero in the quotient by
\(Nd\in V\). At the actual first nonzero retained \(By\)
row, of clock \(a\), the one coefficient
\(\eta=\kappa_*(\pi Ne)_a/B_a\) is thus common to
\[
 \delta a^j=a^{j+1}/(j+1)-\eta t_*^j,\qquad j=1,2,3 .
\]
Adjacent elimination gives
\(\eta t_*(a-t_*)=a^3/6\) and
\(\eta t_*^2(a-t_*)=a^4/12\), so \(a=2t_*\).

The localized \(G(c)w=G(\tau)wT+S(c)wH\in V\) puts
the ordinary base at each off-grid clock in \(V\)
by dividing by \(G(c)(1-c)\) there, so the double
projection erases it. No division is used at \(y=0\),
which is on-grid and silent. The pivot covectors are
local and kill constants, so the projections preserve
the first moment \(1/2\). Thus \(a\) and
\(t_*=1-\ell\) are both nonzero fixed reflected labels.
If \(t_*=1\), then \(a=2\) is outside the grid, and if
\(a=1\), \(D(1/2)=-5/64\ne0\). For two proper labels,
the Euclidean remainders of \(D(x),D(2x)\) modulo 5
are \(2+4x+4x^5,\ 3+2x+4x^2,\ 2+3x,\ 4\);
both leading coefficients are units. Thus the
characteristic-zero polynomials have no common
root. This also excludes the exceptional trace.


Run python3 -B dirk14-saturated-fifth-origin/proper.py --zero-pool
from this research directory. At split primes
\(1361,202751,202987\), the products over 30 clean pairs
and 120 clean triples are respectively
\((848,1360),(168513,78975),(133943,191273)\).
For the 360 ordered proper four-tuples the products are
\(533,45589,104137\) at \(1237,202751,202987\), respectively
(1361 is unused for this latter gate). All interpolation
and pivot divisors reduce to units. The determinants use
only fixed roots, so a characteristic-zero zero would
force a zero among the fixed orders at a split place.

## 7. Two fixed-origin constraints on live scalar leakage

Keep \(t=18,z=1,f_5=4,k=2,r_8=14\). If the numerical
\(wH\)-pools are live and the scalar eighth component of
\(v^2\) is nonzero, then \(S(0)=0\) and the reduced head-pool
numerator below is constant. Neither conclusion assumes
constant \(L\), a literal \(H^2\)-trace, or local pivots.
This narrows but does not exclude the remaining subcell.

Let \(K\) be the active hull of degree \(m\), and write
the \(wH,wH^2\) pools as \(U/K',W/K'\). Pairing
\(H\mathcal P_3\subset F_6\) with \(\mathcal P_6\) and
with itself under \(w\) pays their moments through nine
and six (ordinary total grade at most thirteen), so
\(\deg U\le m-11,\ \deg W\le m-8\). The clock identity
gives \(SW=GU\) by comparison at all active labels.
With \(d=\gcd(G,S)\), \(G=dG_1,\ S=dS_1\), write
\(U=S_1 U_0,\ W=G_1 U_0\) with \(U_0\ne0\).
Here \(S\ne0\) since the live pools need at least eleven
labels.

The scalar \(w\)-pool Cauchy fraction differs from the
fixed weighted Lobatto fraction by \(S U/(G K)\).
Its residues match off-grid by the clock identity and
there is no double pole on a shared root (there \(S=0\)).
The degree gap is at least fourteen, so the remaining
fixed-node difference vanishes by the weighted moments.
Write \(v^2=\sigma Z+H R_5+\text{mask}\) with
\(Z=H_8\) in the degree-six representative modulo \(G\)
and \(\sigma\ne0\). The fixed \(wZ\) fraction is
\(\lambda x/G\) with \(\lambda\ne0\), by its zero at the
origin and its five vanishing moments. Pool the square:
\[
       G L^2 W-(\sigma Z S+G R_5) U=\sigma\lambda xK .
\]
There are no polynomial parts when multiplying the two
head fractions by \(L^2,R_5\), or the scalar difference
by \(Z\), by their degree gaps; the mask has zero
weighted sum. In particular \(d U_0\mid xK\).

**Origin.** The live Gram argument of §1 again gives
radical \(\mathbb RT\) on \(X\) and
\(F_6^\perp\cap X=E_6\). At the literal first row real
\(C(2)\) gives \(c_1^2/2=0\), so the origin fibre exists.
If \(S(0)\ne0\), all its \(H\)-entries vanish. The local
unit \(e={\bf1}_{c=0}\) belongs to \(X\) and is orthogonal
to \(F_6\), hence is a genuine \(E_6\) vector. Its weighted
mass \(\chi_0\ne0\), since otherwise \(e\) would be
radical outside the mask (the local trace is constant
there). Comparing scalar moments gives model
\((\chi_0/\omega_0)\) times the fixed \(G\)-cardinal at
zero, with \(\omega_0>0\) the fixed weighted mass.
As in §1 the pure component is isotropic and orthogonal
to scalars. Taking the norm gives
\(\chi_0=\chi_0^2/\omega_0\), hence \(\chi_0=\omega_0\).
The scalar Cauchy residue at zero then gives \(U(0)=0\)
since \(S(0)K(0)\ne0\). From \(SW=GU\), \(x^2\mid W\).
Both terms on the left of the square identity are
divisible by \(x^2\) since \(G(0)=Z(0)=0\), while the
right has simple \(x\). Thus \(S(0)=0\).

**Reduced numerator.** At any active clock \(r\), the
localized \(H_r={\bf1}_{c=r}H\) belongs to \(X\) by clock
invariance. The local trace \(a+bT+cH\) pairs with \(H_r\)
as \(a\mu_r+c\eta_r\), where \(\mu_r,\eta_r\) are the
two weighted head pools. If \(U_0(r)=0\), both pools
are zero, contradicting the radical because \(H_r\ne0\)
and \(TH_r=0\). This uses no sign or equality of individual
weights. In the real polynomial ring \(xK\) splits into
the actual active labels and zero. Thus \(dU_0\mid xK\)
can leave only an origin factor for \(U_0\); when the
origin is inactive its simple \(x\) is already in \(d\)
by \(S(0)=0\). Hence \(U_0\) is constant.
