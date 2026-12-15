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
part (§4). In the whole rank-14 subcell \(M_4=V\) by §5;
this equality alone does not exclude the remaining cases.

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

This excludes only the rank-14 live-pool, scalar-free square.
The rank-14 zero-pool and nonzero scalar-part cases are
not excluded here.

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

The [five forward evaluations](DIRK14-LAST-WEIGHTED-LOCAL-CUBIC.md#4-transfer-to-the-fixed-five-forward-and-three-reverse-evaluations)
now apply to \(\Theta\) and the first two distinct
proper clean labels \(a,b_*\). The first commutator
on \(C\Theta\) is zero on clean rows. The second, on
\(C(C-a)\Theta\), is in \(F_8\subset W_8\). Its scalar part
vanishes at the literal origin and is orthogonal to
\(\mathcal P_4\) for weight \(1-x\). Within the degree-six
representatives modulo \(G\) this is one line: after
factoring out \(x\), the five tests are independent by
positivity for weight \(x(1-x)\). The line is represented by
\(H_8=L_6+L_7\) modulo \(G\). At a proper root \(a\) of
\(G\), the Legendre derivative identity gives
\(H_8(a)=2aL_7(a)\ne0\). The second commutator is zero
at \(a\) by causality, so it kills that line on all clean rows.
The two actual diagonals are zero and the five reads are
\[
 J[xR](a)=J[x^2R](a)=J[x(x-a)R](b_*)=0,\qquad
 J[x^3R](a)+\gamma H_8(a)=
 J[x^2(x-a)R](b_*)+\gamma H_8(b_*)=0 .
\]
The higher pure errors have the same scalar coefficient
because their difference is grade at most seven. The
five-row cofactor below fixes \(R\) up to scale and
has nonzero quartic coordinate.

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
