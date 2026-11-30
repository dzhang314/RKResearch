# Original real DIRK14 M4 invisible one-one: a zero late strip and the Euler shadow

**Scope.** Continue the original real ordinary lower triangular
width-19 order-14 \(M_4\), full-\(E_{11}\), invisible \((k,z)=(1,1)\)
cell from the
[literal tail](../dirk14-m4-one-one-invisible-tail/README.md)
and the
[late-head exclusion](../dirk14-m4-one-one-invisible-late-head-exclusion/README.md).
Every retained head representative already precedes the second
proper forward clean. This note concerns the remaining case
with one or more heads *between* the first and second proper
forward cleans. It forces a genuine zero triangular block and
a two-scalar necessary Euler equation with a new grade-nine
nonlinear contact. It does not exclude that entire case or
the case in which all heads precede the first proper clean.

## 1. At most four late heads and the actual zero block

Use \(w,P,L,K,G=xD,H\), the actual \(F_\ell,M_\ell\) bands, and
the causal class quotient from the late-head proof. In particular
\(E_8=P_7(c)+\mathbb RH+w\mathcal P_5(c)\); the grade-eight clean
line is \(H_8=L_6+L_7\), and the grade-nine clean trace is
\(\operatorname{span}(H_8,H_9)\), \(H_9=L_5-L_7\).
Here the \(L_j\) are shifted Legendre, and \(L\) without subscript
is the constant/affine fourth factor. At any proper knot \(r\)
one has \(H_8(r)\ne0\) and \(3H_9(r)=13(r-1)H_8(r)\).
All true stage vectors through grade ten are constant on literal
classes. Positive \(\beta\) lives only on the eight fixed Lobatto
clean classes. This involves no sign claim on individual
weights of the single doubled class.

Write \(a,b_2\) for the first and second proper forward clean
clocks, and let \(d_*\) be the number of actual head representatives
strictly between them. The five proper retained reverse cleans
corresponding to forward proper numbers six down to two are
before any head in that direction. Their actual clock set is
\(y_1,\ldots,y_5\). Use
\(p(y)=y\prod_{i=1}^5(y-y_i)\). The scalar input \(\beta p\) is
zero through those five cleans and through all intervening heads
before the sixth clean. Its actual degree-six signed primitive
has discrepancy in \(W\mathcal P_4\): the original error is in
\(M_7^0=\mathbb Rd+q\mathcal P_4\) and the discarded local line
advances into \(M_4\), giving at most an affine correction.
The fitted multiplier is not identically zero: if it were,
\(J_y p\) would vanish on all five proper nodes and at zero,
where its derivative \(p\) vanishes too. That would give six
distinct double roots in degree seven. Every head before the
sixth proper is an actual \(W\)-live zero of this multiplier.
Hence \(1\le d_*\le4\).

For each such head \(\xi\), use the shadow construction in §2 of
the preceding packet. Its *construction*, including the
\(\gamma\ne0\) unequal-center argument, uses only that the
selected head is after the **first** proper clean \(a\); the
second proper clean was used later only for more contacts.
The resulting genuine \(\Phi_\xi\in E_6\) is supported on the
cleans and its one selected head class, with model
\(F=x(x-a)Q\ne0\), and is zero through the actual row at \(a\).
In particular \(JF(a)=0\) from its true grade-seven primitive
there. At the chosen head its literal value is nonzero. Off
the active pole it is \(\Omega(\xi)/L(\xi)^2\), where
\(\Omega=K/(x-\xi)\). At a selected simple active pole it is
\(\xi(\xi-a)(P/L)(\xi)\), nonzero since \(G(\xi)\ne0\)
and \((P/L)(\xi)\ne0\).

For each actual \(K_A\Phi_\xi=(CA-AC-A^2)\Phi_\xi\in F_8\),
the zero at \(a\) kills the one clean scalar line. Its mask
component is zero too: the first mask representative is the
first nonzero forward row, strictly earlier than \(a\), and
the triangular commutator is zero there with \(w=0\).
Thus \(K_A\Phi_\xi=wR_5(c)\) with \(\deg R_5\le5\).
On all \(9-d_*\) heads preceding \(a\), the input and advance
are zero by the whole actual prefix. Therefore:

* For \(d_*\le3\), \(K_A\Phi_\xi=0\) for **every** selected head.
* For \(d_*=4\), the possible commutator is the single line \(w\)
  times the monic hull of the five early head clocks. This
  direction is nonzero at each of the four distinct late heads.
  If the selected head is not the first late representative,
  its commutator is also zero at the first late head by
  triangularity. Thus those last three commutators vanish
  identically.

The late heads form a literal contiguous block between \(a\)
and \(b_2\): the origin and mask representatives are earlier,
all other weighted classes are cleans or terminal, and the
only raw later copy is stage 18, after this cut. For the unique
input at a selected late head, the commutator restricted to
this block is its nonzero value times the corresponding
column of the actual block commutator. Equivalently, this also
holds on the trailing three-head block in the four-head case:
any two-step matrix path between those rows stays in that
contiguous subblock by triangularity. On the whole late block
if \(d_*\le3\), and on its trailing three if \(d_*=4\), we have
\(C_\Lambda A_\Lambda-A_\Lambda C_\Lambda-A_\Lambda^2=0\).
Its diagonal is \(-A_{ii}^2\), so it vanishes. Induction along
subdiagonals now forces every off-diagonal entry zero: the
square only uses shorter subdiagonals, and \(c_i-c_j\ne0\)
for these distinct head clocks. This is an actual zero
submatrix, not a declaration of numerical compression.

In particular let \(\xi\) be the latest forward head.
Its genuine individual diagonal is zero and \(K_A\Phi_\xi=0\).
For the rest of the proof write \(\Phi=\Phi_\xi\) and
\(h_\xi=x-\xi\). The vector \(A\Phi\) vanishes through the
latest head row because \(\Phi\) first has a nonzero value
there and its diagonal is zero. The actual \(A\Phi\in E_7\)
has the same value on any later raw head or mask copy, so it
is a genuine clean-only vector, not just projected clean-only.

## 2. A two-scalar Euler equation from the full original primitive

On clean rows \(A\Phi=JF(c)\) by its true grade-seven primitive.
Write \(A\Phi-JF(c)=u+wR_4(c)\), where \(u\in\mathbb RH\);
both sides of the \(w\)-fit are evaluated on actual head rows,
where \(u=0\). The polynomial
\(L^2 JF+P R_4\) vanishes on all nine distinct head clocks and
has degree at most nine. Compare its constant multiple of
\(K\) with \(L^2G+SP=tK\), \(t\ne0\).
For some \(\ell\), this gives
\[
             L^2(JF-\ell G)+P(R_4-\ell S)=0 .
\]
For constant \(L\) (quintic \(P\)), or affine inactive \(L\)
coprime to \(P\), this shows \(JF=\ell G+P V_2\), with
\(\deg V_2\le2\). For an affine simple active pole \(\theta\),
write \(P=L Q_0\); cancelling one formal factor \(L\) makes
\(Q_0\mid JF-\ell G\) and \(R_4(\theta)=\ell S(\theta)\),
since \(Q_0(\theta)\ne0\). At the actual pole head,
\(JF(\theta)+w_*R_4(\theta)=0\) and
\(G(\theta)+w_*S(\theta)=0\), hence the difference \(JF-\ell G\)
also vanishes at \(\theta\). This supplies the remaining
factor \(L\) in \(P\). The same degree cap for \(V_2\) follows
from \(L^2 V_2=\ell S-R_4\). There is no division by the
physical value of \(L\) on a pole head.

At \(0,a\), \(JF\) and \(G\) vanish and \(P\ne0\), so
\(V_2=\nu x(x-a)\). If the selected head is not the active
pole, the shadow relation
\(G=t(x-\xi) F+\gamma x(x-a)P\), \(\gamma\ne0\),
eliminates \(P\). If the selected head is the active pole,
\(P=(x-\xi)Q\) already eliminates it. In both cases
\[
                  JF=\alpha G+\lambda(x-\xi)F.                      \tag{E}
\]
This also gives the actual full physical identity
\[
                  A\Phi=\alpha e_s+\lambda(C-\xi)\Phi.               \tag{P}
\]
Indeed \((C-\xi)\Phi\) is clean-only, all raw copies are
accounted for, and the clean samples are exactly (E).

Here \(\alpha\ne0\): if \(\alpha=0\), differentiate (E) and
compare the powers of \(x-\xi\). Unless \(F=0\), at most one
monomial can be nonzero, but \(F\) has the distinct roots
\(0,a\). Also \(\lambda\ne0\), since otherwise
\(F=\alpha G'\) and \(G'(0)=1\) contradicts \(F(0)=0\).
For \(j=0,\ldots,6\), write \(F_j\) for the Taylor coefficient
about \(\xi\) (no derivative factorial left implicit), and
\[
 U_j(\xi)=\sum_{m=j}^{6}\binom{m}{j}[x^m]G'\,\xi^{m-j}.
\]
The differentiated equation is
\[
             (1-(j+1)\lambda) F_j=\alpha U_j(\xi).                   \tag{T}
\]
The leading \(U_6=3003\ne0\) excludes \(\lambda=1/7\)
and forces \(\deg F=6\). The other six resonances
\(\lambda=1/(j+1)\), \(j=0,\ldots,5\), are all excluded
by the exact arithmetic below. Thus \(F/\alpha\) is
explicitly determined by just \(\xi,\lambda\), and the two
anchors \(F(0)=F(a)=0\) are exact equations in these scalars.

## 3. Genuine higher contacts, including the literal next tap

Use (P), \(Ae_s=0, Ce_s=e_s\), and \(K_A\Phi=0\). For
\(\Psi=(C-\xi)\Phi\) this gives the unprojected equality
\[
 (1+\lambda)A\Psi
       =\alpha(1-\xi)e_s+\lambda(C-\xi)^2\Phi.                       \tag{P2}
\]
At the actual \(b_2\)-clean, \(b_2-\xi\ne0\) and
\(\Phi_{b_2}=F(b_2)\ne0\): these follow from the real clean
ratios of the shadow, including if the selected head is
the pole. Since \(e_s=0\) there, (P2) excludes
\(\lambda=-1\). Moreover \(\Psi\) is zero on the whole
strict prefix of \(b_2\); its head exception was killed
by \(C-\xi\). If \(i\) is that literal \(b_2\)-row and
\(j\) is the **first** representative of \(\xi\), then
\[
 A_{ii}=\frac{\lambda}{1+\lambda}(b_2-\xi),\qquad
 A_{ij}\Phi_j=\frac{\lambda^2}{1+\lambda}(b_2-\xi)\Phi_i\ne0.
\]
The second equality subtracts the explicit diagonal
contribution from (P); the only other possible earlier
nonzero input is this literal head \(j\).
Thus this is an actual nonzero next tap, irrespective of
where the later physical copy lives.

Finally \(K_A\Psi\in F_9\) is zero through the actual
prefix before \(b_2\), and hence on every head and mask
class (any raw later copy agrees through grade ten).
Its clean sample line is forced by the earlier proper
zero at \(a\):
\[
         (K_A\Psi)_{\mathrm{clean},r}
                   =\chi(r-a)H_8(r)\qquad(r\ \text{proper}).
\]
The coefficient \(\chi\) is nonzero, because at \(b_2\)
the value is the literal pivot square
\(-A_{ii}^2\Psi_i\ne0\). Its origin value is zero and
\(q\) at the terminal is zero. Test this **actual**
grade-nine vector against \(q,cq\in M_4\), not against
the unearned \(c^2q\). At each proper clean \(r\ne a\)
the actual signed residue is \(-\eta t/(P(r)G'(r))\).
Let \(K_a=D/[429(x-a)]\), the monic hull of the other
five proper knots. Since
\(G'(r)=429r(r-a)K'_a(r)\), the two paid reads imply
\[
    \sum_{K_a(r)=0}\frac{p(r)}{K'_a(r)}
                  \frac{H_8(r)}{rP(r)}=0\qquad(\deg p\le1).
\]
Hence those five samples of \(H_8/(xP)\) fit one quadratic,
by the highest two Lagrange-coefficient tests. Because
\(H_8(r)=2rL_7(r)\) and
\(P(r)\) is a common nonzero multiple of \((r-\xi)Q(r)\),
this is equivalently the necessary fixed polynomial
congruence for some \(B_2\in\mathcal P_2\):
\[
               (x-\xi)Q(x) B_2(x)\equiv L_7(x)\pmod{K_a(x)}.         \tag{C}
\]
Only \(q,cq\) were used; no assertion of an affine fit is paid.
Equation (C), together with the nonresonant (T) and the two
anchors, is a two-parameter necessary algebraic system:
the three coefficients of \(B_2\) are given by interpolation
on any three of the five nonzero denominators. This formulation
does not assert absence of real solutions of the system.

## 4. Exact exclusion of the six positive parameter resonances

Scale \(F\) by \(\alpha^{-1}\). If \(\lambda=1/(j+1)\) for
\(j=0,\ldots,5\), then \(U_j(\xi)=0\) by (T). The other
coefficients are fixed, and
\[
 T_j(x,\xi)=\sum_{k\ne j}\frac{j+1}{j-k}U_k(\xi)(x-\xi)^k,\qquad
 F=T_j+\rho(x-\xi)^j
\]
for a scalar \(\rho\), with \(0\le k\le6\) in the sum.
The two anchors therefore require
\[
 B_j(\xi,a)=(a-\xi)^jT_j(0,\xi)-(-\xi)^jT_j(a,\xi)=0 .
\]
This last elimination uses no division by a potential zero
of \(a-\xi\) or \(\xi\). For every proper fixed \(a\) and every
\(j=0,\ldots,5\), the replay checks the multiplication norm
of \(B_j\) in the fixed-degree quotient by \(U_j\), and
independently checks polynomial Euclid. Each norm is nonzero
at all four verified split primes. The leading coefficients
of the \(U_j\) and all small rational denominators remain
units, so this certifies no common root over characteristic
zero for each algebraic \(a\), not a finite-field restriction
on the unknown stage clock. Together with \(j=6\) handled
before, every coefficient denominator in (T) is now guarded.

## Replay and boundaries

~~~sh
python3 -B verify_inputs.py
python3 -B replay.py
lean -j1 EulerShadow.lean
sha256sum -c SHA256SUMS
~~~

The replay independently checks 36 fixed arithmetic cases
at each of four split primes. The module checks the scalar
cleared physical and resonance algebra on stock Lean; the
rooted-space, causal, and finite-order proof is mathematical.
No stage bound is claimed from these necessary conditions.
