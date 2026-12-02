# Real DIRK14 M6 (1,2): origin-canceled disjoint fit, weighted lower cuts

**Exact scope.** Original real ordinary order-14 lower triangular RK
on 19 physical rows, full \(E_{11}\), original M6 double gain
\(E_7\to E_8\), actual \((k,z)=(1,2)\), zero numerical \(bw\)
pools and \(F_4=U_f\).
Assume \(h=\deg J_*=2\), \(J_*=\gcd(G,S)\),
\(e=\deg\gcd(G,K)=0\), with \(G=xD,S\) the terminal
coefficients and \(K\) the simple eight-head hull.
The origin is canceled (as necessary by the prior proof).
This packet pays the original two-cut model for every
reverse-clock placement and excludes its lower exterior
counts \(j=4,5,6,7\). Only the count \(j=8\)
remains in this scope. Both constant and affine terminal
quotients are included, with no extra positivity,
simple-raw, or pole-position premise.

## 1. The earned fifth and the actual signs

Use the [two disjoint cancellation grade-five theorem](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-disjoint-grade-five/README.md).
Set \(f=G/J_*, u=S/J_*\) with common scaling so \(f\)
is monic. The one other canceled clock \(\rho\)
is proper, so \(f\) is the monic quintic of the
five other proper fixed labels.
The actual \(u\) is constant nonzero or affine;
it is coprime to \(f\) and nonzero at **all**
head labels (including a numeric-terminal
head) by the literal grade-\((4+6)\) check
in the cited proof. Thus whenever used at a
head, \(W(t)=-f(t)/u(t)\) is finite and nonzero.
We do not make a global polynomial \(W\).
The actual fifth line is \(\mathbb R[w u(c)]\)
modulo \(U_f\); \(wu(c)\in F_5\) genuinely.

In the original flags \(bF_5=0\) raw and \(bw\in U_r\).
In particular \(u(c)bw=0\) raw. If the affine
root of \(u\) is an actual clock, it is unheaded
and \(w\) is zero on the whole block, so also
there \(bw=0\). Thus **both** \(bU_f=bw=0\)
hold pointwise on the original tableau.
The ordinary rule is fixed Lobatto, all
ordinary raws clean, with one ordinary
raw at each fixed label outside the true
reverse clock \(\theta\). On a nongrid
\(\theta\) block the terminal equality
then forces \(b=0\) raw, and at numeric
one only the literal terminal can be ordinary.
There is no extra ordinary weight set
at the pole of \(u\).

The original signed barycentric formula,
canceling the two unheaded \(J_*\)-roots
from the simple hull, is
\[
           \mu_d(t)=M\,u(t)/(fK)'(t)
                              \quad(f(t)K(t)=0),\qquad M\ne0 .
\]
At these thirteen simple roots \(u(t)\ne0\):
for \(f\) by coprimality, for \(K\) by the
genuine active-pole obstruction.
At the two canceled unheaded nodes
\(0,\rho\), the numerical \(d\) weights are
zero. The actual \(d\)-head moments satisfy
\(\mu_{dw}=W\mu_d\) at heads.
The true bands are
\[
 F_6=U_f+wP_2,\ F_7=U_f+wP_3,\quad
 M_5=dP_2,\ M_6=U_r+dP_3,\ M_7^0=U_r+dP_4,
 \qquad U_r=\mathbb R\ell\text{ at }\theta .
\]
Outside \(\theta\), the trace is full raw:
pairing every true local \(U_f=F_4\) with
\(1,w,U_f\) at grade at most ten gives
\(dU_f=0\) pointwise. At a head outside
\(\theta\), the actual terminal identity
and full trace give one \(d\)-live
ordinary-zero head raw with value \(w=W(t)\)
and genuine \(U_f\) masks. At a proper
\(f\)-root outside \(\theta\) there is
one \(d\)-live ordinary clean row.
The literal terminal contributes no \(d\)
or \(\ell\) even if a numeric repeat
one is headed.

## 2. Actual physical pivot, also when θ=ρ

Take the genuine degree-six source
\[
          R_6=C\bigl(f(c)+w u(c)\bigr)+g,\qquad g\in U_f .
\]
It has scalar \(x f\) and pure part in true \(F_6\);
\(Cw u(c)\in F_6\) follows already from the
paid grade-five line. At a noncanceled block
the terminal identity divided by \(J_*(t)\ne0\)
makes the nonterminal profile local \(U_f\);
**no division by \(u(t)\)** occurs.
Retain only the literal terminal there.
The factor \(C\) erases the whole zero block.
At \(\rho\) the profile is
\(\rho f(\rho)1\) modulo genuine localized \(U_f\),
as \(\rho\) is unheaded.
We choose its physical pivot \(i\) as follows.

* If \(\theta\ne\rho\), the full local trace
  at \(\rho\) gives its actual clean singleton
  indicator. Choose the core correction there
  for that support. The actual \(R_6\) then
  supports only that clean \(i\) and the
  literal terminal, and \(v'=v\) is the
  original reverse ordinary vector.
* If \(\theta=\rho\) and the trace is a class
  algebra, its unique ordinary clean class
  may be doubled. Exactly as in
  [the canceled class construction](../dirk14-m6-one-two-zero-bw-invariant-fourth-affine-fifth-proper-pole-reverse-canceled-class/README.md)
  §1, retain the full actual clean class in
  \(R_6\) and choose \(i\) to be its earliest
  forward raw. In the degree-six reverse
  **scalar test only**, concentrate the clean
  class mass at \(i\) by shifting \(v\) by
  a multiple of \(\ell\) if doubled
  (no shift if singleton).
* If \(\theta=\rho\) and the trace is nonclass,
  the [two-clock theorem](../dirk14-m6-invariant-fourth-two-nonzero-core-clocks/README.md)
  gives one \(U_f\) line with three distinct
  amplitudes and two physically separate
  ordinary-zero ghosts, as in
  [the nonclass construction](../dirk14-m6-one-two-zero-bw-invariant-fourth-affine-fifth-proper-pole-reverse-canceled-nonclass/README.md)
  §1. The ordinary row \(i_0\) has local
  core value zero and \(d=0\) on the
  entire block (test \(d\) times the
  local axis at grade at most eight,
  use the nonzero clean \(\ell\)-entry
  and its zero \(d\) pool).
  If at most one ghost precedes \(i_0\),
  choose \(i=i_0,\ v'=v\) and erase any
  earlier ghost by the local core.
  If both ghosts \(i_1<i_2\) precede it,
  erase the first by the local core,
  choose \(i=i_2\), and use tested
  \(v'=v-c\ell\) removing the ordinary
  coefficient on \(i_0\).
  The two remaining weighted ghosts
  are both nonzero, and the latest
  forward is \(i_2\). This choice only
  provides the scalar reverse cut; no
  physical row is changed or removed.

In every case \(R_6\) is literally zero
strictly before \(i\), with first-support
value nonzero. There is a true scalar
detector on the own-clock prefix through
\(i\) that kills all \(F_7\), reads one on
the unit, and has nonzero \(i\) coefficient.
It is the clean singleton detector when
\(i\) is clean. When \(i=i_2\) is a ghost,
it is
\((u_1 e_{i_2}^*-u_2 e_{i_1}^*)/(u_1-u_2)\)
where \(u_1,u_2\) are the distinct
nonzero amplitudes of the *local core*
(not the polynomial \(u\)); this kills
that core and there is no head.
Consequently \(T=I[x f]\) gives
\(\delta_i=T(\rho)/[\rho f(\rho)]\ne0\)
at this actual pivot. In particular the
first-support commutator with any
true grade-five matched input has
scalar detector read
\(-\delta_i^2 p(\rho)\) at this first
possible raw support.

For the reverse cut, the input is the
genuine tested scalar \(v'(x f)(c)\),
**not** a multiplication of shifted
\(v'\) by \(R_6\). The primitive comparison
after a shift stays true \(M_7^0\) because
its change is a combination of
\(\ell,N\ell\in M_7^0\) at one fixed clock.
After the original literal terminal
subtraction, its whole support is
contained at or before \(i\) forward,
as just specified. Thus the actual
reverse output is zero strictly after
\(i\) forward. Its scalar comparison
is
\[
  b S_1(c)+\gamma\ell+dV_4(c),\quad
  S_1(x)=\frac{\rho}{1-\rho}\int_x^1(1-t)f(t)\,dt .
\]
This is the same terminal correction
on true \(E_6\) as in the
[proper-pole two-cut](../dirk14-m6-one-two-zero-bw-invariant-fourth-affine-fifth-proper-pole-reverse-headed/README.md)
§3, with \(P=f\). Indeed
\(f(1)D(x)=(x-\rho)f(x)/(1-\rho)\).
A shifted scalar \(b'\) can be replaced
by \(b\) in this expression by absorbing
only a multiple of \(\ell\).
The true forward \(AR_6\) is zero
strictly before \(i\), with model
\(T(c)+g_T+wU_3(c)\), \(\deg U_3\le3\).

## 3. The true eight-head partition and the five fixed samples

Every head outside \(\theta\) is assigned
to \(\Omega\) (earlier) or \(\Xi\) (later)
by its sole actual \(d\)-live ordinary-zero
raw relative to \(i\).
If \(\theta\) itself is headed, it is
nongrid or numeric one, with no
nonterminal ordinary weights.
There \(u(\theta)\ne0\); \(1-w/W(\theta)\)
is localized \(U_f\) off the literal
terminal. Its nonterminal \(U_f\) annihilator
is precisely \(\operatorname{span}(d_\theta,\ell)\)
since the local numerical head is one
dimension beyond \(U_f\) and the actual
\(d\) pool is nonzero. Thus the same
later-detector alternative as
[the headed proof §2](../dirk14-m6-one-two-zero-bw-invariant-fourth-affine-fifth-proper-pole-reverse-headed/README.md)
is paid: if later \(d\) is not proportional
to later \(\ell\), the actual later reverse
rows at \(\theta\) force \(V_4(\theta)=0\),
placing the label in \(\Xi\).
Otherwise \(d_\theta-c\ell\) is supported
strictly earlier with nonzero unit and
head/unit ratio \(W(\theta)\), placing
it in \(\Omega\). This also characterizes
all earlier core-matching requirements
at that block, by extending an earlier
functional by zero and representing it
in this two-dimensional annihilator.
If both later rows vanish use \(c=0\).
No claim about an earlier grade-eight
read at that head is made.

There is no head to assign at an
unheaded \(\theta\).
If unheaded nongrid or numeric one,
its nonterminal unit is already
local \(U_f\) by the terminal identity
and \(f(\theta)\ne0\); if \(\theta=0\),
the forward tests below anchor the
whole numeric zero block. If
\(\theta=\rho\), any earlier raws
at that clock are matchable by
the local \(U_f\) in the pivot
choices just proved.
If \(\theta\) is a fixed \(f\)-root
(unheaded), its later reverse sample
is exactly as in the
[fixed reverse-clock proof §2](../dirk14-m6-one-two-zero-bw-invariant-fourth-affine-fifth-proper-pole-reverse-fixed/README.md):
the clean class sum in the class case,
or in a genuinely nonclass triple
the single clean \(d\)-live row and
a later \(d=b=0,\ell\ne0\) ghost.
For the latter, both ghosts could
not be earlier, since the two distinct
core values would force the actual
\(T(\theta)=0\); thus the later ghost
pays the vanishing \(\ell\) coefficient.
All earlier raws in this fixed
\(\theta\) block are matchable by
genuine \(U_f\). This is an actual
rank/chronology payment, not a
weighted quadrature replacement of
arbitrary raw profiles.

Thus the earlier/later head hulls
have total degree eight with
\(K=\Omega\Xi\), and
\[
 uT-fU_3=\Omega A_*,\quad V_4=\Xi B_*,\quad
 \deg A_*\le8-j,\quad \deg B_*\le j-4,\quad j=\deg\Omega .
\]
The forward polynomial is of degree
at most eight even when \(u\) is
constant, because \(fU_3\) may have
degree eight.
For every fixed \(f\)-root \(t\), its
clean ordinary row (or full class at
\(\theta\)) is strictly later since
\(T(t)\ne0\). Its actual reverse sample
is \(V_4(t)=-\beta_t S_1(t)/\mu_d(t)\).
Meanwhile
\(\Omega(t)A_*(t)=u(t) T(t)\).
Using \(\mu_d(t)=M u(t)/(f'(t)K(t))\) and
nonzero \(u(t)\) at a true \(f\)-root
gives
\[
 (A_*B_*)(t)=-\beta_t f'(t)T(t)S_1(t)/M .
\]
These five fixed samples pay the
same quartic \(\mathcal F_\rho\) as
the \(P=f\) arithmetic in the
proper-pole proof, up to one fixed
nonzero common factor. Its leading
coefficient and all its samples
are nonzero. Thus both cofactor
degree caps are attained and
\(4\le j\le8\). If a scalar \(p\)
is anchored at zero and its actual
head correction \(wQ\) satisfies
\(\Omega\mid u p-fQ\), these same
physical matching analyses pay
the full strict prefix before
\(i\) by genuine \(U_f\).
In particular no matching divides
by \(u\) at any actual unheaded
pole.

## 4. Exact exits at four through seven, without dividing by u

At \(j=4\), \(A_*\) is proportional
to the whole \(\mathcal F_\rho\).
Accordingly \(\Omega\) is proportional
to the degree-four interpolation of
\(u(t)T(t)/\mathcal F_\rho(t)\) on
the five \(f\)-roots.
For a real affine or constant \(L_1\),
choose the true grade-five scalar
\(p=\Omega L_1+\lambda f\) and
\(Q=\lambda u\), with
\(\lambda=-\Omega(0)L_1(0)/f(0)\).
The anchor \(p(0)=0\) is paid since
\(f(0)\ne0\), and \(wQ\) is genuine
\(F_5\) by the residue result.
The exact identity
\(u p-fQ=u\Omega L_1\) pays the
earlier prefixes. At the true pivot
detector of §2 the genuine \(F_7\)
commutator forces \(p(\rho)=0\).
For \(L_1=x\) this gives \(\Omega(\rho)=0\);
for \(L_1=1\) it then gives \(\Omega(0)=0\).

Write \(u=u_0+u_1 x\), and \(Y,Z\)
for the fixed interpolations of
\(T/\mathcal F_\rho,\ xT/\mathcal F_\rho\),
respectively, at the five \(f\)-roots.
Thus \(\Omega\propto u_0Y+u_1 Z\).
The exact two-by-two determinant
\[
        \det\begin{pmatrix} Y(0)& Z(0)\\
                            Y(\rho)&Z(\rho)\end{pmatrix}
\]
is nonzero at every actual fixed \(\rho\).
This contradicts the two zero values
for a nonzero \(u\), including constant
or affine with a root at \(0,\rho\)
or any actual unheaded pole. No
division by an unknown slope occurs.

At \(j=5,6,7\) form the genuine scalar
polynomial \(p_0\in P_6\) by its
five fixed values \(T/A_*\) at
\(f(t)=0\) and \(p_0(0)=p_0(\rho)=0\).
Set \(Q=(u p_0-\Omega)/f\).
This is an **exact polynomial division
by the monic \(f\)**: the numerator
has the five distinct zeros of \(f\)
by the paid sample \(uT=\Omega A_*\),
and its degree is at most seven.
Thus \(Q\in P_2\).
The actual \(p_0(c)+wQ(c)\) plus
genuine core correction is in \(E_6\)
and its true earlier profile vanishes
by \(u p_0-fQ=\Omega\).
Its genuine \(E_7\) advance therefore
pays \(\Omega\mid u I p_0-f\widetilde U_3\).
The quotient has degree at most \(8-j\)
and the five exact fixed samples
\(A_*(t) I p_0(t)/T(t)\).
All divisions at these sample nodes
use the checked nonzero \(T,A_*\).

For \(j=5,6,7\) the degree of \(A_*\)
is respectively three, two, one.
These are exactly the previously
replayed cubic, quadratic and affine
grade-six quotient **arithmetic**
conditions of the cited proper-pole
proof, with all five samples earned
here. Their different count labels
come from the eight exterior heads
and weighted forward degree eight,
not from a physical deletion or
uncharged pole division.
They exclude \(j=5,6,7\).
The remaining \(j=8\) is not claimed
by this lower packet.

## Exact replay

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~

Both modes verify seven direct mathematical
pins and rerun the preceding residue/primitive
and fixed cofactor results. The new exact
determinant covers all six pivots at four
complete split primes, independently using
modular Lagrange and reduction of \(xY\)
modulo \(f\), or fractional Vandermonde
for both columns. All physical tableau
parameters remain in characteristic zero;
the fixed root assignments reduce
bijectively, with leading \(429\), the
interpolation differences, and \(T,\mathcal F_\rho\)
denominators checked as units.
Older cofactor arithmetic needs python-flint.
No Lean invocation.
