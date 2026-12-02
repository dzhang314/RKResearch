# Original real DIRK14 M6 (1,2): true degree-five clean-contrast exits after common cancellation

**Exact scope.** Take an original real ordinary order-14 width-19
lower triangular tableau, full \(E_{11}\), actual M6 double gain
\(E_7\to E_8\), \((k,z)=(1,2)\), some nonzero numerical \(q\)
pool, all ordinary \(bw\) pools zero, nonlocal actual cubic \(d\),
and \(f_5=4\). Use \(J_*=\gcd(G,S)\) monic, \(h=\deg J_*\),
\(f=G/J_*,\ u=S/J_*\) from the
[signed-head fit](../dirk14-m6-one-two-zero-bw-nonlocal-saturated-head-fit/README.md).
The only reverse-core clock is \(\theta\). Call that clock
**resolved** if it is outside the roots of \(J_*\), or its
actual local trace is a coordinate-class algebra, or the
literal indicator of the full ordinary-live raw subset at
that clock belongs to its actual local trace.

The following guarded subcases are impossible, independent of how
many of the common roots of \(G,S\) are actually headed.

| Fully canceled degree | Genuine low forward head and geometry needed |
| --- | --- |
| \(h=3\) | A grade-four head and either resolved \(\theta\), or \(J_*(0)\ne0\), or \(\theta=0\). |
| \(h=3\) | A grade-five head, resolved \(\theta\), and \(J_*(0)\ne0\). |
| \(h=2\) | Resolved \(\theta\), \(J_*(0)\ne0\), and either a grade-four head or \(u\) constant. |

A grade-four head means a genuine \(H=w+u_H\in F_4\) with
\(u_H\in U_f\); the true grade-five alternative \(H=w\) exists
under saturation. No \(F_4\) containment of the whole core is
assumed. The condition \(J_*(0)\ne0\) is at the actual numeric
origin, not an assumption that only one raw row has that
clock. We do not exclude all \(h=2,3\), \(h\le1\), the
unsaturated ranks, other pool alternatives, or all width 19.

## 1. Actual local compensation without enlarging E5

For every raw vector \(Z\) here \(Z|_t\) denotes its restriction
to the physical clock \(t\). A local member of \(U_f\) may
always be subtracted by a **genuine** \(F_5\) vector; use
clock invariance for its local support and actual saturation
for its grade. There is no claim that the restriction of a
general polynomial stage vector to one clock is low grade.
Consider the *literal* unscaled profile
\[
                         R=f(c)+u(c)H .
\]
Its components are distinguished from its pure/ordinary grades;
a separate multiplier will be chosen below.

* At \(J_*(t)\ne0\), the original terminal relation gives
  \(R|_t=e_s|_t/J_*(t)+g_t\), with \(g_t\in U_f|_t\), because
  \(G=J_* f,\ S=J_* u\) and \(H-w\in U_f\). This divides only by the
  nonzero \(J_*(t)\), not by \(u(t)\), and holds at raw repetitions
  of numeric \(1\) as well. Only the literal terminal may remain.
* At a root \(t\) of \(J_*\) with a class trace, the signed-head
  fit gives one clean genuine class at the fixed label, all
  head values on its head class equal to \(-f(t)/u(t)\), and
  all remaining class indicators span the literal local \(U_f\).
  This includes an additional unheaded common root of \(G,S\).
  Therefore \(R|_t\) equals \(f(t)\) times that clean class
  indicator modulo the local \(U_f\). No division by \(u(t)\)
  is made if this label is unheaded.
* Suppose \(t=\theta\in J_*^{-1}(0)\) is not a class algebra, but
  the literal ordinary-live indicator \(\chi\) belongs to the
  local trace. Every ordinary-live raw row is actually clean,
  by the true raw \(bU_f=bw=0\). On its support every \(V|_t\)
  vector has a common value (the generators \(1,U_f,w\) have
  that property). Thus \(1-\chi=v+\alpha w\) on that block, for
  \(v\in U_f|_t\), since the kernel of that common value consists
  of the local \(U_f\) and head. If unheaded, \(1-\chi\) is simply
  in \(U_f|_t\). If headed, multiply the identity by the raw \(d w\)
  and sum on the block; \(\chi w=0\) and \(dv\in U_r\) kills
  \(w\) locally. Hence \(\mu_{dw}(t)=\alpha\mu_{dw^2}(t)\).
  The genuine second-moment fit \(\mu_{dw^2}=-(f/u)\mu_{dw}\)
  gives \(\alpha=-u(t)/f(t)\); \(f,u,\mu_{dw}\ne0\) at this head.
  Consequently \(R|_t=f(t)\chi\) modulo the local \(U_f\) again.
  The selected support is truly \(F_7\)-clean.

At the exceptional fixed label \(\theta\in J_*^{-1}(0)\), the
ordinary-live raw subset is nonempty. If two raw ordinary-live
rows are present, their \(1,U_f,w\) profiles agree, so the
difference of their coordinate covectors already spans the whole
one-dimensional local reverse annihilator; the trace is a class
algebra. Thus in the nonclass subcase the indicator criterion
just says the reverse core is actually zero on the unique raw
ordinary-live row. It does not drop silent or opposite-weight
tails from the original tableau.

At every root of \(J_*\) the clean class compensation is therefore
available, except possibly at unresolved \(\theta\). Every ordinary
fixed label has a nonzero raw clean weight; at a root \(t\) for
which we can compensate, the chosen indicator is nonzero. Its
clock is \(t\) on every raw entry in its support.

## 2. The actual anchored low input

Let \(L\) be the following polynomial.

* At \(h=3\), with grade-four \(H\) and resolved \(\theta\), choose
  \(L=x\). If \(\theta\) is unresolved, choose \(L=x-\theta\);
  its factor erases the whole actual block, and the stated
  remaining alternatives \(J_*(0)\ne0\) or \(\theta=0\) ensure
  \(L(0)f(0)=0\). Here \(u\) is a nonzero constant and
  \(\deg f=4\).
* At \(h=3\) with grade-five \(H\) and the stated resolved and
  origin guards, choose \(L=1\).
* At \(h=2\), with the stated guards choose \(L=1\).
  Then \(\deg f=5\) and \(\deg u\le1\), so \(u(c)H\) is at
  most grade five with grade-four \(H\), or with grade-five
  \(H\) if \(u\) is constant.

In either case \(L(c)R\) is genuine in \(E_5\); its scalar
model is \(P=Lf\). The \(u(c)H\) part and its multiplier are
pure when they occur at these degrees. Now subtract from
\(L(c)R\) the sum of its prescribed local \(U_f\) corrections
from §1. In the erased block input and correction are zero.
This sum is a genuine \(F_5\) vector regardless of any lower
rank of \(U_f\) or \(F_4\). The resulting genuine \(Z\in E_5\)
has scalar model \(P\), and is supported only on actual
\(F_7\)-clean raws where it equals \(P(t)\), except possibly
for a term supported at the literal terminal. It vanishes on
every raw numeric zero: the rank tests give \(f(0)=0\) if
\(J_*(0)\ne0\), and otherwise \(L(0)=0\). It also vanishes on
every ordinary-early raw at numeric \(1\), since off the common
roots there is only the literal terminal term. Repeats at the
erased label are all erased.

There is actual nonzero proper support. Indeed \(P\) is nonzero
of degree at most five, and there are six distinct proper fixed
labels. Any such label with \(P(t)\ne0\) is at a root of \(J_*\)
and not erased, with a nonzero actual clean indicator as in §1.
In particular the literal first nonzero raw of \(Z\) is a
proper clean physical row with clock \(a\), where \(P(a)\ne0\)
and \(f(a)\ne0\). No ordering of the numerical roots is used.

## 3. Literal first-support commutator and fixed primitive contradiction

The true commutator \(CA-AC-A^2\) applied to \(Z\) is in pure
\(F_7\): all terms have grade at most seven and their scalar
model is zero by the integration identity \(xI-Ix=I^2\), with
\(I p(t)=\int_0^t p(x)\,dx\). It vanishes on that true clean
raw row. At the first support the diagonal terms of the first
two advances cancel literally, whereas the last is
\(-a_{ii}^2 Z_i\). Thus the actual diagonal there is zero.
The genuine advances \(AZ,A(CZ)\) now both vanish at that
raw row, by lower triangularity and the same zero diagonal.
Their scalar models are \(I P,I[xP]\); their pure errors lie
in \(F_6\subset F_7\) and \(F_7\). Both errors vanish there, so
\[
                              I P(a)=I[xP](a)=0.
\]
If \(L=x-\rho\) (including \(L=x\)), the two equations imply
\[
 I[f](a)\,I[x^2f](a)-I[xf](a)^2=0
\]
without division by any of the primitive values or by \(\rho\).
If \(L=1\), \(I[f](a)=0\) alone is impossible. In both tests
\(f\) is a nonzero scalar multiple of the product of four or
five distinct roots of \(G\), none \(a\); monic normalization
does not affect zero or nonzero. The exact replay checks every
case at four complete split primes, with ordered evaluation
label and unordered subset. There are \(90\) quartic and \(36\)
quintic assignments at each prime. Both the single primitive
and displayed determinant are nonzero in every fixed assignment.
Hence the literals required by the grade-seven commutator
cannot occur in the stated scopes.

## Replay and scope

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~

One mode uses iterative polynomial factors and modular integration;
the other uses independently expanded elementary symmetric
coefficients and exact rational integration at the integer
representatives of every split assignment. Both verify the six
proper split roots plus the literal zero and check all denominators.
Every fixed real assignment reduces to one of the tested assignments
at a place above such a prime: leading coefficient \(429\) is a
unit, all six algebraic roots are integral and distinct at that
place, zero is separate, and all primitive denominators are units.
Thus exact vanishing at an algebraic assignment would give its
checked zero residue. No variable tableau coefficient, unknown
clock, or affine factor is specialized. The physical proof is
mathematical, and no compiler is needed.
