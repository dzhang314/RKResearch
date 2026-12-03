# The certified six-equation mesh cannot receive the original F8/F9 lower ingress

Keep the single fixed real
[six-equation two-rough mesh](../erk12-f15-two-rough-six-equation-mesh)
and the literal pure-contact attachment of the
[two-rough order-eleven reduction](../erk12-f15-two-rough-ordinary11-reduction),
with two independent actual lower columns and
nonzero reflected lower amplitude. This rules
out using the original variable dense-five F8 /
free-\(\sigma\) F9 / degree-five F11 old prefix
at this mesh, for **all 24 chronological orders**
of the four actual rough clocks and **every
admissible real opening \(\Theta\)**. It does
not exclude other six-equation roots, another
causal decoder, or a general 19-stage method.

## 1. Exact required lower plane on this mesh

Use the notation of the scalar fixture.
At this fixed root \(Q(a)\ne0\) and
\(\beta\ne0\). In the positive continuous
weight \(X(1-X)\), put
\(S_a(X)=\sum_{j=0}^3 J_j(X)J_j(a)/H_j\),
where \(H_j=I(X(1-X)J_j^2)\).
Every candidate lower polynomial \(L\)
has \(L(0)=0\), degree at most seven,
\(L(z)=L(w)=0\), and the four true
reflected singleton moments. Its
Jacobi expansion in the scalar proof,
with \(d=[X^7]L\), gives
\[
 \omega=d\omega_*,\qquad
 \omega_*=\beta H_4(z-a)(w-a)/Q(a).
\]
The two truth conditions leave
exactly the two-dimensional plane
\[
 L \in \operatorname{span}(L_{\rm inv},L_{\rm vis}),
 \quad L_{\rm inv}=XQ,\quad
 L_{\rm vis}=X(J_6+\tau J_4+\omega_* S_a).
\]
The coefficient \(\tau\) is set by
\(L_{\rm vis}(z)=0\), with divisor \(J_4(z)\ne0\).
The Jacobi-pencil identity verifies the
same equality at \(w\). These two
generators are independent by their
different leading degrees. If two
actual lower polynomials meet the
required conditions, their span must
therefore be this whole plane, not
a different two-dimensional projection.

## 2. The actual three original primitive readings

Fix one chronological ordering
\((\rho,u,x,y)\) of the four rough
clocks; here \(\rho\) is the first one,
not a variable final-stage scale.
Use normalized coordinates
\((1,\sigma,x/\rho,y/\rho)\), with
\(\sigma=u/\rho\), and \(K_3=X(X-1)(X-\sigma)\).
The original
[free-\(\sigma\) construction](../erk12-f9-free-sigma-quadratic-projection)
has actual size-six source
\[
     K_3\mathcal P_2\cap\ker\Lambda_\Theta .
\]
In its original degree-five F11
extension, the lower primitive values
at the first three rough clocks
are \(\rho I_s P\) for that actual
source \(P\), with
\(s=1,\sigma,x/\rho\). This follows
from the true earlier primitive rows:
the two F9 preserved contacts retain
their reads on the size-six source,
and the first F11 receiver uses the
original \(I_{x/\rho}D_9\). Any
new \(y,h,e\) taps are later and
cannot alter these three reads.
No arbitrary alternate tap at the
first F11 receiver is assumed.

For each required generator \(L_{\rm inv}\)
and \(L_{\rm vis}\), pull back its three
actual values \(L(\rho),L(u),L(x)\)
by this original primitive map. The
map on the full three-dimensional
\(K_3\mathcal P_2\) is invertible:
its primitive has degree at most
six; a kernel element would have
double zeros at \(0,1,\sigma\) and
a further zero at \(x/\rho\).
All these sites are distinct.
Thus for each generator \(L\) the
unique pullback is \(P=K_3\sum_{j=0}^2 p_jX^j\).
For a successful original old
prefix both actual pullbacks must
satisfy \(\Lambda_\Theta(P)=0\).
Testing an arbitrary basis of the
target plane does not assume which
linear combinations of old contrast
coordinates it would correspond to.

## 3. Guarded exact simultaneous elimination

With the original normalized
\(\Theta\), let
\[
 D=15(\Theta-2)^2,\quad
 N=12\Theta^2-45\Theta+40,\quad A=N/D,\quad
 B=2/\Theta,\quad v=\Theta A .
\]
The real source functional is
\(\Lambda_\Theta(P)=P(A)-v^3(3v^2-15v+20)P(B)/16\).
For each of \(K_3X^j\), \(j=0,1,2\),
the checker expands the original
numerator \(16\Theta^2 D^5\Lambda_\Theta(K_3X^j)\).
The common exact factor
\[
 (3\Theta^2-15\Theta+20)\,N\,(\Theta N-2D)
\]
can be divided: its first factor
is positive for all real \(\Theta\),
and the other two are nonzero
by the original \(v\notin\{0,2\}\)
guard. The initial denominator
uses only \(\Theta\notin\{0,2\}\).
Any additional original primitive
pivots only restrict this scope.
The three quotient numerators
have degrees \(9,8,7\) in \(\Theta\);
no other common factor is removed.

For each chronology, insert the
exact two pulled-back coefficient
vectors into these three numerator
polynomials. The two resulting
degree-nine polynomials must have
a common root if the physical
lower ingress exists. The replay
evaluates their **full Sylvester
determinant** by outward arithmetic
at the rigorously enclosed original
six-equation real root, preserving
all leading-coefficient guards.
None of the 24 exact real resultants
can be zero; the minimum absolute
lower bound is greater than .0515.
This excludes a common root,
rather than inferring an obstruction
from an imperfect fit. It tests
only the first three genuine causal
primitive reads; there is no need
to test the fourth after this
fixed-fibre failure.

## Replay

Python 3, SymPy and python-flint.
Set RK_RESEARCH_DIR to the earlier
pinned research folders when
replaying out of tree.

    set -o pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log
