# DIRK14 width-19 M₄ f₅=3: the four-head pencil is impossible

This is an exact subcase exclusion in the real terminal-one C(2)
full-E₁₁ width-19 M₄, \(f_5=3,\ k=0,\ z=2\)
[omitted-root situation](../dirk14-m4-rank-three-corefree-omitted-clock/README.md),
not a full M₄ or stage-bound update. In the notation of the
[minimal-prefix packet](../dirk14-m4-rank-three-corefree-minimal-prefix/README.md),
there must now be **at least five distinct head labels outside
\(\tau\) before the first proper clean row at \(a\)**. The fourth-label
case including zero was eliminated there; this packet excludes its
remaining zero-free quartic pencil.

## Shared paid inputs and notation

Let \(P\) be the monic quartic of the four \(D\) roots other
than \(a,\tau\), and \(T(X)=X(X-a)V(X)\), with the fixed monic
quadratic \(V\) from the previous packet. Write
\(P(X)=X^4+p_3X^3+p_2X^2+p_1X+p_0\) and
\(T(X)=X^4+q_3X^3+q_2X^2+q_1X\).
In a putative minimum-four prefix its four off-\(\tau\) labels are
the roots of \(P-\ell T\), \(\ell\ne0,1\). They are distinct, nonzero,
outside \(\tau\), and \(P,T\) are both nonzero at each root. Write
\(x,y,z\) for the first three distinct nonzero scalar-base labels
in the genuine \(h\)-line projected bank. At most one is \(\tau\).
They satisfy
\[
  z(x^2+y^2-4xy)+xy(x+y)=0 .
\]
At each of the ones other than \(\tau\), the actual head is a common
nonzero multiple of \(P\); the first primitive gives the same common
proportionality with
\[
  U(X)=12J[X(X-x)(X-y)]=3X^4-4(x+y)X^3+6xyX^2.
\]
In particular \(T\) and \(U\) are proportional by one nonzero scale
on these selected pencil roots, as are \(P\) and \(T\).
These are the true paid early primitive/diagonal reads, not additional
assumptions on the other rows. No ratio at the possible \(\tau\) row
will be used.

## 1. \(\tau\) is one of the first two

Let the other first-two label be \(r\), so \(U\) uses \(r,\tau\).
For \(d=r^2+\tau^2-4r\tau\) and \(n=-r\tau(r+\tau)\) the third
law gives \(z=n/d\). The denominator is nonzero by the earlier
third-law proof (if both \(d=0\) and \(r+\tau=0\), then \(d=6r^2\)).
Both \(r,z\) are pencil roots and nonzero; \(r\ne\tau,2\tau\),
because either value gives \(z=r\).

For a degree-\(k\) polynomial \(f\), write \(f^{[n,d]}=d^kf(n/d)\)
for its homogeneous substitution, and put \(V_*=V^{[n,d]}\).
The two necessary proportionalities give the following polynomial
numerators in \(r\):
\[
\begin{split}
 F&=P(r)n(n-ad)V_* - T(r)P^{[n,d]},\\
 H&=(r-a)V(r)n\,[3n^2-4(r+\tau)nd+6r\tau d^2]\\
 &\hspace{3em}-(n-ad)V_*r^2(2\tau-r).
\end{split}
\]
The first is equality of \(P/T\) at \(r,z\). For the second,
\(T(r)U(z)-T(z)U(r)=0\); cancel the nonzero \(rz\) and
clear \(d^3\). The displayed form then follows, since \(U(r)=r^3(2\tau-r)\).
The first numerator has degree at most twelve; the second at most ten.
They have the exact factors \(r(r-\tau)(r-2\tau)\) and
\(r^2(r-\tau)(r-2\tau)\), respectively. At \(r=\tau,2\tau\)
one has \(z=r\) with \(d\ne0\), giving the two corresponding roots
even in the cleared numerator. The \(r\) factor of the first
and the \(r^2\) factor of the second are literal from \(n\) and the
bracket (which also has a factor \(r\)). Since \(\tau\ne0\), these
are simultaneous polynomial divisions. Every divided factor is
nonzero at an actual candidate. The residual degrees are at most
\(9,6\); the exact full-degree, nonzero resultant replay below
excludes a common root.

## 2. \(\tau\) is the third

Use \(s=x+y,\ p=xy\). The third law gives
\(p=\tau s^2/(6\tau-s)\), with both \(s\) and \(6\tau-s\)
nonzero because \(p,\tau\ne0\). For any monic quartic \(C\)
with coefficients \(c_i\), set
\[
\begin{split}
 C_0 &= c_0-c_2p-c_3sp+p^2-s^2p,\\
 C_1 &= c_1+c_2s+c_3(s^2-p)+s^3-2sp.
\end{split}
\]
These are its actual remainder coefficients modulo \(X^2-sX+p\).
The two roots \(x,y\) are distinct, so the proportionalities are
the vanishing determinants
\[
 A=P_0T_1-P_1T_0,\qquad
 B=T_0\,s(4p-s^2)-T_1\,p(s^2-3p).
\]
Here \(p(s^2-3p),s(4p-s^2)\) are the two remainders of \(U\).
The expansion of \(A\) has degree in \(p\) at most three, with
each coefficient of \(p^j\) having degree in \(s\) at most \(3-j\).
The precise elementary cancellation is checked in Lean.
The second determinant has the exact expression
\[
 B=-p\big((3q_3+2s)p^2+(q_2s-3q_1)p+q_1s^2\big).
\]
After substitution \(p=\tau s^2/(6\tau-s)\), clear the common
third power of the denominator. The resulting first polynomial has
degree at most six by the coefficient bounds. The second is
divisible by \(s^4\), with residual
\[
 -\tau\big((3q_3+2s)\tau^2s^2+
          (q_2s-3q_1)\tau(6\tau-s)+q_1(6\tau-s)^2\big)
\]
of degree at most three. No divided factor vanishes at an actual
candidate. The corresponding degree \(6,3\) resultant is nonzero.

## 3. All three are outside \(\tau\)

Again use \(s=x+y,\ p=xy\); \(z=-ps/(s^2-6p)\), and \(p,s\)
and the denominator are nonzero. Since \(T,U\) are proportional
on all three roots and both vanish at zero, comparison of quartics
gives
\[
 T(X)=\alpha U(X)+\gamma X(X-x)(X-y)(X-z)
\]
for scalars \(\alpha,\gamma\). At the linear and leading monomials
\(q_1=-\gamma pz,\ 1=3\alpha+\gamma\). The cubic and quadratic
coefficient equations, with the formula for \(z\), become
\[
 (3q_3+4s)p^2=q_1(s^2-3p),\qquad
 q_2ps=2p^2s-2q_1(s^2-3p).
\]
For example, \(q_3=-4s/3+\gamma(s/3-z)\) and
\(q_2=2p+\gamma(sz-p)\); substitution gives exactly these two
cleared equations. Their combination is
\[
 6p(s+q_3)+q_2s=0 .
\]
Here \(q_2\ne0\) by the fixed split tests, so \(s+q_3\ne0\).
Write \(d=6(s+q_3)\), \(p=-q_2s/d\). The first cleared equation,
after canceling \(s\), gives the cubic numerator
\[
 q_2^2s(3q_3+4s)-q_1(sd^2+3q_2d)=0 .
\]
Additionally \(P,T\) are proportional at the first two distinct
pencil roots, so their remainder determinant \(A\) from §2
also vanishes. Substitution \(p=-q_2s/d\) and clearing \(d^3\)
give degree at most six by the same coefficient bounds.
The exact degree \(3,6\) resultant rules out this last placement.

## 4. Characteristic-zero certificate

The standard-library replay enumerates all 30 ordered distinct
\((a,\tau)\) pairs at each split place. The other four roots fix
\(P\); the exact rational \(2\times2\) formula of the earlier
packet fixes \(V\), with unit determinant. In both places \(q_1,q_2\)
are units. It constructs the six polynomials with the exact
division and homogeneous substitutions above, and checks that all
achieve their characteristic-zero degree bounds \(9,6;\ 6,3;\
3,6\). Their fixed-size Sylvester determinants are all nonzero.
Products in §1, §2, §3 order are respectively \(1087,299,336\)
modulo 1237 and \(374,1155,445\) modulo 1361.
All coefficient denominators are units at a prime over either
place in the fixed \(D\) splitting field; its leading coefficient
and discriminant are units, so the six reductions are distinct.
The divided polynomials use monic exact factors in §1 and the
literal monomial \(s^4\) in §2. Full degree and the unit determinants
lift the characteristic-zero noncoincidence of roots for every
ordered pair. There is no assumption of integrality of an unknown
prefix clock.

    python3 -B replay.py
    lean -j1 PencilElimination.lean
    sha256sum -c SHA256SUMS

Stock Lean verifies the two generic remainder identities and the
cleared linearization in §3. The real chronological payment is
provided by the earlier packets, not claimed native here.
