# The five-clean ten-carrier branch: actual flags and a real sign budget

**Scope.** In the maximal all-live nonhalf endpoint case, assume ten distinct
carrier clocks and five clean physical prefix rows. There are exactly six
early and four late carrier rows, all at distinct carrier clocks, and seven
physical clean rows (five early, plus rows 13 and 17). This packet gives
an exact carrier trace reduction and actual clean-coordinate support,
a real sign constraint on the two virtual masses, and an exclusion of
live clean/virtual contact. It does not close this entire chart.

Write \(Q(X)=2(t-2)(1-X)^2+3y(1-X)-ty^2\) and use the grade-two
literal clean selector \(U\) from the
[four-clean ingress](../erk11-nonhalf-four-clean-tail/README.md).
On a carrier the quadratic defect is \(\epsilon Q(c_i)\), with
\(\epsilon\ne0\) and \(Q(c_i)\ne0\). At a clean row it is zero and
\(U_i=Q(c_i)\), not presumed initially nonzero.
Grade is rooted degree minus one. Write \(E_j,F_j\) for the stage
and pure zero-model spaces. The inherited ranks used below are
\(\dim E_4=8,\dim E_5=11,\dim E_6=14\). All physical \(b_i\ne0\).

## 1. Actual carrier traces and actual clean-coordinate support

Let \(H(X)=\prod_{i\in C}(X-c_i)\) be the monic physical carrier hull.
The nine pure scalar reads \(b(\delta C^j)=0\), \(j=0,\ldots,8\),
are paid. Since the carrier clocks are distinct, the corresponding
\(9\)-by-\(10\) Vandermonde matrix has rank nine. Its one-dimensional
kernel is the barycentric row \((1/H'(c_i))\): compare leading
coefficients in the Lagrange interpolation formula. Thus, with
\(\kappa\ne0\),
\[
 b_i Q(c_i)=\frac{\kappa}{H'(c_i)}
 \qquad(i\in C).
 \tag{1}
\]

For a pure \(f\in F_j\), \(2\le j\le8\), the reads
\(\langle f,\delta C^k\rangle_b=0\), \(0\le k\le8-j\),
are paid because \(j+2+k\le10\).
Interpolate the ten *actual* carrier coordinates of \(f\) by a
polynomial of degree at most nine. In the \(k=0\) read (1) picks its
degree-nine coefficient, forcing zero. In each next read the degree
of \(X^k\) times the surviving interpolant is again at most nine,
so its degree-nine coefficient is zero. The successive reads force
the original interpolation degree down to at most \(j\).
Every \(E_j\) vector is a monomial model representative plus a pure
one, so every carrier trace of \(E_j\) is in \(K[X]_{\le j}\).
Conversely all those carrier polynomial traces occur through
ordinary monomials.

These statements concern numerical support, independently of virtual
masses or of scalar clock coincidences between clean rows:
- The clean-supported kernel in \(E_5\) has dimension \(11-6=5\).
  Its first-eleven restriction is injective, and the image therefore
  fills all five literal early clean coordinates.
- The corresponding kernel in \(E_6\) has dimension \(14-7=7\),
  the number of physical clean rows. Hence every **individual
  coordinate vector** at a clean row literally belongs to \(E_6\).
  No clean label is required to differ from another clean label.

## 2. Two virtual masses and real signature

In this section \(t\ne2\), so \(Q\) is genuinely quadratic.
Its two roots \(\alpha,\beta\) are distinct and real: the normalized
polynomial \(q_t(Z)=2(t-2)Z^2+3Z-t\) has a strict sign change in
\((0,1)\) from \(\int_0^1 Zq_t(Z)\,dZ=0\) and \(q_t(0)=-t\ne0\).
A real quadratic with a simple real root has two distinct real
roots. Neither root is a physical carrier clock.

For any scalar polynomial \(F\) of degree at most ten divide \(F/Q\)
into a polynomial of degree at most eight and its two simple
partial fractions. The polynomial part is killed by the barycentric
row. The exact identity
\(\sum_i[H'(c_i)(z-c_i)]^{-1}=1/H(z)\) gives
\[
 \sum_{i\in C} b_i F(c_i)
   =\sum_{\sigma=\alpha,\beta}\omega_\sigma F(\sigma),
 \qquad
 \omega_\sigma=-\frac{\kappa}{Q'(\sigma)H(\sigma)}\ne0 .
 \tag{2}
\]
This is an identity of scalar moments, not a reassignment of a
physical stage weight. In particular ordinary quadrature through
degree ten has the seven physical clean entries plus two virtual
entries; ordinary moments may pool entries at equal scalar clocks.

For the **bilinear** identity apply (2) to products of the actual
carrier trace polynomials in \(E_5\). In the physical carrier
space the subspace \(W=\delta K[X]_{\le3}\) has dimension four and
is totally isotropic, all products of two of its generators being
pure of total grade at most ten. Its \(b\)-orthogonal complement is
the degree-at-most-five carrier trace space: the four moment tests
in §1 cut it to that degree, and the latter space has dimension six.
In this complement \(W\) corresponds exactly to the polynomials
divisible by \(Q\). Hence \(W^\perp/W\) **on the carrier block** is
the nondegenerate two-dimensional form
\(\operatorname{diag}(\omega_\alpha,\omega_\beta)\), by evaluation
at the two roots. Splitting off the four hyperbolic planes of the
physical carrier space proves that its inertia is \((4,4)\) plus
the virtual inertia.

On the whole space \(W^\perp/W\) consists of seven physical clean
coordinates and these two independent virtual coordinates, even
when a physical clean clock equals \(\alpha\) or \(\beta\).
The seven-dimensional \(E_5/W\) in it has a six-dimensional positive
subspace (ordinary scalar polynomial moments through degree ten)
and a one-dimensional radical (the remaining pure grade-five mode).
The orthogonal complement to the positive six-dimensional subspace
is a nondegenerate three-dimensional form containing a nonzero
isotropic vector, so has at least one positive and one negative
direction. Thus, for the **nine independent coordinates**, the only
inertias are \((8,1)\) and \((7,2)\).

Consequences which do not assume scalar separation:
- Among seven physical clean weights and two virtual weights there
  are exactly one or two negatives. If both virtual weights are
  negative, all seven physical clean weights are positive. If two
  physical clean weights are negative, both virtual weights are
  positive.
- A purely scalar read pools coincident clocks. It must give at least
  six *distinct* positive pooled weights: otherwise a nonzero degree
  at most five polynomial vanishing at those positive sites would
  have nonpositive discrete square but positive integral square.
  If there are just six distinct physical clean sites and both
  virtual weights are negative, every one of those pooled masses
  must stay strictly positive, including any contact site. If there
  are at most five distinct physical clean sites, both virtual
  weights cannot be negative.
- If \(k\) distinct carrier clocks lie strictly between the two
  virtual nodes, \(Q'(\alpha)Q'(\beta)<0\) and
  \(\operatorname{sign} H(\alpha)H(\beta)=(-1)^k\).
  Thus the two virtual weights have the same sign precisely when
  \(k\) is odd. With a physical clean negative and odd \(k\), they
  are both positive, not both negative.
- If all physical clean weights are positive, a nonzero pure
  grade-five class in \(E_5/W\) must have a nonzero residue at some
  negative virtual coordinate. Otherwise its null square would
  be a sum of nonnegative terms, forcing the class to be zero.

The rank and inertia assertions above deliberately do not pool
coincident coordinates. No sign of an individual physical carrier
is inferred from an individual virtual mass. These are real sign
constraints. In the linear profile \(t=2\) the trace statements of
§1 persist, but (2) instead has one virtual residue and a rank-one
top-degree term, so its two-node sign budget is not asserted.

## 3. The actual real contact and earliest-carrier schedule

The clean origin has \(Q(0)\ne0\), even before the later exclusion.
If \(Q(0)=0\), let \(r\) be the first physically encountered clean
row with \(U_r\ne0\); it exists by prefix separation and \(r\ne0\).
Since every earlier \(U_i=0\), both \(AU\) and \(A(CU)\) at that row
are zero. Clean grade-three and grade-four exactness would require
\(\int_0^r Q=\int_0^r XQ=0\).
Writing \(Q(X)=X(aX+b)\), the two equalities reduce to
\(2ar+3b=3ar+4b=0\), so \(a=b=0\), a contradiction.
This argument is characteristic-zero field algebra.

There are at least four distinct early clean clocks at which \(U\)
is nonzero. If any one of the five physical early clean rows lies
on a virtual root of \(Q\), it has \(U=0\) and the other four are
the four distinct active early clocks, including the origin.
Rows 13 and 17 have \(U\ne0\).
The [complete real four-clean proof](../erk11-nonhalf-four-clean-real-exclusion/README.md)
then applies verbatim to the **six U-active physical rows**: its hull
uses only \(U H_4(C)\), which is zero at the contact; every actual
forward and backward edge read in the proof is multiplied by \(U\)
at its donor and by \(U\) at its paired target, so the contact
contributes neither. All point exactness and adjoint reads are
inherited on the underlying physical rows without tableau surgery.
Thus such a real contact cannot occur in this five-clean chart.
The same signature proof in §2, independent of this exclusion,
still correctly treats other hypothetical or scalar collisions.

In the remaining five-clean chart, the earliest nonzero clean clock
has three or four earlier physical carriers. In fact rows 2–4 are
carriers. Inductively, if one of those rows were clean, its only
possible earlier clean donor would be the origin. The two pure
point reads \(A\delta\) and \(A(C\delta)\) vanish at that clean
row, killing the edges from its at most two earlier distinct
carriers by the two-clock Vandermonde. Then \(Ac=0\) there;
cleanliness forces its clock zero, and its remaining edge to the
origin is also zero. This row's numerical stage profile would
duplicate the origin, contrary to full prefix rank. The same two
pure reads rule out fewer than three carriers before the first
nonzero clean clock even if more than one clean origin occurs.

If instead at least five carrier rows were before that first
nonzero clean clock, the carrier trace of \(A(CU)\), of degree at
most four by §1, would have at least five distinct zeros by strict
chronology and therefore vanish at every carrier. In \(E_4\) the
difference from its scalar model \(I_1(X)=\int_0^X ZQ(Z)\,dZ\)
lies in \(\delta K[X]_{\le2}\). Hence trace zero forces \(Q\mid I_1\):
the model plus a \(Q\)-multiple of degree at most four vanishes at
the ten carrier clocks. As \(Q(0)\ne0\), this would force
\[
q_2X^2+q_1X+q_0 \mid
3q_2X^2+4q_1X+6q_0
\]
where \(Q=q_2X^2+q_1X+q_0\). If the degree is two the quotient's
leading constant is 3, and if it is one it is 4; in either case
comparing the nonzero constant term gives a contradiction. Thus
the first nonzero clean occurs after exactly three or four carriers.

The active five-clean branch and the ERK11 stage interval 17–18
remain open. The portable Lean file checks cleared scalar and
census steps, not the real splitting theorem or the prior root
isolation.
