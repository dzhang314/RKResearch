# No distinct-live eight-row completion of the five-evaluation F11 attachment

Take any of the [four exact dense-six F11 heads](../erk12-f11-real-dense-six-three-contacts)
and any nonzero real dilation. Denote the three literal
primitive contacts by \(0,x,y\), and the two additional
evaluation sites by \(a,b\). There are eight new scalar
rows, with distinct clocks disjoint from all five old
evaluation sites, and all eight new ordinary weights
nonzero. The new strict block is arbitrary, as are
the old output weights. The attachment is
\[
        (I-BE)D+U_a R_a+U_b R_b,\qquad
             R_s=I_sD-e_s^{\mathsf T} A_F .
\]
Here \(R_s\) is the actual old primitive discrepancy
at the stated evaluation site, and \(U_s\) is an
arbitrary real column. **This chart cannot have
ordinary order twelve.** No clock ordering by numerical
value, positive weights, fixed head scale, terminal
unit clock, canonical first adjoint, active old
weight, or auxiliary moment-rank guard is assumed.

This is a uniform closure of the distinct-live chart
illustrated by the [exact order-ten control](../erk12-f11-dense-six-five-eval-actuation-order10).
It does not exclude an exactly zero raw ordinary
weight, retained raw contact, repeat, different
old actuator, or arbitrary nineteen-stage tableaux.

## 1. The actual old support and the first two deviations

Let \(K_5\) be the product over the five old evaluation
sites and \(K_3\) the product over the three literal
primitive contacts. Let \(\ell_s\) denote the degree-four
old cardinal polynomial for site \(s=a,b\).
Both \(R_s\) vanish on the actual old profiles
through size five. Thus through size six the raw
profiles are nominal. The old physical span through
size six has rank eleven; the ordinary order
conditions on this span force the old output to
be \(\mu D\), with
\(\mu(f)=\int_0^1 f-\lambda E f\).
On safe roots (all children of size at most five),
all five old evaluation sites have nominal profiles.
Their true size-seven \(h=g-D\Phi_F\) span is
\(K_5P_1\) (degree and five evaluations give the
upper rank, two original pivots give the lower rank).
These raw roots are likewise nominal, so their
ordinary conditions give \(\mu(K_5)=0\).
On \(P_5\) this forces the old output to be supported
on those five literal evaluation coordinates.
The original bush tests now give the true signed
scalar rule through degree eleven. No extra degree
is required.

For a size-six child, the two actual \(R_s\) have
rank two on the twenty original profiles.
A unary parent and up to five leaf marks then give
the exact moment tests
\[
              \lambda C^j U_s=b_s s^j\quad(0\le j\le5)
\]
for each separate \(s\), where \(b_s\) is the actual
old weight there. The scalar coefficients and
root costs are those of the original size-six
child, its parent, and the indicated leaves.
For a more general eligible input root with one
size-six child and \(m\) leaves, the scalar
shift is exactly \(C^m U_s R_s\); its \(h(s)\)
is \(s^m R_s\). The other three contacts remain
zeros on this input. These are physical profile
statements, including the two nonliteral old
primitive responses.

Write \(T=1-X\), also evaluated on the raw
diagonal. For \(j=0,1\), an actual output root
with the indicated outer mark gives the boundary
deviation
\[
       \delta_j\coloneqq\lambda T^j B
                   -\lambda T^{j+1}/(j+1).
\]
Safe sources through size \(11-j\) fill
\(K_5P_{5-j}\) because the successive true bushes
give every next leading degree after size seven.
Their equations give \(\delta_j E(K_5P_{5-j})=0\).
The pure scalar moment and the \(U_s\) moments
pay the nominal part against the original
large child's \(h\) and contact values. Thus,
for the eligible roots with a size-six child
and \(m\le4-j\) leaves, the other true tests
are precisely
\[
          \delta_j\bigl(s^m E\ell_s+C^m U_s\bigr)=0 .
                                                               \tag{1}
\]
Indeed their \(h\) has degree at most \(6+m\);
subtracting its bad-contact cardinal pieces
leaves \(K_5P_{5-j}\). The size-six
primitive-response rank two then isolates both
actual \(R_s\) amplitudes. The largest
ordinary root used in these arguments has
size twelve. No relation between \(\delta_0\)
and \(\delta_1\) is presumed.

## 2. Removing all distinct-live scalar variables

Let \(N\) be the physical raw nodal polynomial.
Fix one of the two levels \(j\), and suppose its
deviation is nonzero. Leading interpolation gives
\[
        \delta_{j,i}=\frac{p(c_i)}{K_5(c_i)N'(c_i)},
                   \qquad p\in P_{1+j},\quad p\ne0 .
\]
For the moment tests above, raw cardinal evaluation
at \(s\) is one solution of the six equations on
\(U_s\), and the homogeneous numerator over the
live \(\lambda_i N'(c_i)\) is affine. Therefore
\[
   (c_i-s)\lambda_i N'(c_i)U_{i,s}=P_s(c_i),\qquad
                        P_s\in P_2,\quad P_s(s)=-b_s N(s).
                                                               \tag{2}
\]
This uses no rank choice in the other moment
constraints. It also holds when the old weight
\(b_s=0\).

Set \(G(c_i)=\lambda_i K_5(c_i)N'(c_i)\), all nonzero.
For any \(U_s\ne0\), define \(Q_s\) by interpolation
on the eight raw nodes:
\[
                  Q_s(c_i)=\frac{p(c_i)P_s(c_i)}{G(c_i)} .
\]
It is nonzero since the product \(pP_s\) is
nonzero of degree at most \(3+j<8\).
Subtracting \(s\) times each previous equation
in (1) shows \(\sum Q_s(c_i)c_i^k/N'(c_i)=0\)
for \(0\le k\le3-j\). Thus
\(\deg Q_s\le3+j\). The true scalar rule and the
same leading read give
\(\int K_5 Q_s P_{3-j}=0\): the total degree
is at most eleven and the raw leading numerator
with \(X^k\) has degree at most six.
The zero-mark equation in (1) gives
\[
          Q_s(s)=-p(s)/K_5'(s).
\]
This follows by evaluating the constant interpolation
relation on each of \(p(X)/(X-s)\) and
\(Q_s(X)/(X-s)\).
Also
\[
 \int \ell_s Q_s
    = b_s Q_s(s)-\frac{p(s)P_s(s)}{K_5'(s)N(s)}
    =0
\]
by the scalar rule and (2).
Consequently
\[
                 Q_s\ \perp\ (K_5/(X-s))P_{4-j} .
                                                               \tag{3}
\]
All formulas divide only at the distinct, off-evaluation,
live raw nodes or \(N(s),K_5'(s)\ne0\).

## 3. First-primitive resultants force a real terminal unit

If \(\delta_0\ne0\), then some \(U_s\ne0\):
otherwise (1) gives \(p(a)=p(b)=0\) for an affine
nonzero \(p\). By (3), a nonzero \(Q_s\in P_3\)
is orthogonal to \((K_5/(X-s))P_4\).
In particular two four-by-four moment determinants
are zero, with weights \(K_5/(X-s)\) and
\(X K_5/(X-s)\), respectively.

As a function of the nonzero real head dilation \(\rho\),
each weight is a product of \(X\), three factors
\(X-\rho r\) for the other nonzero old reference
sites, and optionally a further \(X\).
Thus each determinant is a polynomial of degree
at most twelve in \(\rho\). The replay constructs
the exact degree-twelve coefficients directly and
certifies the corresponding Sylvester resultant
nonzero for each of the two sites on all four
actual head branches. Therefore
\(\delta_0=0\) for any possible order-twelve tableau.
The strict last raw column and its live weight
now force its actual clock to be 1.

## 4. Second-primitive resultants close the remaining case

At the penultimate raw column the only possible
receiver is the actual terminal clock 1, so the
marked deviation \(\delta_1\ne0\). Its polynomial
\(p\in P_2\) vanishes at 1. If both \(U_a,U_b\)
were zero, (1) would give two further distinct roots
\(a,b\), a contradiction. Thus at least one \(U_s\)
is nonzero. For each such column (3) gives
\(Q_s\in P_4,\ Q_s(1)=0\) orthogonal to
\((K_5/(X-s))P_3\). Writing \(Q_s=(X-1)R_s^*\)
with \(R_s^*\in P_3\) shows that the four-by-four
moment determinant with weight
\((X-1)K_5/(X-s)\) is zero.

If the other column, at site \(r\), is identically
zero, then its pure moment forces \(b_r=0\),
and its zero-mark equation in (1) forces \(p(r)=0\).
Let \(F=K_5/(X-r)\). For the already nonzero \(Q_s\),
let \(H\in P_7\) interpolate
\(\lambda_i F(c_i)N'(c_i)Q_s(c_i)\) on the eight
raw nodes. Then
\[
                   (X-r)H-[X^7]H\,N = pP_s .
\]
It holds pointwise at all raw sites and the two sides
have degree at most seven, so it is a polynomial
identity. At \(r\), \(p(r)=0\) forces \([X^7]H=0\).
But this leading coefficient is
\(\sum_i\lambda_i F(c_i) Q_s(c_i)=\int F Q_s\)
by the original scalar rule and the zero old mass at
\(r\). Together with \(Q_s\perp K_5 P_2\), this
gives \(Q_s\perp F P_3\) as well. Thus the missing
site's marked determinant must also vanish.
This proves both determinant zeros without any
assumption about the old bad masses or moment
kernel rank.

The two marked degree-twelve polynomials have a
nonzero Sylvester resultant on each of the four
actual head branches. They cannot vanish together
at any real scale. This finishes the closure.

## Exact replay and scope

The coefficient circuit refines the two pinned
degree-56 real brackets and uses the stated
outward radical branches. Each moment entry is
integrated as a rational monomial. Polynomial
determinants are expanded exactly, and nonzero
outward Sylvester determinants certify the
resultants of these exact algebraic polynomials.
All twelve resultant guards pass, with the
actual old prerequisite ranks independently
rechecked. There is no approximate common-root
or numerical rank inference in the exclusion.

Use Python 3, SymPy and python-flint, setting
RK_RESEARCH_DIR for out-of-tree replay:

    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log

This is a written proof with exact-root outward
checks, not a Lean result or a global stage bound.
