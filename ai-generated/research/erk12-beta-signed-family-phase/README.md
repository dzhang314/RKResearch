# A genuine signed equal-clock phase split with all order-eleven flats

There is a strict **real algebraic 19-stage tableau** with
sixteen nonzero physical first-Beta masses at thirteen distinct
scalar clocks. It pays every one of the **572 literal flat
rooted conditions through eleven**. The early row \(\Theta\)
annihilates **all 7,813 actual rooted profiles through twelve**.
The signed first/second moment block at the repeated clock is
nondegenerate, not a reweighting by \(\Theta\).
This is not a true first Beta eleven or an ordinary order-twelve
upper bound. The particular four-contact polynomial model is
[structurally closed at the late actual orders](CLOSURE.md).

## An actual phase, not a scalar relabeling

Use the fixed [eight-row affine head](../erk12-beta-thirteen-paid-dormant/README.md)
with scale \(e=11/20\). At its four equal-clock rows the
normalized primitive for any child is affine in
\(u=(1-t)/(1-3)\), with \(u=-1/2,-1,1/2,1\)
at physical rows 5, 6, 7, 8. Row \(u=0\) would be the
incoming fourth-order output \(B\).
The actual family agrees on all child sizes through three;
every actual rooted profile through size twelve is therefore
quadratic or lower in \(u\).
Put on the rough family rows 5, 6, 7 the weights
\[
                  q_e (1,-1/3,1/3).
\]
On any quadratic in \(u\) this contributes precisely
\(q_e\) times its value at zero. The weight at physical
row 8 is an independent \(p_e\), reading \(u=1\).
Thus the literal equal-clock moment block is
\[
 (\mu_0,\mu_1,\mu_2)=(q_e+p_e,p_e,p_e),\qquad
  \mu_0\mu_2-\mu_1^2=q_e p_e\ne0 .
\]
Our exact brackets give \(q_e<0<p_e\).
Neither phase is a duplicate of the other. The literal four-site
barycentric row \(\Theta\) still kills the whole quadratic family.
Its early partial parameter data are not inferred from output
flat conditions.

## A signed real reference which pays the size-six intercept

Write \(J=R_6/X\) for the nonzero-node left-Radau polynomial
from the [previous construction](../erk12-beta-thirteen-paid-dormant/README.md),
and \(q_0=\ell_1 J/J(0)\). The functional
\(\nu=\ell_1-q_0\operatorname{ev}_0\) on degree at most ten
is the positive five-node reference on the roots of \(J\).
In particular \(\nu(J f)=0\) through \(\deg f=5\).

Fix \(s=9/20\) and \(\epsilon=10^{-15}\).
Let \(U_4\) be the degree-four polynomial
\[
    U_4(Z)=\nu_X\frac{J(X)-J(Z)}{X-Z},
 \qquad
    Z_4=[\,((X-e)(X-s)U_4(X))^{-1}\,]\bmod J .
\]
At a root \(r\) of \(J\), \(U_4(r)\) is its positive reference
weight times \(J'(r)\), so the inverse exists.
Set
\[
      N_7=(X-e)(X-s)(J+\epsilon Z_4).
\]
At the five original reference roots, the values of \(N_7\)
are \(\epsilon/(\nu_r J'(r))\). Consequently
\(\nu(N_7 X^j)=0\) for \(0\le j\le3\), by the monic
cardinal identity. The seven nonzero nodes of \(N_7\), together
with the fixed origin mass \(q_0\), thus give a true scalar
quadrature \(\mu\) through degree ten. The other five roots
are real, simple and distinct from \(e,s\) by exact rational
opposite signs; their masses are strictly positive, as is the
mass at \(s\), while the mass \(q_e\) is negative.
These facts are verified by [circuit.py](circuit.py), using
outward dyadic intervals.

The ordinary-state reference polynomial \(P\) is monic cubic
on perturbed roots numbered 1, 2, 4 in increasing order.
The other two perturbed roots, \(s\), and the origin are the
four physical contacts. The fifth reference contact is the
**virtual** \(e,u=0\) phase; \(\psi\) is the remaining
reference functional on the three roots of \(P\).
At physical ordinary sites the primitive error at child size
four is \(P(C)\) times an affine; it is zero at every contact
and at the virtual \(e,0\) phase. Thus both lifted profiles
\(h,Ch\) are genuinely nonlocalized.
This design does not force the grade-five pair plus its \(C\)
multiples to rank four. The
[separate rank-four entrance](../erk12-beta-signed-family-rank-four/README.md)
does that.

For any size-five child \(t\) let \(a_t=B F_t-e^5/5\),
where \(B\) is the scaled virtual incoming row and \(F_t\)
is literal. On physical contacts prescribe the primitive
error \(a_t J(c)/J(e)\), with **zero** error at the origin.
On the virtual \(e,0\) phase this gives \(a_t\), exactly its
actual value. At ordinary sites prescribe a polynomial
\(Q_t\) of degree at most five, with
\[
             Q_t(r)=a_t J(r)/J(e)
                 \quad (P(r)=0).
\]
The other three values of \(Q_t\) are actual readings at
\(e,x,y\), used below. This is a real nonlocalized grade-six
intercept, not an assumed truthful virtual early row.
In the full scalar output, each linear moment of these size-six
errors through degree five equals
\(a_t \nu(J X^j)/J(e)=0\). Their quadratic moment equals
\(a_t a_u \nu(J^2)/J(e)^2=0\), again exact, because the
physical origin value is zero. All mixed grade-five/grade-six
moments through the required degree vanish because the
grade-five terms vanish on these reference sites.
The signed intermediate quadrature is essential to paying the
nonzero \(a_t\) without a sign contradiction.

## Causal construction of the literal stage rows

Use polynomial integration \(I f(X)=\int_0^X f\).
The exact initial head-rank calculation in the
[thirteen-paid packet](../erk12-beta-thirteen-paid-dormant/README.md)
shows that the formal old-zero size-five profiles have
\[
      f\in X(X-e)\mathbb R[X]_{\le2},\qquad
      \eta=\lambda(X-e).
\]
Here \(f\) is their nominal polynomial and \(\eta\) the
affine coefficient of the genuine size-five profile.
The possible pairs fill this four-dimensional product:
the old-plus-formal rank is ten, and the old rank is six.
The latter rank check used two independent size-four-child
error functionals. Any lawful first ordinary \(x\ne0,e\)
gives the same two-dimensional shape coefficient space:
the old-zero nominal \(X(X-e)(X-e/2)\) has nonzero integral
at \(x\), and zero integral at \(e\). Together with the
nonzero actual error at \(e\) this gives independence.

First, use the old donors to make the next row at \(x\)
true for all actual child sizes through three. Its actual
size-four primitive read and the \(e,u=1\) read fix the
two affine coefficients for every size-four child. The first
new \(x\) lifts the true through-four donor rank to six
because \(x\ne0,e,e/2\), so the next row at \(y\) can implement
these actual primitive reads. Fix each \(Q_t\) by its six
values at the three reference roots of \(P\) and at the known
ordinary \(e,x,y\). For child sizes at most four the same
specification gives exactly the existing \(P L_t\) (and zero
for sizes through three).

Here are the exact decisions of \(x,y\) before those solves.
Put \(a=x+y,\ b=xy\), \(T=(X-e)(X^2-aX+b)\), and
\[
 f_1=XT,\qquad f_2=P(0)T/b-P(X)(X-e).
\]
Once the old-zero profiles also vanish at \(x,y\), their
nominal \(f\) is a combination of \(f_1,f_2\):
\(f+P\eta\) is divisible by \(T\), and its value at the
origin gives the displayed constant coefficient of \(T\).
To append the first contact \(s\) their literal input must
be zero, so impose
\[
 I f_i(s)-(J(s)/J(e))\,I f_i(e)=0\quad(i=1,2).
\]
After multiplying the second equation by \(b\) these are
two **linear** equations in \(a,b\). The real guards prove
the pivot nonzero, \(b\ne0\), and two distinct real roots.
For all actual child combinations in the current donor kernel,
the virtual \(B\) reads zero, so their \(a_t\) coefficient is
\(-I f(e)\), exactly the term in the two gates. Thus these
are sufficient for the literal 17-equation contact solve.

The contact adds a donor direction since \(f_1(s)\ne0\).
The remaining nontrivial formal old-zero relation has nominal
\(f=f_1(s)f_2-f_2(s)f_1\) and affine coefficient
\(f_1(s)(X-e)\). Its prospective ordinary output polynomial
vanishes at \(e,x,y\) and, modulo \(P\), is
\(I f-I f(e)J/J(e)\). Hence the polynomial is \(T q\)
where
\[
              q=[\,T^{-1}(I f-I f(e)J/J(e))\,]\bmod P .
\]
Take the larger of its two distinct real roots \(z\).
The guard \(f(z)+P(z)f_1(s)(z-e)\ne0\) gives rank ten
on the first twelve physical donors. The interval circuit
separately checks every named pivot, orientation, and collision.
All forms vanishing on these donors have zero old physical,
nominal, and affine error data; in particular they also have
zero \(Q_t\) and contact primitive targets. Thus every later
row may solve the same actual rank-ten donor system with
the designated ordinary or contact value. This defines
literal strict real rows (for example choose any nonsingular
pivot submatrix and set the other taps zero).

## Exact scalar realization and raw replay

The first seven ordinary sites are
\(e,x,y,z,3/25,1/3,-1\). Let \(N_{\mathrm{ord},7}\)
be their nodal. It is positive at all three residual
reference sites. The last two ordinary sites are the roots
of the monic quadratic orthogonal through degree one under
\(\psi(N_{\mathrm{ord},7}\,\cdot)\). Their disjoint real
brackets and all physical/reference separations are exact.
The resulting nine ordinary sites have true \(\psi\) cardinal
weights through degree ten; the two extra degrees use the
two nodal moments. Moreover their three nodal values at the
reference sites are nonzero, and form, after multiplying by
reference masses, the one-dimensional barycentric null of
\(1,X\). The ordinary cardinal weights are consequently
nonzero: their formula is a common nonzero constant divided
by \(P(c_i)N'_{\mathrm{ord},9}(c_i)\).
This includes the independent \(p_e\).

The proof of the flat conditions uses exact root equations,
exact chronology, and exact virtual-measure identities.
Independently, [modular.py](modular.py) reconstructs all
strict entries and evaluates the literal unrestricted child
recursion at a denominator-safe simple split place. It checks
572 flat equalities and reports a nonflat diagnostic there.
That finite-place replay is not the proof of the oriented
real equalities.

~~~sh
python3 -B circuit.py
python3 -B modular.py 5527 646 2020 1020 4266 3653
sha256sum -c MANIFEST.sha256
~~~

The adjacent **erk12-beta-thirteen-paid-dormant** and
**erk12-twenty-beta-protected-twin** packets supply the
fixed rational head and generic actual tree routines.
