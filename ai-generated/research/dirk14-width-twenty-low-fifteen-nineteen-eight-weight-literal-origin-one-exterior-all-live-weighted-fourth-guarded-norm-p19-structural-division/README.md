# Exact structural division of the degree-6720 guarded norm at 19

**Source-only first check, unrun.** Use only the existing real DIRK14
width-twenty chart: seven-pair ranks \((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\),
eight ordinary nonzero weights, a literal weighted origin, one ordinarily
weighted exterior singleton, noninvariant \(F_6^0\), three live early
proper heads, first physically weighted nonorigin raw at the fourth
proper debut, and five exterior ghosts before the third proper raw.
The first two proper clocks are an unordered pair \(a,b\), the actual
third is \(u\), the actual fourth is \(r\), and \(D\) is the original
fourth diagonal. No additional branch or unrestricted stage bound is
claimed.

## 1. Two further exact clock factors

Use the actual homogeneous marked and first-adjoint cubics \(M,F\)
and their padded degree-\((3,3)\) determinant \(R\), equations (1)–(5)
of the [two-cubic proof](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-two-cubic-resultant-p19-preflight/README.md).
The [checked sharp-degree proof](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-sharp-degree/README.md)
uses exactly
\[
 B=r^{10}(r-u)^4(r-a)^2(r-b)^2(u-a)(u-b)u
\]
and shows \(R/B\) is polynomial over
\(S=\mathbb Z[1/(420\cdot6435)]\). The reduced norm from the
[reconstruction receipt](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-reconstruction-receipt/README.md)
is the product of these **actual quotients**, not independently
monic normalizations of them. Strengthen the exact factor to
\[
 B_\sharp=B\,r^2(u-a)(u-b).
\]
Each additional factor is nonzero at the actual role. The following
two arguments take place over characteristic zero using the exact
cubics of that proof, before reducing anything modulo 19.

**At \(r=0\).** Substitute \(D=r\delta\) and write
\(M(r\delta)=r^3 M_0(\delta), F(r\delta)=r^3 F_0(\delta)\).
Explicitly \(S_i,V_i,\widehat\Delta\) are divisible by \(r\),
and the three terms of \(F\) carry powers at least \(3,3,5\).
The change of variable in the padded resultant contributes \(r^9\);
the two scalings contribute \(r^{18}\).
Thus \(R=r^9\operatorname{Res}_{3,3}(M_0,F_0)\). At \(r=0\), put
\(T_0=\tau(0)\), with \(\tau(x)=(x-a)(x-b)(x-u)\). The formulas give
\[
 \widehat A_j=T_0/(j+2),\quad
 \widehat\Delta/r=T_0^2(1-6\delta)/72,\quad
 \widehat L_c=uT_0/6,\quad
 S_u/r=-u P_u(1-2\delta).
\]
The specializations of **each** \(S_i/r,V_i/r\) have the factor
\(1-2\delta\), since \(E_i(0)=2P_i(0)\). The resulting \(F_0\)
specialization is
\[
                 (S_u/r)\,uT_0^2(12\delta^2-6\delta+1)/72 .
\]
Over \(\mathbb Q(u,a,b)\), the root \(\delta=1/2\) is simple:
the quadratic evaluates to \(1\) and \(-uP_u\,uT_0^2\ne0\).
It lifts as a formal root \(\delta_*\) of \(F_0\) in \(r\),
with constant \(1/2\). At this lift all \(S_i/r,V_i/r\) have
order at least one. Each term of \(M_0\) has three such
factors, hence \(M_0(\delta_*)\) has order at least three.
Division of \(F_0\) by its monic affine factor
\(\delta-\delta_*\) is exact over power series. Multiplicativity
for the homogenized resultant (padded degrees \(1+2\))
therefore gives at least three additional powers of \(r\).
Together \(r^{12}\mid R\), including when the complementary
padded quadratic has a root at infinity.

**At \(u=a\).** Write \(\epsilon=u-a\). At \(\epsilon=0\), the
specialized \(S_u\) and \(S_a\) are equal, say \(S_*\).
Both corresponding \(\tau'\)-values vanish, so both \(V\)'s
are multiples of \(S_*\) by (1). Because the last term of \(F\)
also contains \(\tau'(u)\), the specialized \(F\) is divisible
by \(S_*\). The affine \(S_*\) has a simple finite root of that
\(F\) over the generic remaining-coordinate field. To see that
the complementary factor does not vanish identically there,
the polynomial test specialization \(a=u=-1,b=0,r=1\)
has \(S_*=4-22D\); at its root \(D=2/11\) the complementary
factor is
\[
 \left(\frac{89}{2800}-\frac{64}{1155}\right)\frac{-20}{11}
       -\frac{40}{847}.
\]
Indeed \(\tau=x(x+1)^2\), the moments are
\(31/30,49/60,71/105\), and \(\widehat L_c=-5/14\);
the displayed number is nonzero, with reduction \(3\) at \(17\).
This test only verifies a generic coefficient, not a legal role.
Lift the simple root of \(F\) as a power series in \(\epsilon\).
On this lift \(S_a,S_u,V_a,V_u\) all vanish to order at least one.
Every summand of \(M\) has at least two of these four factors.
The same padded-resultant argument gives \((u-a)^2\mid R\).
Exchanging \(a,b\) proves \((u-b)^2\mid R\).

All the displayed factors of \(B_\sharp\) are powers of
pairwise nonassociated monic linear factors, up to sign, in the
role variables. Divisibility over the rational function fields
used for the lifts implies divisibility of the polynomials over
\(\mathbb Q[r,u,a,b]\); repeated monic division leaves coefficients
in \(S\). Thus \(R/B_\sharp\) is polynomial over \(S\), and it is
zero at the true role. These strengthened divisibilities do not
assume that any actual parameter, diagonal, or clock remains
nonzero or finite in a residue field.

## 2. Exact scalar conventions in the symmetric product

Use precisely \(J_7,J_6\) as given by the integer Jacobi generator
in the [comparison packet](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-comparison-norm/replay.py).
In characteristic zero put
\[
 W^{\rm mon}_T(X)=\frac{J_7(X)+T J_6(X)}{6435},\qquad
 C_0(T)=\prod_{i=1}^7\rho_i=-W^{\rm mon}_T(0)=\frac{8-7T}{6435},
\]
where the \(\rho_i\) are all seven roots with algebraic multiplicity.
Define the **discriminant of this monic hull**, not its monic
normalization as a polynomial of \(T\), by
\[
 \mathcal D(T)=\prod_{i<j}(\rho_i-\rho_j)^2
             =-\operatorname{Res}_X(W^{\rm mon}_T,\partial_X W^{\rm mon}_T).
\]
The sign is \((-1)^{7\cdot6/2}=-1\). If instead using the raw
hull \(J_7+T J_6\) and derivative, the same expression would
divide that raw resultant by \(6435^{13}\) **before** the minus
sign. The distinction matters in checking exact coefficient arrays.

In the product over 420 roles, each fixed endpoint appears in
\(6\binom{5}{2}=60\) roles, so the additional \(r^2\) factors
give \(C_0^{120}\). For each ordered pair of distinct root indices
\((u,a)\), there are five choices of \(r\) and then four choices
of the other unordered-pair member. Hence the \(u-a,u-b\)
product contributes each directed difference to exponent \(20\);
each opposite pair multiplies to that squared difference to
exponent \(20\), with even sign. Thus, exactly in \(S[T]\),
\[
    \mathcal N=C_0^{120}\mathcal D^{20}\mathcal N_\sharp,\qquad
    \mathcal N_\sharp=\prod_{\text{420 roles}}(R/B_\sharp).
\]
The polynomial \(\mathcal N_\sharp\) remains necessary at the
physical role: its defining quotient divides only already earned
nonzero factors there. The extra factors' removals are **not**
performed by evaluating \(B_\sharp\) at singular residues.

Since the hull and derivative depend affinely on \(T\), its
degree-\(13\) Sylvester coefficient in \(\mathcal D\) is the
padded resultant of \(J_6,J_6'\) in degrees \(7,6\) (up to
a fixed nonzero unit); both degrees drop, so that coefficient is
zero. In characteristic zero there is one linearly diverging
root with slope \(-1716/6435\) and six bounded roots tending
to the distinct \(J_6\) roots, as in the sharp-degree proof.
Their differences give exact degree \(12\) of \(\mathcal D\).
With the exact parent degree 6720, \(C_0\) of degree one gives
\(\deg\mathcal N_\sharp=6720-120-20(12)=6360\).
All these polynomials have coefficients integral at 19.
Since the parent norm has a 19-unit leader, the exact product
and these full degrees imply all three leaders, including
\(\mathcal N_\sharp\)'s, are 19-units. The first check tests
these leading and scalar conventions rather than imposing
monic coefficients on the supplied input.

## 3. Bounded exact test that may be authorized separately

The script reads the literal checked reconstruction stdout and its
coefficient digest, with the **unnormalized** \(\bar{\mathcal N}\)
of degree 6720, leader \(3\), constant \(13\). It checks the
four mathematical source and receipt manifests. The hull leading
coefficient \(6435\) is a unit at 19, so reduction uses this
same fixed normalization for every sampled \(T\), including
zeros of \(C_0\) or \(\mathcal D\).

* **Standard:** evaluate \(\overline{\mathcal D}\) at the fixed
  19 prime-field arguments by the \(13\times13\) Sylvester
  determinant with the minus sign. Reconstruct the ascending
  coefficient array by Newton interpolation on 13 points,
  cross-check the other six, and divide the existing degree-6720
  array by the explicit degree-360 product.
* **Direct:** use the determinant of multiplication by
  \(\partial_X W^{\rm mon}_T\) on the degree-seven monic quotient
  algebra, again with the minus sign. This works with repeated
  or zero hull roots. Expand the \(7\times7\) determinant by
  permutations, interpolate independently by Lagrange, and
  check all values. Divide successively by the **actual nonmonic**
  \(C_0\) 120 times and by the actual \(\mathcal D\) 20 times,
  through short exact long divisions. Do not silently rescale.

Both modes require exact recombination and report the same full
quotient coefficient array, determinant samples, divisor leader
and digest, and exact versus monic-normalized quotient digests.
A nonzero remainder or missing full degree is a recorded failure.
At most 19 small determinant and interpolation arguments run.
The direct path has \(19\cdot7!\) determinant summands and fewer
than \(3.4\times10^6\) short-division coefficient updates; main
polynomial arrays have at most 6,721 entries. The script imposes
a 12-second cap per arithmetic invocation, sequential modes only
if approved. No two simultaneous preflights are needed.

The check does not factor the quotient or perform any gcd
sieve. It keeps every remaining factor, regardless of
multiplicity or intersection with \(C_0\mathcal D\).
In particular, a coalescent or zero-clock residue fiber has not
been discarded. No common point at diagonal infinity, other
diagonal-guard residue, or repeated resultant factor is
declared impossible. No fifth companion, parameter-field
construction, root scan, extra norm sampling, or new prime
is called. A subsequent residue screen is a separate stage.

~~~sh
sha256sum -c SHA256SUMS
bash divide.sh
bash divide.sh direct
~~~

No mathematical arithmetic from this draft has been executed.
