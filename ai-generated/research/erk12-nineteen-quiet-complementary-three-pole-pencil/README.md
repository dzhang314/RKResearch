# The remaining quiet chart has a mandatory first rough tap and a fixed three-pole pencil

**Result.** In the remaining real fixed literal quiet complementary
rank-seventeen chart, the first positive honest is physical10 and
the literal \(A_{11,10}\ne0\) is necessary in **all five** surviving
position triples. In the three triples with second positive
honest at 13 or 14, the actual three possible rough first-tap
clocks obey a constrained four-by-four pencil: a specific
weighted fixed matrix preserves honest quadratics and carries
evaluation at the second rough time to evaluation at the first.
A closed-form inverse uses a skew-symmetric off-diagonal Cauchy
matrix. These are necessary conditions, not a proof that
any of the five remaining triples is impossible.

## 1. Mandatory actual \(A_{11,10}\ne0\) in all five placements

Use the [shared-mark transfer](../erk12-nineteen-quiet-complementary-shared-mark-transfer/README.md)
for the exact first-at-ten floor and for the three possibilities
with \(i_a\ge13\): \((10,13,14),(10,13,15),(10,14,15)\).
It already proves \(A_{11,10}\ne0\) there.

If \(i_a=12\), suppose instead \(A_{11,10}=0\).
The optional honest \(p\)-peer is at 18, so physical11 then
has true \(AP_{11}=0\); it may be omitted **only from the
Cauchy pole set**, not from the original strict matrix.
All genuine rough residues of \(s\odot AP\) are now on the
two remaining rough columns strictly after \(a\).
For \(i_b=14\) they are physical13,15.
The [two-late-rough proof](../erk12-nineteen-quiet-complementary-two-late-rough/README.md)
uses \(i_p<i_a\), actual \(a,b,c,d\) at 12,14,16,17, and its
two candidate rough poles after \(a\). The extra physical11
is before all its tested output columns (12,13,14,15,16,17),
so it contributes to none of them. The actual compared
\(i_p,i_a\) rows still have the two strict rough zeros, and
the phase still has \(AP_{13}\ne0\): the
[earliest rough-tap theorem](../erk12-nineteen-quiet-complementary-earliest-rough-tap/README.md)
requires a rough tap before third, and physical11 is silent.
Thus the earlier remainder solve, its nonzero \(n(c_{13})\),
and the actual two-mark test apply exactly as written.

For \(i_b=15\), use the two candidates at 13,14 and the
[two-mid-rough proof](../erk12-nineteen-quiet-complementary-two-mid-rough/README.md).
Its true grade-seven \(AP\) Cauchy denominator again has
exactly the requisite two rough candidates, and its two
marked comparisons start at the same literal columns 13,14.
The old \(i_p\) row is still strict there, and the extra
AP-silent raw11 cannot contribute to any later column.
Its argument assumes neither actual 13 nor actual 14
has a nonzero AP-read. This also exits, proving the
mandatory earliest tap in the last two triples.

## 2. The actual three-pole shape when \(i_a\ge13\)

Assume from now on \(i_a\ge13\).
Use actual physical \(x=c_{11},\rho=c_{12}\), and \(\tau\)
the time of the last rough row (15,14,13, respectively in
the three stated triples). The first two rough rows
precede all four later honest rows, and the last \(\tau\)
is their sole potential rough successor. The three
rough labels are distinct signed heads, with nonzero
\(s\)-reads and distinct from the four later fixed honest
clock sites \(\mathcal H\). No numerical position relative
to the interval \([0,1]\) is assumed.

Let \(P\) be the true grade-six \(p\)-indicator, \(U(z)=U_1(z)\)
its nonzero advanced honest read, \(F=XD,\ f=JF\),
\(H=\prod_{z\in\mathcal H}(X-z)\), \(G_p=132H\).
The actual three \(sP_2\) moments on \(AP\in E_7\) give its
Cauchy row with denominator \(G_p\cdot(X-x)(X-\rho)(X-\tau)\)
and numerator \(N=\xi n\), \(\xi\ne0\), \(n\) monic of degree
at most three. We allow silent last or middle raw residues;
\(n(x)\ne0\) follows from the mandatory actual \(AP_{11}\ne0\).
In all cases \(n(z)\ne0\) for \(z\in\mathcal H\) by the nonzero
honest residues. Put \(w_z=1/n(z)\) and
\(t_z=(z-x)(z-\rho)(z-\tau)w_z\).

Use the earlier fixed matrix
\(\mathsf M_{kz}=f(k)\mathcal C_k(z)/(U(k)H'(z))\),
where \(\mathcal C_k(z)=U(z)K_{p,k}(z)/(z(z-p))\).
All four fixed honest sites here are actual original honest
coordinates; any additional physical18 peer is silent for
the marked row by \(s_{18}=s_{19}=0\).
The general physical comparison in the shared-mark proof
applies to any \(\phi\in P_2\) that kills all actual rough
successors at the honest columns and at the tested rough
column \(r\). Explicitly the strict \(s\phi(C)A=sV_\phi(C)\)
scalar cubic interpolates from those four actual honest
columns, and the true degree-three row polynomials
\(P_{p,k}\) cancel, leaving
\[
       \sum_{k\in\mathcal H}\frac{\phi(k)}{H'(k)}
         \frac{\big(\mathsf M(t_z/(z-r))_z\big)_k}{t_k}=0.
                                                                  \tag{1}
\]
For an earlier honest receiver, both its physical rough-column
tap and its cubic comparison are strictly zero, so this formula
does not fabricate a late tap. It depends only on the actual
honest scaling \(s_{i_z}/\xi=1/[t_z G_p'(z)U(z)]\), which
follows from the true three-pole residue here.

Let \(\mathsf D=\operatorname{diag}(z:z\in\mathcal H)\).
Use \(\phi=(X-\tau)\psi,\ \psi\in P_1\), at both \(r=\rho,\tau\);
all potentially later rough contributions are killed.
Writing \(u=(\mathsf D-xI)(\mathsf D-\rho I)w\), the same
barycentric argument shows that both
\[
       \mathsf M(\mathsf D-xI)(\mathsf D-\tau I)w,\qquad
       \mathsf M(\mathsf D-xI)(\mathsf D-\rho I)w
\]
are in \(\operatorname{span}\{u,\mathsf D u\}\).
Because \(\rho\ne\tau\), their difference and a linear
combination give \(\mathsf M(\mathsf D-xI)w\) and
\(\mathsf M\mathsf D(\mathsf D-xI)w\) in that span.
Define the genuine fixed-matrix rescaling, on four site vectors,
\[
 \mathcal T=\operatorname{diag}\bigl(n(k)/(k-x)\bigr)
       \,\mathsf M\,\operatorname{diag}\bigl(1/n(z)\bigr).
\]
The last two image statements mean that
\(\mathcal T((X-x)P_1)\) consists of quadratic tables divisible
by \(X-\rho\).

At actual \(r=x\) use the **different** mark
\(\phi(X)=(X-\rho)(X-\tau)\) in (1).
It kills both later rough coefficients at the actual old11,
and all rough successors of the honest columns. The resulting
single equation says that the cubic interpolation coefficient
of \(\mathcal T((X-\rho)(X-\tau))\) vanishes.
The two polynomials \((X-x),X(X-x)\) span the quadratic
kernel of evaluation at \(x\), and
\((X-\rho)(X-\tau)\) is nonzero at \(x\).
These three tests therefore prove
\[
        \mathcal T(P_2)\subset P_2,\qquad
             \big(\mathcal T[(X-x)P_1]\big)(\rho)=0 .
                                                                  \tag{2}
\]
Here \(P_2\) is the actual numerical subspace obtained by
evaluation at the four fixed honest labels.
No degree bound on the raw \(A\)-row was imposed.

In the particular triple \((10,14,15)\), all four later
honest columns also follow \(\tau\), so at \(r=\tau\) all of
\(P_2\) in (1) is allowed. Its constant fit gives in addition
\[
     \mathcal T\big((X-x)(X-\rho)\big)
                    =\lambda (X-\rho)(X-\tau).                  \tag{3}
\]
This stronger full-last-column test is **not** asserted
for either \(i_a=13\) case, where \(\tau\) is a rough
successor of an honest column.

## 3. An explicit inverse and the resulting left eigenpencil

The matrix \(\mathsf M\) is invertible over the true real field,
not just in a formal nonsingular special case. Let
\(x_k=k(k-p)\), and consider a polynomial \(R\in P_3\).
The anchored primitive
\[
    V^*(X)=J[X(X-p)R](X)
           -\frac{f(X)}{f(p)}J[X(X-p)R](p)
\]
has double zeros at 0 and \(p\): the values are zero and
both terms' derivatives are divisible by \(X(X-p)\).
It has degree at most seven, hence \(V^*(X)=X^2(X-p)^2 V(X)\)
for \(V\in P_3\). Its actual derivative gives the exact
operator identity
\[
  R=\operatorname{rem}_H\bigl[X(X-p)V'+(4X-2p)V\bigr].
                                                                  \tag{4}
\]
Indeed \(f'=132X(X-p)H\), so the subtracted derivative
disappears modulo \(H\). The operator in (4) is invertible:
if its remainder is zero, the polynomial in brackets is
a constant multiple of \(H\) by degree. Integrating the
derivative of \(X^2(X-p)^2V\) then gives a constant multiple
of \(f(X)\). The actual \(p\)-value is zero, so the nonzero
\(f(p)\) forces that multiple and then \(V\) zero.

For a four-site column \(v\), take the cubic \(R\) with
\(R(z)=U(z)v_z/[z(z-p)]\). The definition of
\(K_{p,k}(z)\) and the scalar cardinals immediately give
\((\mathsf M v)_k=132 V^*(k)/U(k)\).
Using (4) and the standard Lagrange derivative formula,
one obtains
\[
       \mathsf M^{-1}=\tfrac1{132} S\,\mathsf B\,S^{-1},
       \qquad S_{kk}=x_k^2 H'(k)/U(k),
\]
where
\[
  \mathsf B_{kz}=\frac{1}{k-z}\quad(k\ne z),\qquad
  \mathsf B_{kk}=\frac{1}{k(1-k)}+\frac{1}{k-p}.
                                                                  \tag{5}
\]
For the off-diagonal formula directly differentiate the
\(z\)-cardinal at \(k\ne z\); its derivative is
\(H'(k)/[(k-z)H'(z)]\).
The unmapped diagonal is
\(H''(k)/(2H'(k))+2/k+2/(k-p)\).
The explicit fixed polynomial \(D\) satisfies
\(X(1-X)D''+(2-4X)D'+40D=0\). As \(D=(X-p)G_p\),
at \(k\ne p\) this gives
\(H''(k)/(2H'(k))=(2k-1)/(k(1-k))-1/(k-p)\),
which proves the diagonal in (5).
All these denominators are nonzero from the fixed distinct
positive honest roots. [replay.py](replay.py) independently
checks (5) times \(\mathsf M\) at both complete split primes
181 and 479 (the exact determinant products for \(\mathsf M\)
are 61 and 326). Formula (4), not a heuristic residue,
proves invertibility.

Hence (2) makes \(\mathcal T\) an automorphism of \(P_2\).
Its functional \(L\mapsto(\mathcal T L)(\rho)\) is nonzero
on \(P_2\) (surjectivity includes constants), and vanishes
on the codimension-one subspace \((X-x)P_1\). It is therefore
a **nonzero** scalar multiple of \(L\mapsto L(x)\).
Also the first assertion in (2) yields, by the codimension-one
barycentric annihilator of \(P_2\),
\[
 \mathsf M^{\mathsf T}\bigl(n(k)/[(k-x)H'(k)]\bigr)_k
       =\mu\bigl(n(k)/H'(k)\bigr)_k,\qquad \mu\ne0.
\]
Here \(\mu=0\) is excluded by invertibility and the actual
nonzero left vector. Equivalently (5) gives
\[
             \mathsf B^{\mathsf T}R
                          =\frac{132}{\mu}(\mathsf D-xI)^{-1}R,
            \qquad R_k=\frac{x_k^2 n(k)}{U(k)}\ne0.
                                                                  \tag{6}
\]
In (3) the scale \(\lambda\ne0\) also follows from invertibility.
Equations (2), (3) as scoped, and (6) are new necessary
conditions of the three-pole residual, not sufficient
tableau conditions and not an exclusion. In the two
\(i_a=12\) cases this section does not apply because the
second actual rough can be a successor of the first
interior honest comparison column.
