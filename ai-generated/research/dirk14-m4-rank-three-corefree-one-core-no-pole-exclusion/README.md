# DIRK14 real width-19 M₄ f₅=3: both no-pole one-core profiles are impossible

**Scoped exclusion.** Work with the real width-19, terminal-one,
C(2), full-E₁₁ M₄ flag, \(f_4=2,f_5=3\), reverse invariant
dimension \(k=0\), forward invariant dimension \(z=1\).
The [rational-head classification](../dirk14-m4-rank-three-corefree-rational-head/README.md)
leaves constant \(L\), affine \(L\) coprime to the fixed quintic,
or a genuine active pole at a simple common factor. This packet
excludes the **constant and affine coprime** cases. The genuinely
active pole and all nonzero reverse cores remain open here. There
is no change of the unrestricted stage floor.

## 1. The exact no-pole head and the two-cut quartic

Use the actual cubic mask \(h\) and the grade-four \(v\) equal
to a nonzero scalar multiple of \(Ah\). The prior proof gives
\(v=wL(c)\), \(v^2=wP(c)\), with \(P\) a monic quintic divisor
of \(D=L_7'/56\) omitting one fixed interior \(a\).
The scalar \(L\) is either constant \(1\), or \(x-\rho\) with
\(P(\rho)\ne0\). Both have exactly \(w=P/L^2,\ v=P/L\) on
their actual active head rows, and \(h w=0\).
If \(L\) has a root there is no active head at it. The canonical
terminal identity has \(e_s=G(c)+u_s+wS_0(c)\), \(G=xD\),
\(\deg S_0\le4\). The true clean contrast \(\Theta\), with
model \(P\), support \(0,a,1\), and grade five, is
\(P(c)-L(c)v\) after clearing the literal \(h\)-mask.
The genuine grade-six \(C\Theta\) determines the column to
\(a\), as before; the fixed nonzero \(J[xP]\) contacts show
that the actual clean row \(i_a\) is first among proper clean
rows and has nonzero diagonal. The ordinary moments of \(\Theta\)
give the fixed positive Lobatto masses \(\beta\) at these three
clean rows. Their \(q\) entries are zero by the grade-seven
Vandermonde test (and the terminal \(q_s=0\)). The separate
\(h\)-mask is a singleton with actual \(b=q=0\), by the full
local \(D_{12}\) trace and the annihilation of \(h\).
Each actual head label is one physical head row, even if a
clean or mask row shares that numeric clock.

Put \(q'_i=q_i/L(c_i)^2\) where \(L(c_i)\ne0\), and \(q'_i=0\)
at its root. This last assignment is consistent with \(q_i=0\)
there: a non-head stage is the singleton \(h\)-mask or clean;
\(P(\rho)\ne0\) limits a possible clean site there to \(0,a,1\).
Reducing scalar polynomials of degree at most eleven by
\((x-1)G\) using the terminal identity yields only head powers
through degree eight, the cap of \(D_{11}\) at \(z=1\). Thus
\(q\) kills scalar \(P_{11}\). Also \(q w=q' P(c)\) exactly on
physical coordinates, so \(q'\) annihilates \(P P_8\), as well
as \(L^2 P_{11}\). The two subspaces span all scalar polynomials
through degree thirteen: their dimensions are 9 and 12 and
their intersection is \(L^2 P P_6\) of dimension 7 (coprimality
and the degree caps, also when \(L=1\)). This proves that the
pooled \(q'\) annihilates powers through thirteen.

Let \(\mathcal P\) be the extra clean labels among the five
\(P\)-roots, \(P_T\) their monic hull, \(P_U=P/P_T\).
Let \(H_*\) be the monic hull of all head labels and let their
number be \(m\). The full physical stage count is
\(19=1\text{ mask}+(3+|\mathcal P|)\text{ clean}+m\).
All remaining possible \(q'\) pools lie on the \(m+|\mathcal P|=15\)
distinct roots of \(P_T H_*\), with one supported row at each.
The pooled row is nonzero; the fifteen-node Vandermonde bound
therefore forces every pool nonzero and
\[
  q'_{\rm pool}(r)=\kappa/(P_T H_*)'(r),\qquad \kappa\ne0 .
\]
The true weighted \(bv=qB_2(c)\) has \(\deg B_2\le2\) and
\(B_2=0\) on the present \(P\)-root sites, so \(B_1=B_2/P_T\)
is exact. If \(B_2=0\), all weight is on the clean rows and
the ordinary Vandermonde gives all eight true Lobatto sites,
so \(m=10,\ P_T=P\). Otherwise \(m\in\{13,14,15\}\).
For the ordinary pooled deviation \(\delta\) from Lobatto,
\[
 \delta_r=\frac{\kappa L(r)^3 B_1(r)}{(P H_*)'(r)}
       \quad(r\in\mathrm{roots}(P H_*)).
\]
At head labels this follows from \(v=P/L\), \(q=L^2 q'\),
and the known clean weights at \(0,a,1\). The proposed
barycentric deviation kills powers through degree thirteen
because \(\deg L^3 B_1\le 5-|\mathcal P|=\deg(P H_*)-15\).
The difference between actual and proposed deviations is
then supported only at the five \(P\)-roots and is zero
by Vandermonde. The zero-\(B_2\) formula holds as well.

Let \(\Omega\) and \(\Lambda\) be the monic disjoint head
hulls strictly before and after \(i_a\), so \(H_*=\Omega\Lambda\).
Let \(j=\deg\Omega\). Put \(T=J[xP]\),
\(S=J_1[(1-x)P]\), \(H=L_6+L_7\).
The **same literal** \(A(C\Theta)\) and nonzero normalized
\(K_A(C\Theta)\) now give after multiplication by \(L^2\)
on head rows
\[
 N=L^2T+P U_4=\Omega A_*,\qquad
 M=L^2H+P U_5=\Omega C_*,
 \quad \deg N\le9,\quad\deg M\le10.
\]
The scalar component of the latter commutator is nonzero
by its literal first-pivot value. Both vanish on the
actual strict earlier prefix, so division by \(\Omega\)
is valid. At every \(P\)-root, \(\Omega,L,T\) are nonzero,
and \(C_*(r)=A_*(r)H(r)/T(r)\).

The true reflected read of the grade-six
\(b(1-C)\Theta\) is \(bS+qR_5\), \(\deg R_5\le5\),
by the same signed integration-by-parts proof as in the
[two-core cut](../dirk14-m4-rank-three-corefree-two-core-exclusion/README.md).
Its actual row is a nonzero multiple of \(e_{i_a}^{\top}A\),
so it is zero on all physical columns after \(i_a\).
For a late head row divide by actual \(q\), use \(v=P/L\)
and \(bv=qB_2\), and multiply by \(P_U\). It follows that
\[
  R_*=L B_1 S+P_U R_5=\Lambda B_*,\quad
  \deg R_*\le m-5,\quad \deg B_*\le j-5 .
\]
At a missing \(P\)-root, use \(\delta=-\beta\) and \(P_U=0\).
At a present \(P\)-root, the one clean row is after \(i_a\),
so \(R_5=-bS/q\); subtract its compensated contribution using
\(\delta=b-\beta\). Both give
\[
 R_*(r)=-\frac{\beta_r P'(r) H_*(r)S(r)}{\kappa L(r)^2}
         \qquad(r\in\mathrm{roots}(P)).
\]
The denominators are nonzero. In particular \(R_*\ne0\), so
\(j\ge5\). Combining with \(N(r)=L(r)^2 T(r)\) gives
the identical fixed quartic from the two-core proof:
\[
   \kappa A_* B_*=F_a,\quad
   F_a(r)=-\beta_r P'(r)S(r)T(r)\quad(r\in\mathrm{roots}(P)).
\]
Here the product has degree at most four, hence is
determined by the five values. For \(j\ge8\) the degrees
of \(A_*,C_*\) are at most \(1,2\), contradicting the
[fixed five-point rank](../dirk14-m4-rank-three-corefree-exactly-five-heads/README.md).
If \(j=7\), the degrees of \(A_*,B_*,C_*\) are at most
\(2,2,3\), exactly the already
[excluded quadratic factor](../dirk14-m4-rank-three-corefree-two-core-exclusion/README.md).
It remains to exclude \(j=5,6\).

## 2. A true degree-five chronological test excludes five earlier heads

For every scalar \(R\) of degree at most five and affine \(J_0\)
with \(R(0)=0\) and \(LR=J_0 P\) on the earlier heads, use
\[
   \Xi=R(c)-J_0(c)v-\alpha h
\]
of genuine grade five. The last term clears the separate
literal mask and does not alter the scalar model \(R\).
This input is zero on the entire prefix before \(i_a\)
(including a possible active zero), since all earlier
proper clean rows are absent and \(L\ne0\) on head support.
At the nonzero diagonal of \(i_a\), the pure grade-seven
\(K_A\Xi\) has zero value, so its literal first-pivot
formula forces \(R(a)=0\). The actual \(A\Xi,A(C\Xi)\)
are now also zero at \(i_a\), paying the exact clean reads
\(J R(a)=J[xR](a)=0\) through \(F_6,F_7\).

Suppose \(j=5\). When \(L=1\), first use
\(R=x(P-\Omega)\), \(J_0=x\), to force \(\Omega(a)=P(a)\).
Then \(R=\Omega-\Omega(0)P/P(0)\), \(J_0=-\Omega(0)/P(0)\),
forces \(\Omega(0)=P(0)\). The two paid choices \(P-\Omega\)
and \(x(P-\Omega)\) have a common \(x(x-a)\) factor, and
\(\deg(P-\Omega)\le4\). Their three concatenated primitive
moments imply \(P-\Omega=0\) by the positive \(x(a-x)\)
polynomial Gram on \([0,a]\), impossible because no head
label is a \(P\)-root.

For \(L=x-\rho\), first \(\Omega(0)\ne0\). Otherwise the
choice \(R=\Omega,J_0=0\) would force \(\Omega(a)=0\) as well.
Then \(0,a\ne\rho\) (no head at the pole), and the choice
\[
  R=(xP-\rho P(\rho)\Omega/\Omega(\rho))/L,\quad J_0=x
\]
has zero origin but \(R(a)\ne0\). Thus put
\(F=P-P(0)\Omega/\Omega(0)\). It is anchored and \(R=F,J_0=L\)
forces \(F(a)=0\); consequently \(\Omega(a)\ne0\).
If \(\rho\ne0,a\), take
\(R=(F-\chi x\Omega)/L\), \(J_0=1\), with
\(\chi=F(\rho)/[\rho\Omega(\rho)]\).
This polynomial is anchored, and its value at \(a\)
forces \(\chi=0\). Thus \(F/L\) is a polynomial
vanishing at \(0,a\).
If \(\rho=0\), use \(R=(F-\chi x\Omega)/x\) with
\(\chi=F'(0)/\Omega(0)\), again anchored and \(J_0=1\).
The \(a\)-read forces \(\chi=0\), so \(F/L\) vanishes at
both \(0,a\). If \(\rho=a\), use \(R=F/(x-a),J_0=1\)
directly; it is anchored and the \(a\)-read gives its second
zero. In each case \(F/L\) has degree at most four, and
it and \(xF/L\) satisfy the real tests with \(J_0=1,x\).
The same three \(x(a-x)\)-Gram moments force \(F/L=0\).
This would make \(P\) a nonzero multiple of \(\Omega\),
contrary to the head labels. Thus \(j=6\) is the only
remaining possibility.

## 3. Six earlier heads force one more fixed primitive determinant

Now the fixed quartic product has \(\deg A_*\le3,\ \deg B_*\le1\).
Its known degree four implies \(B_*=\beta_*(x-u)\),
\(\beta_*\ne0,\ F_a(u)=0\). For its five \(P\)-roots \(r\)
the values \(F_a(r)\ne0\) are fixed. Define \(K_u\) of
degree at most four by
\[
 K_u(r)=\frac{(r-u)T(r)}{F_a(r)},\quad r\in\mathrm{roots}(P).
\]
Its coefficients are affine in \(u\), its five listed
values nonzero. The identity \(N(r)=L(r)^2 T(r)\)
gives, for some affine \(B\) and \(\mu=\kappa\beta_*\ne0\),
\[
       \Omega=\mu L^2K_u+P B .
\]
Indeed the difference is zero at all five \(P\)-roots,
and has degree at most six. Put
\[
 R=L K_u-L(0)K_u(0)P/P(0).
\]
This has degree at most five and is anchored. The
hull identity shows that \(L R/P\) on the six earlier
heads agrees with an affine polynomial
(\(-B/\mu-L(0)K_u(0)L/P(0)\)).
Thus the actual grade-five input \(\Xi\) just proved
available forces \(R(a)=0\).
Write
\[
  Z_u=K_u-K_u(0)P/P(0),\qquad
  \zeta(u)=Z_u(a),\qquad \eta(u)=a K_u(a).
\]
The exact resultant of \(F_a\) and the linear \(\zeta\)
is nonzero. Therefore no constant \(L\ne0\) can give
\(R(a)=0\); for affine \(L\) that relation forces a
nonzero scaling to \(L=\zeta x-\eta\). Scale \(R,\Xi\)
by the same factor. Their new model is
\(R_u=\zeta x K_u-\eta Z_u\).

Now use the **entire true advance** \(A\Xi\), not just
its read at \(a\). It is zero on the strict earlier
prefix and has model \(J R_u\), with pure error
in \(F_6=U_f+w P_3\). On all six earlier head rows,
multiplication by \(L^2\) yields the polynomial
\(L^2 J R_u+P R_3\) of degree at most eight, so
it is \(\Omega\) times a polynomial of degree at most two.
Evaluating at each \(P\)-root and using the hull identity
shows that \(J R_u(r)/K_u(r)\) agrees with a polynomial of
degree at most two on all five fixed \(r\)'s.
Its highest interpolation coefficient must be zero:
\[
   \sum_r \frac{J R_u(r)}{K_u(r)P'(r)} =0. \tag{*}
\]
For parameter \(u\) on \(F_a=0\), use
\[
    G_r(u)=\frac{F_a(u)-F_a(r)}{u-r}.
\]
Since \(F_a(r)\ne0\), the inverse of \(K_u(r)\) at a
candidate is \(G_r(u)/T(r)\). Thus the left side of
\((*)\) is represented by the remainder modulo \(F_a\) of
\[
        \sum_r \frac{G_r(u)\,J R_u(r)}{T(r)P'(r)} .
\]
This remainder has degree at most three. It attains
degree three and has nonzero resultant with \(F_a\)
at both split places for all six choices of \(a\).
This contradiction excludes six earlier labels, and
completes both no-pole cases.

## Exact reproduction

The standard-library replay recomputes the true
Lobatto masses from their scalar cardinals, the quartic
\(F_a\), all denominators and degree guards, the linear
\(\zeta\) resultant, and the remainder resultant.
Products over the six choices of \(a\), in that order, are
\((5,1137)\) modulo 1237 and \((283,1126)\) modulo 1361.
The leading coefficient 429 and the primitive integer
denominators through eight are units there, and all six
\(D\)-roots stay distinct; the scalar \(F_a\), its leading
coefficient, and the evaluated contacts are exact.
No unknown \(u,\rho\), stage clock, or physical coefficient
was reduced to establish the characteristic-zero result.
All unknowns were eliminated in fixed-degree resultants
over the fixed \(D\) splitting field.

    python3 -B replay.py
    lean -j1 NoPoleScalar.lean
    sha256sum -c SHA256SUMS

Stock Lean checks the compensated head read and the
parameter reciprocal identity, not the whole RK argument.
