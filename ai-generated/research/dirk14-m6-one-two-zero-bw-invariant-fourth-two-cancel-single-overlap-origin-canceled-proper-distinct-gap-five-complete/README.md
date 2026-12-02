# Real DIRK14 M6 (1,2): five exterior contacts fail at the earlier mismatched head, for either diagonal

**Exact scope.** Original real ordinary order-14 DIRK on 19 physical
stages, full \(E_{11}\), true M6 gain \(E_7\to E_8\), actual
\((k,z)=(1,2)\), zero numerical \(bw\) pools and \(F_4=U_f\).
Assume \(J_*=\gcd(G,S)\) has roots \(0,a\) with \(a\) proper,
and \(a\) is the sole shared head \(\gcd(G,K)=x-a\).
The actual reverse-core clock is \(\theta\ne a\).
The physical unmasked \(a\)-head \(h_a\) precedes its distinct
clean ordinary row, with \(\Delta_a=f(a)+u(a)w_{h_a}\ne0\) for
\(f=G/J_*,u=S/J_*\). We exclude exactly five earlier exterior
contacts, with the physical prefix definition of the
[high-contact theorem](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-single-overlap-origin-canceled-proper-distinct-gap-high-contacts/README.md).
Both diagonals and \(u(a)=0\) are covered. Thus in this
distinct-clock mismatch there are at most four such contacts.
Lower counts, \(\theta=a\), higher overlap and the unrestricted
stage bound are separate.

## 1. All six relations come from actual grade-six inputs

Use the source and true local matching of the high-contact theorem
§§1–2. Scale \(f,u\) together so \(f\) is monic on the five other
fixed proper nodes \(R\). Set \(Ip(x)=\int_0^x p(t)\,dt\),
\(T=I[xf]\); \(\Omega\) is the simple monic hull of five
physically selected exterior labels, so \(\Omega(a)\ne0\).
The genuine grade-six \(R_6=C(f(c)+u(c)w)+g\), \(g\in U_f\),
has first support at \(h_a\), with value \(a\Delta_a\).
Its advance has scalar \(T\) and genuine \(U_f+wP_3\)
error. Its strict prefix zeros give the equation
\[
 uT-fU_3=\Omega A_*,\quad A_*\in P_3,\qquad
 \Omega(t)A_*(t)=u(t)T(t)\ne0\quad(t\in R).
\]
For \(v=0,1,2\) choose \(p_v\in P_6\) with anchors
\(p_v(0)=p_v(a)=0\), samples \(p_v(t)=T(t)t^v/A_*(t)\)
on \(R\), and \(Q_v=(u p_v-\Omega x^v)/f\in P_2\).
Division is exact polynomial division by monic \(f\), not
by \(u\). After genuine \(U_f\) compensation, the true
\(E_6\) input \(p_v+wQ_v+g_v\) vanishes on its entire
strict earlier physical prefix. Its advance has scalar
\(Ip_v\) and genuine \(U_f+wP_3\) error, with weighted
numerator divisible by \(\Omega\). The quotient
\(\Pi_v\in P_3\) has fixed samples \(A_*(t)Ip_v(t)/T(t)\)
at \(t\in R\). This is a true degree-three cap, not
an assumed \(F_5\) line or an \(E_8\) condition.

On the literal earlier head \(h_a\), the \(U_f\)
contribution is zero, and an input with scalar \(p\),
head \(wQ\), and weighted numerator \(Z=up-fQ\) reads
\[
 p(a)+w_{h_a}Q(a)=
   \frac{\Delta_a}{f(a)}p(a)-\frac{w_{h_a}}{f(a)}Z(a).
\]
As every input is literally zero before \(h_a\), the
actual row \(A\) there multiplies by its physical
diagonal \(\delta=A_{h_a,h_a}\). Put
\(\chi=\Delta_a/(w_{h_a}\Omega(a))\ne0\) and \(\eta=a f(a)\ne0\).
Using \(p_v(a)=0,\ Z_v(a)=\Omega(a)a^v\) and
\(R_6(h_a)=a\Delta_a\), the undivided equations are
\[
 \Pi_v(a)=\chi I p_v(a)+\delta a^v,\qquad
 A_*(a)=\chi[T(a)-\eta\delta].
\]
No division by the diagonal or \(u(a)\) is made; no physical
clean-pivot transfer or reverse shift is used.

Let \(z=(z_0,\ldots,z_3)\) be the coefficients of \(A_*\),
\(L_t(z)=A_*(t)\) at the fixed nodes \(R\), \(J_s=\prod_{t\ne s}L_t\),
and \(D_5=\prod_{t\in R}L_t\). Clear \(D_5(z)\ne0\) in
the input, giving \(\widehat p_v\) with values
\(T(t)t^v J_t(z)\) and the same zero anchors. From the
five-point interpolation of \(L_t I\widehat p_v(t)/T(t)\)
on \(R\), define \(G_v\) as the coefficient of \(x^4\),
\(E_v\) as the value at \(a\), and \(X_v=I\widehat p_v(a)\).
Then \(G_v,E_v\) have homogeneous \(z\)-degree five,
and \(X_v\) has degree four. All six necessary gates are
\[
\begin{aligned}
 G_v&=0 &&(v=0,1,2),\\
 B_v=E_{v+1}-aE_v-\chi(X_{v+1}-aX_v)&=0 &&(v=0,1),\\
 Q=\eta\chi(E_0-\chi X_0)+(A_*(a)-T(a)\chi)D_5&=0 .
\end{aligned}
\]
Indeed \(E_v-\chi X_v=\delta a^vD_5\), and combining
the \(v=0\) equation with the calibration gives \(Q\).
There are five homogeneous quintics and a sextic in
\(z,\chi\); each coefficient is fixed by \(a,R,T\) and
the two fixed interpolation problems.

## 2. The 25-dimensional restriction to five planes

Let \(V\) be the degree-eight homogeneous part of
\((J_s:s\in R)\) in \(\mathbb R[z,\chi]\).
The five slots \(J_sP_4^{\rm hom}\) have dimension 350.
The exact kernel consists of tuples \(r_s=L_s h_s\),
\(\sum_s h_s=0\): reduce modulo each distinct \(L_s\),
then divide the common product. Equivalently use the
140 degree-three monomial multiples of the four
differences \(L_s e_s-L_{s_0}e_{s_0}\). Thus \(\dim V=210\).
All degree-eight gate multiples belong to \(V\).

The expansions
\[
 G_v=\sum_s s^v g_s J_s,\qquad E_v=\sum_s s^v e_s J_s,\qquad
 X_v=\sum_s s^v x_s J_s
\]
have fixed linear forms \(g_s,e_s\) and fixed scalars \(x_s\),
by linearity in each interpolation sample. On the linear
plane \(P_s\) cut out by
\[
 L_s=0,\qquad g_s=0,\qquad e_s-\chi x_s=0,
\]
only \(J_s\) can survive and \(D_5=0\); all six gates vanish.
The fixed replay checks rank three for these equations,
rank four after adding any \(L_t\) with \(t\ne s\),
and \(x_s\ne0\). Consequently each \(P_s\) is two-
dimensional, \(J_s|_{P_s}\) is a nonzero polynomial,
and its projection to \(z\) is injective (the third
equation expresses \(\chi\) through \(z\)).
The plane restriction map on \(V\) is onto the direct
sum of the five \(J_s|_{P_s}P_4^{\rm hom}(P_s)\), of
total dimension 25. Indeed the four \(z\) coordinates
span the dual of \(P_s\), so \(J_s\) times quartics in
**only \(z\)** gives arbitrary data on \(P_s\) and zero
on all other planes. Multiplication by the nonzero
\(J_s|_{P_s}\) in its polynomial ring is injective.
Thus these plane data can be prescribed using terms
of \(z\)-degree eight alone.

## 3. Independent low-degree tests and characteristic-zero membership

For any element of \(V\), put \(\chi=1\) and keep only
its terms of \(z\)-degrees four and five. This surjects
onto the corresponding two homogeneous star spaces:
dimension 5 in degree four and \(20-4=16\) in degree
five, for a total of 21 (lift by powers \(\chi^4,\chi^3\)).
The genuine gate span after projection has dimension
at most 18:
- The three \(G_v\) have only \(z\)-degree five, so
  only constant multiplier terms matter, contributing at most 3.
- The two \(B_v\) have \(z\)-degrees four and five,
  so constants and four linear multiplier coefficients
  matter, contributing at most \(2(1+4)=10\).
- The sextic \(Q\) has \(z\)-degrees four through six,
  so contributes at most \(1+4=5\).
The quotient of this projection by the projected gate
span therefore has dimension at least three.
The joint map to the quotient and to the plane data
is surjective: prescribe the jet quotient first,
then adjust all plane values by the pure \(z\)-degree
eight vectors just constructed; they have zero jet.
This proves independent constraints of aggregate
rank at least \(25+3=28\) **in characteristic zero**.

The fixed-coefficient replay certifies rank at least
182 for the true degree-eight gate span. The span lies
in the just-proved kernel on a 210-dimensional space,
hence is exactly that kernel. Each \(D_5 z_i\chi^2\)
belongs to \(V\), vanishes on every plane, and has only
\(z\)-degree six, so is in this span. For a tableau every
gate is zero but \(D_5(z)\ne0,\chi\ne0\), and some
\(z_i\ne0\), a contradiction. No coordinate of the actual
candidate was normalized, and lower degrees of \(A_*\)
remain covered. The specialization \(\chi=1\) is
only a linear projection in the homogeneous proof.

## 4. Replay and guard lift

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~

Standard checks rank 322 of 350 in represented slots
with exact kernel differences and FLINT elimination.
Direct independently expands the scalar input from
rational Vandermonde, integrates coefficients literally
and checks rank 182 on expanded degree-eight polynomials
using sparse stdlib elimination. Both check all plane
guards for all six fixed \(a\)-assignments at the four
complete split primes 1237, 1361, 202751 and 202987.
The fixed \(D\) hull has leading coefficient 429;
root and anchor differences, primitive denominators,
\(T\) evaluations, \(\eta\), and each \(x_s\) stay units.
The nonzero fixed minors lift at places above the
complete primes for the original real root assignments.
The rank upper bound came from exact plane and jet
restrictions; no reduction of a tableau, unknown
cofactor, or physical diagonal is used. No Lean.
