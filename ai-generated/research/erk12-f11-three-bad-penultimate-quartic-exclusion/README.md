# A retained penultimate bad site would require the entire old Jacobi quartic

Use the same five-evaluation, three-bad, two-mode 11+8 attachment as in
the [interior closure](../erk12-f11-three-bad-retained-live-closure),
with distinct individually live raw rows. Now the retained bad clock z
is the physical **penultimate** raw stage. The last raw stage is off
the old sites. For any such dense-six head, either the penultimate raw
row is a literal duplicate of the old z row, or order twelve forces the
four nonzero old evaluation clocks to be exactly the roots of the monic
quartic orthogonal for \(X(1-X)\) on \([0,1]\). For the actual
[moving eleven-row opening](../erk12-f11-movable-three-bad-two-mode-head),
none of the 24 assignments of these four clocks is possible. Thus this
whole penultimate chart with a genuinely retained stage is excluded.
In particular the distinct y,z roots of the Jacobi quintic from the
interior construction cannot occur here, regardless of the old opening.

## 1. Remove only the last two coordinates from the linear algebra

The cost-one argument of the interior closure still makes the last
clock 1. If the off-site numerator of \(d_1=\lambda TB-\lambda T^2/2\)
is nonzero, it is proportional to \(X-1\), and the entire interior
proof applies: the original penultimate-off-site assumption there was
only used to prove this numerator was nonzero.

Otherwise \(d_1\) is supported at z and
\(d_{1,z}=-\lambda_z(1-z)^2/2\ne0\). Its original zero-mark equations
give \(U_z=-\mu_z\). Its ordinary identities give \(Z_{t,z}=0\) for
every input of size at most ten. Here Z is the actual raw profile minus
the old polynomial evaluated at the raw clocks. Write \(S_n\) for the
cumulative span of these actual input vectors through size n restricted
to the **six raw stages earlier than z**. Let B_z be the six actual
raw-to-raw coefficients in the z row. If this row is zero then the
attachment at z is \(I_zD_{11}-\mu_z q=A_{F,z}\), a literal duplicate.
Otherwise its row \(B_z\ne0\) annihilates \(S_9\): on extension
\(Z_{[t],z}=B_z Z_t\), as the old and raw z primitive corrections
cancel exactly. We have not removed the physical stage from the tableau.

We claim \(\dim S_7\ge3\). The two safe inputs \(K,XK\) are already
independent on the six off-site clocks. If they span \(S_7\), then
for each of the two independent bad-mode inputs the actual actuator
on these clocks equals a polynomial of degree at most six taking the
values \(-\mu_s\) at all three bad sites and zero at 0,y. Indeed
subtract its degree-four old cardinal lift from the linear combination
of \(K,XK\). Write that polynomial as \(K_2 R\), \(\deg R\le4\),
where \(K_2=X(X-y)\). Denote by N6 the polynomial of the six clocks.
On the **seven** off-site raw nodes (including terminal 1), the pure
actuator numerator P is cubic, with
\[
 P(s)=-W_s\mu_s L'(s) N(s),\quad N=(X-1)N_6,\quad
 L=(X-a)(X-b)(X-z),\quad K=K_2L ,
\]
for each bad s. This follows from the six pure moments and \(U_z=-\mu_z\);
\(W_z=b_z+\lambda_z\) is the scalar pooled mass, without any assumption
that it is nonzero. On the six earlier nodes \(P=G R\), with G their
scalar cardinal numerators. Consequently
\[
 P(Y)=\int K(X)(X-1)
       \frac{R(Y)N_6(X)-R(X)N_6(Y)}{X-Y}\,dX .
\]
Both sides have degree at most five and agree at six sites. The two
highest coefficients give \(R\perp K(1-X)P_1\). At all three bad s,
the stipulated value \(R(s)=-\mu_s/K_2(s)\) and the scalar cardinal
weight give \(R\perp K(1-X)/(X-s)\), including a zero old mass.
These five tests are \(R\perp K_2(1-X)P_4\). Thus \((X-y)R\)
has degree at most five and is orthogonal to \(P_4\) for \(X(1-X)\).
It is proportional to the monic \(J_5\). This cannot hold for two
independent modes, since their values at a and b are independent.

Adding one root leaf shows \(C S_n\subseteq S_{n+1}\) for \(n\ge7\):
the difference of the two old decodings is a polynomial in \(KP_1\).
The safe vector K has all six entries nonzero, so a proper \(S_n\)
cannot be invariant under diagonal multiplication by the six distinct
clocks. Hence \(S_7,S_8,S_9\) have dimensions at least 3,4,5. Since
\(B_z\ne0\) kills \(S_9\), they are exactly 3,4,5. The safe tests
\(B_z E(KP_3)=0\) give
\[
      (B_z)_i=g(c_i)/[K(c_i)N'_6(c_i)],\qquad \deg g\le1.
\]
Thus at most one entry of \(B_z\) vanishes. Its first two successive
clock multiples are independent where required, and the annihilators
of \(S_7,S_8,S_9\) are exactly \(B_z P_2(C),B_z P_1(C),B_z P_0(C)\).

## 2. The quartic is forced before choosing a moving opening

On the six earlier stages, \(\lambda TB-\lambda T^2/2\) vanishes.
Subtract the actual penultimate row from this identity; the terminal
has T=0. The effective first noncanonical covector is a nonzero
constant times \(B_z\). For \(\lambda T^2 B-\lambda T^3/3\),
the remaining discrepancy on removing the last two rows is a **constant**
multiple of \(B_z\): its eligible inputs are \(S_9\), their z
entry is zero and its terminal coefficient is zero. Likewise
\(\lambda T^3 B-\lambda T^4/4\) has an affine discrepancy times \(B_z\).
Further \(B_zB_{\rm six}\) kills \(S_8\) and \(B_zTB_{\rm six}\)
kills \(S_7\). For these statements apply the genuine unary extension
as in the interior proof: the correction to \(B_{\rm six}Z_t\)
is an old polynomial of degree at most six plus its actuator read.
This belongs to \(S_7\), by the safe \(KP_1\) inputs and the two
rank-two original size-six mode reads. \(B_zT\) already kills \(S_8\).

After conjugating by the six actual weights and scaling their last
nonzero T to 1, these are the five equations of the
[four-stage rigidity theorem](../erk12-f12-live-four-slot-reverse-rigidity),
with \(e_i\) proportional to \((B_z)_i/\lambda_i\). The zero-entry
extension is proved in the [interior closure](../erk12-f11-three-bad-retained-live-closure).
Here the affine multiplier in \(t^2M=t^3/3+e A(t)\) is a constant.
The quadratic alternative \(e=-t^2/2\) is impossible: in the
second-last column its only downstream tap is zero by \(tM\), whereas
\(t^2M\) in the last two columns requires the constant A to equal
\(2t/3\) at two distinct nonzero t. Hence \(e=-t/2\).

The six physical scalar numerators \(G_i=\lambda_iK(c_i)
(c_i-1)N_6'(c_i)\) are therefore proportional to the affine g there.
For every polynomial F of degree at most three, the six-site barycentric
identity gives
\[
 \int K(X)(X-1)F(X)\,dX=\sum_i G_i F(c_i)/N_6'(c_i)=0 .
\]
The integral equality is genuine degree-eleven scalar quadrature;
the other six potential sites give zero. Thus the monic polynomial
\((X-y)(X-a)(X-b)(X-z)\) is orthogonal to degree at most three
for the positive weight \(X(1-X)\), proving it must be \(J_4\).

## 3. No labeling of these four clocks gives the physical moving head

In that opening the original nonzero evaluation clocks are
\(\rho,\rho\sigma(\theta),\rho x,\rho Y\). For every assignment of the
quartic's four roots to these positions, the necessary equations are
\[
 \sigma(\theta)=s/\rho,\qquad
 (I_{Y} h_B)h_A(x)-(I_{Y}h_A)h_B(x)=0 .
\]
Here x,Y are the assigned third and fourth roots divided by the first;
the second equation is the truthful last old primitive on the actual
two-dimensional discrepancy space, not an independent-free clock
model. Import the original rational \(h_A,h_B,\sigma\) and clear each
mode's common denominator before specialization. The first numerator
has degree seven. Both primes 59 and 227 split the exact quartic into
four distinct nonzero simple roots. On all 24 ordered assignments at
each prime the first numerator retains degree seven and its gcd with
the second numerator is 1. Thus the characteristic-zero resultant is
nonzero on every assignment: for any chosen embedding at a split good
prime, the four roots reduce to one of the tested permutations; a
common characteristic-zero root would force zero resultant on reduction.
Degree preservation for the first numerator also rules out a spurious
conclusion from a lost common root at infinity. This is an exact
arithmetic exclusion, not a numerical search over real parameters.
It concerns the specified projected opening and its nonsingular
denominators; the quartic necessity above applies more broadly.

Use Python 3, SymPy and python-flint; RK_RESEARCH_DIR identifies the
repository's research directory. No stage-count bound or Lean
formalization is claimed.

    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log
