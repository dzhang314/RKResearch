# One anchored determinant for the all-distinct strict SDIRK7 mixed chart

This is a shorter exact exclusion on the guarded degree-30 mixed projection,
and a kernel-checked reusable scalar join. It replaces the synthetic
eight-node \(s=2\) construction and the three divided exterior polynomials
of the [earlier mathematical proof](../strict-sdirk7-eight-real-one-zero-tap/README.md)
by four **fixed** physical labels and one \(3\times3\) rear-sample determinant.
The proof applies over characteristic-zero fields, including the reals.
It keeps the visibility guard, actual distinctness of all eight clocks,
and the nonexceptional arithmetic stride. It does not treat the strides
\(1,2\), and no reverse tableau is assumed to have order.

## 1. Actual inputs and the quadrature numerator

Use ordinary order through seven for the original strict eight-stage
tableau, scaled by its nonzero common diagonal, and a visible weighted
quadratic seed. Take \(z=\gamma^{-1}\). Put the Z bank on the left
and the A bank on the right in the **scalar** coordinates. This is the
original orientation for Z/A. For A/Z only reindex the scalar samples
and replace \(X\) by \(z-X\); uniform moments are preserved by this
substitution, and the A-side fourth read is the original **forward** one.
The two middle clocks are \(a=zL/T,\ c=zM/T\) in this canonical orientation.
The [native mixed spacing theorem](../strict-sdirk7-native-mixed-minor/README.md)
gives \(F_{30}(z)=0\), \(v=N(z)/\Delta(z)\) when \(v\ne1,2\), with proven
\(\Delta(z)\ne0\). The center pivot \(T\) and the fixed-clock differences
are earned at the end by a finite-algebra argument. The six fixed clocks
are \(1,a,c,r_0,r_1,r_2\), with \(r_i=z-1-(2-i)v\).

The other two literal clocks are \(x=1+u,\ y=3-u\); set \(s=xy\),
\(t=s-2\), and \(P_2(X)=X^2-4X+2\). Their monic product is
\(P_s(X)=P_2(X)+t\). Normalize the true quadratic seed \(g\) at the
canonical first site to \(1\); this is possible by visibility and the
terminal seed relation in the reflected orientation. The actual Z phase
gives \(g(x)=g(y)=t=\kappa(u)\ne0\). The \(g\) values are physical, not
inferred from evaluations at roots of \(P_2\). Let \(\sigma\ne0\) be the
normalized seed at the arithmetic endpoint.

Write \(F_5(X)=\prod_{w\in\{a,c,r_0,r_1,r_2\}}(X-w)\),
\(F_6=(X-1)F_5\), and \(D_s=F_6P_s\). Set
\(\mathcal I_z(X^j)=z^j/(j+1)\). The physical nodes in this chart are
pairwise distinct. Define
\[
 W_q(s)=\mathcal I_z\!\left[D_s/(X-q)\right]
\]
at every literal site \(q\). That degree-seven monic cardinal has all other
sites as roots. The true quadrature pays degree six, so subtraction of
\(X^7\) gives the common free moment
\[
 b_q D_s'(q)=W_q(s)+\lambda,\qquad
 \lambda=\sum_i b_i x_i^7-\mathcal I_z(X^7).
\]
The five paid seed-zero moments of \(b_i g_i\) give a unique quadratic
numerator \(p\) with
\[
 p(q)=b_q g_q D_s'(q).
\]
Indeed the vectors \(f(q)/D_s'(q)\) for \(\deg f\le2\) form a
three-dimensional subspace of the nullspace of the degree-\(0,\ldots,4\)
Vandermonde: the top Lagrange coefficient of \(X^j f\) is zero for
\(j\le4\). The whole nullspace has dimension three.

For a **fixed** site \(q\), let \(V_q=\mathcal I_z[F_6/(X-q)]\).
Then \(W_q(s)=W_q(2)+tV_q\). Define
\[
 \lambda_0=-W_1(2),\quad \eta=(\lambda-\lambda_0)/t,\quad
 A_q=W_q(2)-W_1(2),\quad B=V_1=\mathcal I_z(F_5),\quad d=\mathcal I_z(F_6).
\]
These definitions use \(t\ne0\) only. They do not introduce a synthetic
tableau at \(s=2\). Put \(e=\mathcal I_z[(X-4)F_6]\). For a variable site
\(q=x,y\) its companion is \(4-q\), so \(W_q(s)=e+dq\).
Since \(P_2=(X-1)(X-3)-1\), \(W_1(2)=e+d-B\).
The true first three seed reads are therefore
\[
 p(1)=t(B+\eta),\qquad
 p(q)=t[B+d(q-1)+t\eta]\quad(q=x,y).
\]
The three distinct head sites determine \(p\) exactly:
\[
 p(X)=t f_\eta(X),\qquad
 f_\eta(X)=B+d(X-1)-\eta P_2(X).                                  \tag{1}
\]
Here \(P_2(1)=-1\) and \(P_2(x)=P_2(y)=-t\). This eliminates the apparent
quadratic/cubic dependence on \(s\) directly. There is no division by \(s-3\).

## 2. Four fixed sites pay the constant term of the true fourth read

Use the actual quadratic A profile
\[
 K(Y)=v^2(v-1)-v(v-2)(2v-1)Y
       +(v-2)(v-1)^2Y^2/2,\quad
 G(Y)=(J-I)K(Y),\quad k(X)=K(z-X)/K(1),
\]
where \(JY^j=Y^{j+1}/(j+1)\). Here \(K(1)\) and
\(\kappa(v)=1+2v-v^2\) are nonzero as checked below. The arithmetic
seed reads are \(g(r_i)=\sigma k(r_i)\). Let \(\ell(Y)\) be affine with
\(\ell(1)=-G(1)\) and
\(\ell(1+v)=-G(1+v)/\kappa(v)\). Write \(E(X)=\ell(z-X)\) and
\(J_0(X)=G(z-X)\). At the three rear sites,
\[
 J_0(r_i)+E(r_i)k(r_i)=0 .
\]
At the first two reflected clocks this is by definition and
\(K(1+v)=\kappa(v)K(1)\); at the last it is the exact polynomial identity
\(K(1)\kappa(v)G(1+2v)+[\kappa(v)G(1)-2G(1+v)]K(1+2v)=0\).
The companion checks both identities before reduction.

Write \(E_c=E(c),\,G_c=J_0(c)\) and let \(\mathcal L_c\) be evaluation at
\(c\) of quadratic interpolation through the three rear sites. The
**original paid fourth read** gives
\[
 E_c\,p(c)+\sigma\,G_c[W_c(s)+\lambda]=0.                            \tag{2}
\]
For Z/A this is the actual fourth adjoint cut in the
[one-zero-tap proof](../strict-sdirk7-eight-real-one-zero-tap/README.md#1-fixed-spectral-data-and-one-true-rear-fourth-read).
Advance the actual grade-two row clearing the last three slots by the
strict part. Its difference from the model \(bG(z-C)\) annihilates
\(E_3\) by total word grade six. The actual span of \(b\odot g\) and its
clock multiple determines the affine coefficient from the physical last
two slots. The advanced row vanishes at the actual adjacent middle slot.
For A/Z use the original forward strict-part fourth cut, the actual
\(F_3=\langle g,Cg\rangle\), and the first two actual values to identify
the same affine coefficient. Its cleared fourth slot is the canonical
center \(c\). Equation (2) is the weighted equation, multiplied by the
true nodal derivative; the fourth-read \(\ell\) and the center weight
are never divided out. Only this paid equation is used.

To prove the constant part of (2), let \(h(X)=(X-a)P_2(X)\), and
\(Q_4=\{c,r_0,r_1,r_2\}\) with nodal polynomial \(\Pi\). There is a
four-site Lagrange rule for the linear functional
\(\Psi(f)=\mathcal I_z[h f]\) through degree three:
\[
 \omega_q=\frac{\mathcal I_z[h\Pi/(X-q)]}{\Pi'(q)} .
\]
All integration degrees here are at most six. It uses only the actual
four fixed labels. The actual crossing words, one clock times one advance
and two clocks, give
\[
 \Psi(J_0)=0,\qquad \Psi((X-c)\,k)=0.                                \tag{3}
\]
In the canonical scalar orientation these are the paid contacts using
\(P_2=2H\) for \(H=1-2X+X^2/2\); the factors \(2,K(1)\) are nonzero.
Equation (3) can also be evaluated directly on the four quadrature sites.
The rear phase identity and affinity \(E(r_i)=E_c+m(r_i-c)\) give
\[
 \omega_c G_c=E_c\sum_i \omega_{r_i}k(r_i),\quad
 E_c\sum_i(r_i-1)\omega_{r_i}k(r_i)=(c-1)\omega_c G_c .
\]
The second equality uses the **same** second moment of (3) to remove
the additional \(r_i-1\) factors.

Since \(D_{s=2}=(X-1)h\Pi\), the difference of its two monic cardinal
numerators gives, for \(q\in Q_4\),
\[
 A_q=(q-1)\Pi'(q)\omega_q.
\]
Put \(U_i=k(r_i)A_{r_i}\). The literal three-site Lagrange formula with
\(R(X)=\prod_i(X-r_i)\) gives
\[
 \mathcal L_c(U)=-R(c)\sum_i(r_i-1)\omega_{r_i}k(r_i),\qquad
 A_c=(c-1)R(c)\omega_c .
\]
Consequently \(E_c\mathcal L_c(U)+G_c A_c=0\). No test of the roots of
\(P_2\), separation from those roots, or synthetic zero-weight method
enters this constant identity.

## 3. One finite determinant, independent of the head clock parameter

Write \(S_\eta(i)=k(r_i)(V_{r_i}+\eta)\). The actual rear values are
\[
 p(r_i)=\sigma[U_i+tS_\eta(i)] .
\]
Equation (2), exact quadratic interpolation, and the earned constant
identity now give \(t\sigma(\alpha\eta+\beta)=0\), where
\[
 \alpha=E_c\mathcal L_c((k(r_i))_i)+G_c,\qquad
 \beta=E_c\mathcal L_c((k(r_i)V_{r_i})_i)+G_c V_c .
\]
On the actual chart \(t\sigma\ne0\), and the residue check earns
\(\alpha\ne0\). Hence \(\eta=-\beta/\alpha\), determined by \(z\) alone.
By (1) the three **literal rear** rows satisfy a linear relation among
the following three vectors:
\[
 \det\big[\, U,\ S_{-\beta/\alpha},\
                (f_{-\beta/\alpha}(r_i))_i\,\big]=0.
\]
In fact \(t f_\eta(r_i)=\sigma[U_i+tS_\eta(i)]\), so only \(t\ne0\) is
needed for this determinant step. The exact checked nonzero determinant
contradicts the necessary relation. It is never formed from numerical
equivalence of overlapping root boxes.

## 4. Arithmetic lift and verification scope

`check-anchored-distinct.py` computes in the single horizon quotient
using the actual spacing \(v=N/\Delta\). It reads the parent
`strict-sdirk7-native-mixed-projection` directory (optional first
argument), and the second argument selects 13 or 23 (default). The degree
30 is preserved at both primes. The residue factor degrees are
\(6,12,12\) at 13 and \(30\) at 23. At either prime the program checks
both original cubics after exact decoding, fixed site and denominator
guards (including \(T,v,\kappa(v),K(1),\alpha\)), the two paid shifted
moments, the anchored zero, and that the one determinant is a unit in
every residue factor. No denominator at a synthetic head site is tested
or used. All reductions and gcd tests in the replay are exact.

The lift is the same finite-free criterion as in the prior packet:
normalize the monic horizon polynomial over \(\mathbb Z_{(p)}\), using
that its leading coefficient \(11\) is a unit. A unit residue of an
element of this finite-free quotient has unit multiplication determinant,
so it is a unit before reducing. Apply this successively to every guarded
denominator and to the final determinant. Any characteristic-zero
evaluation at the true \(z\) carries these units to nonzero values;
there is no assumption of good reduction for the candidate itself.

`SDIRKSevenAnchoredRearSamples.lean` proves the four-site paid moment
cancellation, exact front and rear quadratic interpolations, and
`no_anchored_distinct_quadratic`, the complete scalar exclusion from the
literal bank/weighted fourth-read data and the displayed finite
determinant guard. `SDIRKSevenLiteralCardinals.lean` independently proves
the actual cardinal representation from seven power moments, the quadratic
numerator from five zero moments on distinct sites, its three-coefficient
form, and the linear-functional Lagrange bridge for the four-site pushed
moments. The two Lean modules can be compiled in either order.

The specialized `HasOrder` power/seed and bank/profile bindings into these
generic interfaces, the true fourth-read identification, and the finite
algebra specialization are given here as mathematical arguments, not a new
unconditional native `HasOrder` theorem. The previously native spacing
result is a dependency for the actual interpretation. Build either module
with `lean -j1 -M3500 -o "$OUT/Module.olean" Module.lean`, the same pinned
Lean 4.36.0 and Mathlib as the spacing packet, and the pinned package
libraries on `LEAN_PATH`. No stock-version portability claim. Run
`python3 -B check-anchored-distinct.py` with Python 3 and SymPy from this
directory beside the parent packet.
