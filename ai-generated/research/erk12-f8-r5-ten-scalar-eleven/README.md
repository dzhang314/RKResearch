# Exact ordinary order eleven on the resonant 20-row F8/R5 ten-site splice

This is a new **exact ordinary order-eleven** real construction in
the resonant \(F_8/R_5\) architecture, not an improvement to the
known [21-stage ordinary order-twelve upper](../erk12-twenty-one-real/README.md).
It uses the literal scalar-midpoint refund, with 28 strict
raw rows and 20 distinct strict physical rows. The two grade-five
square families, with and without a leaf, are also paid. The two
separate crossed size-twelve reads from the
[earlier order-ten fixture](../erk12-f8-r5-ten-scalar-cross/README.md)
are **not** paid on this mesh. Neither is ordinary twelve.

An independent outward physical recurrence evaluates all 7,813
original rooted conditions through twelve. The exact algebraic
proof below covers all 3,047 ordinary conditions through eleven.
The recurrence separates 1,978 size-twelve defects at the checked
precision. The first is index 41 with normalized defect between
\(0.00000401089\) and \(0.00000401090\):

    [[][][][][][[[][[][]]]]]

The absolute-sum amplification \(\tau!\sum_i |b_i\Phi_\tau(i)|\)
in the actual size-eleven pass is bounded by \(1.4\cdot10^5\).
It is not inferred to be small from the final residual.

## Literal data and exact real root

The same actual F8 bank and rooted source space verification
are used as in the earlier cross packet. Write \(Y=1-X\),
\(K=Y(1-Y)(2Y-1)\), \(m=1/2,\ r=1/3\); \(r,m\) are
the true reverse cubic horizons. In particular \(m=3r/2\)
and no shortage of signs is implied by the positive scalar
quadrature. The quadratic decoder \(D_5\) is the literal
Lagrange read at \(0,r,m\) of the five-row reverse bank.
The first four rows have their own invertible true degree-two
decoder \(D_4\), and the fifth is the actual \(I_mD_4\).
Their difference on any old input is a multiple of
\(P=Y(Y-r)\), with \(I_mP=0\). Therefore the literal
fifth row integrates \(D_5\) through **every** actual old
input, not merely through the cubic words. Its true cubic
discrepancy line is
\[
                     B=Y(Y-r)(Y-m).
\]
The dirty old clocks are the second and third nonendpoint
scalar clocks in the stated chronological ordering. All
required old four-row determinants are guarded; no old
nominal field is substituted for an actual input vector.

There are ten scalar sites, the two endpoints, \(r,m\),
and six free sites. In centered \(Z=2Y-1\), the six free
sites are the four seed values
\[
              -547/1000,\quad -27/200,\quad s,\quad t
\]
and the two real roots of a monic quadratic. Orthogonality
of the full eight-nonendpoint nodal polynomial against
\(1,Z\) under \((1-Z^2)dZ\) fixes the quadratic by a
two-by-two rational solve. It assures degree-eleven
cardinal quadrature exactly; the two roots are distinct
and their orientation is the positive square-root
orientation in the code. The chronological permutation
of the six free sorted roots is \((5,2,1,4,3,0)\), followed
by \(r,m\), and then the silent endpoints \(0,1\).

The unknowns of the exact real ticket are \(s,t\) and one
mass coordinate of the actual row \(C_h\). Here \(h\) is
the genuine size-five source direction. For any source \(f\),
put \(F_f(Y)=I_{1-Y}f\), and let \(C_f\) be its weighted
strict scalar receiver column functional. Write \(D_0,D_1,D_2\)
for the three literal decoder coefficient polynomials at
\(0,r,m\), and use
\[
 \begin{split}
 \delta_i(f)&=\sum_{j<i}\Gamma_{ij}f(y_j)-I_{y_i}f,\\
 E_g(f)&=\sum_j C_{g,j} f(y_j)-\int_0^1F_g(Y)f(Y)\,dY,\\
 A_i^g&=E_g(D_i),\qquad
 {\cal L}_g(f)=C_g\cdot\delta(f)+A_2^g I_mf .
 \end{split}                                                    \tag{1}
\]
The moments are used only at their degree-eleven budgets.
At both last nonendpoint columns \(r,m\), \(C_h=0\):
the midpoint has zero \(h\) output and the endpoints
have zero \(h\) output. On the six earlier donors,
the four paid \(B\mathcal P_3\) moments and the actual
\(A_1^h=0\) fix five coordinates once the sixth is
given. These are five weighted cardinal moments on
\(Y(Y-m)\mathcal P_4\), with nonzero denominators.

On the seven \(K\)-live coordinates, the actual
\(U_8=K\mathcal P_4\) moments put \(\delta(B)\) in the
two-dimensional weighted barycentric span
\(R_i=(\lambda_i K(y_i)\prod_{j\ne i,\ y_j\ne m}(y_i-y_j))^{-1}\)
and \(y_i R_i\), where the product is on the seven \(K\)-live
sites. The first actual primitive fixes its value at the first
reader. The scalar direction of the remaining line is fixed
by \({\cal L}_h(B)=0\); its divisor is outward separated.
After the \(C_h\) row and this profile are specified, the
remaining conditions of the next section are affine in the
effective \(\Gamma\) taps. (We omit receiving innovations
at the three folded sites here.) Of 23 actual linear rows,
the selected 21 form an invertible square system.
The three real equations in the ticket are the two omitted
affine residuals and the distinct mixed-clock condition
\(C_h(Y-m)\delta(B)=0\). Thus exact equality in every affine
row follows from the **definition** of the root, not from
a small numerical fit.

Outward differentiation of this actual three-equation map,
including both chronological matrix solves and the real
quadratic radicals, gives a rational-preconditioned
contraction on a closed box of radius \(10^{-56}\).
The scaled displacement is \(<10^{-95}\) and the
whole-box derivative defect is \(<10^{-31}\). Thus it
self-maps the closed box and contracts. Its preconditioner
is invertible by the same norm bound; the unique fixed
point is a zero of the original equations. The real values
are approximately
\[
       (s,t,C_{h,6})=(0.3638506281,0.6332747249,-0.0022925585).
\]
All ten scalar masses exceed \(0.019\), sorted clock
separation exceeds \(0.06\), absolute scalar taps are
less than \(2.5\), and \(A_2^h\in(-.01982,-.01981)\).
The output signs of the three nonzero inverse old
horizon masses are \((-,+,-)\). The true two square
equations determine the inverse masses at \(0,m\)
with nonzero guards; the inverse mass at \(r\) is set
to \(1\). This pays both literal squares without requiring
the old raw masses to be positive.

## Complete algebraic order-eleven proof

The true prime source spans for rooted sizes 5, 6, 7, 8
are the unions
\[
 K\mathcal P_0,\ K\mathcal P_2,\ K\mathcal P_3,\ K\mathcal P_4
\]
in reflected coordinate; a prime source has all children
of size at most four. The first thirteen genuine
\(E\) moments pay these spaces on, respectively,
\(B\mathcal P_3,B\mathcal P_2,B\mathcal P_1,B\). These
are verified on true rooted profiles, not assigned by
the degree count. The scalar words and their next
primitives are exact through length two.
The other imposed conditions are
\[
 \begin{array}{ll}
 A_1^g=0,\quad {\cal L}_g(B)=0&
       g\text{ in the actual prime-six span},\\
 {\cal L}_h(YB)=0,\quad C_h(Y-m)\delta(B)=0,&\\
 {\cal L}_h(D_1)=0,\quad
 I_mB\,{\cal L}_h(D_2)+C_h\Gamma\delta(B)=0.&
 \end{array}                                                    \tag{2}
\]
Here the product \(C_h(Y-m)\delta(B)\) is the row
against componentwise multiplication by \(y_i-m\);
it does not mean evaluation at a single clock.
All coefficients in (2) are actual strictly causal reads.

For a true source \(g\), the signed transpose cancels
the equal old raw pairs for every one-path term. For a
reverse word \(W\), write \(\sigma_W=w-D_5W^{\rm old}\)
for its exact old excess, and \(\Delta_W\) for actual
minus nominal scalar value. The scalar primitive
error is \(\delta(\sigma_W)+\Gamma\Delta_W\).
The true one-source residual after nominal Fubini is
therefore
\[
 {\cal R}_g(W)=
        \lambda g\cdot\delta(\sigma_W)
            +(C_g-\lambda F_g)\cdot\Delta_W .
                                                                    \tag{3}
\]
Vectors with \(g\) here use values at the primal clocks.
The scalar Fubini terms have degree at most eleven
through the required rooted orders. The actual
partitions of all paths through size eleven are
certified in [pathways.py](pathways.py).

* **Honest, cubic, and clock-prefixed single paths.**
  Words of length at most two and their immediate
  primitives are honest. A length-three word has
  no scalar value defect and its old excess is \(kB\).
  One or two leading clocks keep scalar values honest
  and the old excess in the paid clock-prefixed space.
  These cases use precisely the lower moment rows.
* **Unary pairs.** The difference between the actual
  unary parent's forward discrepancy and \(I_Xg\) is
  in the next paid forward source space: it vanishes
  at \(X=0,1/2,1\), whose real incoming rows are
  \(I_X D_F\). The exact rational checks do not assume
  that the original parent itself is nominal. Reducing
  the next old excess modulo its paid \(B\)-multiples
  leaves at \(m\) the actual \(I_m\sigma_W\) by strict
  resonance. The other horizon term is killed by
  \(A_1^g=0\). In (3) the two parent contributions
  thus leave \({\cal L}_g(B)\); the clocked size-five
  pair also needs \({\cal L}_h(YB)\). These are (2).
* **Sibling-leaf pair.** For size-five \(\tau\),
  the real size-seven parent \([\tau,\bullet]\)
  has discrepancy differing from \(XI_X h\) by a
  member of the paid prime-seven union. Its own length
  three term pairs with the size-five \(XLW\) term
  at the same total size eleven. The scalar value
  defect is \(X\delta(kB)\), and at the truthful
  horizon \(m\) the next old excess is
  \((1-m)I_m(kB)\); the \(r\) value drops by \(A_1^h=0\).
  Subtracting \(1-m\) times the actual unary gate
  leaves the true \(C_h(Y-m)\delta(B)=0\).
* **Double unary.** For actual forward discrepancies
  \(h,h^+,h^{++}\) of \(\tau,[\tau],[[\tau]]\), put
  \(g=h^+-I_Xh\), \(\chi=h^{++}-I_Xh^+\).
  These differences lie in the paid prime-six and
  prime-seven unions respectively. Let \(\sigma_4\)
  be the actual old excess of \(LW\), where
  \(W\) has cubic excess \(kB\). In (3) the three
  actual contributions from \(LLW,LW,W\) sum to
  \[
    {\cal L}_h(\sigma_4)+E_g(\sigma_4)
         +k(C_h\Gamma+C_g+\lambda\chi)\delta(B).
  \]
  The \(E_g\) term is \(k A_2^g I_mB\): its paid
  \(B\mathcal P_1\) part and \(A_1^g\) vanish, and
  the actual value at \(m\) is \(k I_mB\).
  This cancels \(k C_g\delta(B)\) by \({\cal L}_g(B)=0\).
  The \(\chi\) term is paid by the true \(U_7\) moments.
  The remaining \({\cal L}_h(\sigma_4)\) uses its
  \(B\mathcal P_1\) moments and the two horizon
  cardinal modes. The \(D_1\) contribution vanishes
  by \({\cal L}_h(D_1)=0\); the \(D_2\) contribution
  plus \(k C_h\Gamma\delta(B)\) is exactly the last
  row of (2). This procedure does not replace two
  actual unary parents by nominal clocks.
* **Two-error root.** Two independent erroneous
  children require at least \(1+5+5=11\) vertices.
  Through eleven the only such arrangement is a root
  with two size-five children. Their errors are
  multiples of the same \(h\), and the actual
  unweighted square vanishes by the signed-square
  formula. The separate leafed-square equation is
  additionally paid at size twelve.

The tree census separately confirms that these possibilities
cover every through-eleven rooted source placement, including
117 actual double-unary triples and all 45 two-error roots.
Thus equality is proved for the exact real root, in addition
to the independent outward checks on the merged tableau.

## Physical folds and scope of failure

The output is assembled by the signed weighted transpose
and \((I-TE)D_F\) with nonzero raw masses. Five normalized
old negative columns fold with their literal scalar
counterparts. The two endpoints and the last midpoint have
exactly zero raw reverse outgoing columns and fold with
the three literal forward primitives. Each following row
pools the predecessor coefficients on the merged map.
The midpoint physical output read is
\(\lambda_m-M_m\ne0\). The exact fold identities are
structural and checked; no mere clock coincidence is
used. The 20 surviving rows are separated strictly by
outward coefficients.

The two independent true order-twelve crossed reads
with \(h\) and the prime-six basis, beyond its \(h\)
direction, are approximately
\(-0.000704737118898,\ -0.000415551701279\).
They are not among the 23 affine equations of the
ordinary-eleven solve and must not be considered paid.
The full size-twelve literal sweep supplies the stated
strict first failure independently. No general exclusion
of other scalar anchor modes or order-twelve constructions
is claimed.

## Replay

Run ./replay.sh with Python 3, python-flint (0.9.0 tested),
SymPy and the published rational F8 helper. The complete
finite checks take seconds. The literal outward replay
confirms the order-eleven proof and strictly separates
the stated failures; enclosing zero in that replay is
not the reason the earlier equalities are exact. No Lean
certificate is claimed here.
