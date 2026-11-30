# A real first-dead signed entrance and a transferable size-five defect

This packet constructs a strict **19-stage** real algebraic array.
Its first-Beta row \(p\) has exactly one zero ordinary-site weight,
at the **first new** clock \(x=3/20\). It pays **all 572 actual flat
rooted conditions through size eleven**, hence all actual first-Beta
conditions through size six, but fails a specific size-seven nonflat.
The early null \(\Theta\) kills **all 7,813 actual rooted profiles
through size twelve**. There are 15 nonzero physical masses on
12 distinct paid scalar clocks. Including the dead ordinary site, there
are 13 distinct scalar clocks in the reduced active-coordinate layout
(the three initial unpaid rough rows are counted physically, not as
scalar quadrature sites).

The dead row is a genuine donor: its isolated size-five defect is a
physical unit \(e_x\), and \(A e_x\) is a nonzero column carried by every
live ordinary row. This real entrance is separate from the
[one-dead closure](../erk12-beta-first-dead-closure/README.md) for
the fixed head. No true first Beta through eleven, or ordinary
order-twelve upper bound, is claimed here.

## Signed scalar reference and actual primitive errors

Take the fixed scaled affine first eight rows of the
[thirteen-paid packet](../erk12-beta-thirteen-paid-dormant/README.md)
at \(e=11/20\), with row parameters \(t=0,-1,2,3\) and
\(u=(1-t)/(1-3)\). Thus \(u=0\) is the virtual actual order-four
read \(B\); \(u=1\) is the eighth physical row. Write
\(F_\bullet=\mathbf1,\ F_{[t_j]}=\prod_j |t_j|A F_{t_j}\) for the
normalized stage values. For a child \(t\) an actual primitive
error is \(A F_t-C^{|t|}/|t|\). A flat here means every child of
the root has size at most five.

Use the signed reference of the [true-pole
packet](../erk12-beta-signed-family-pole/README.md).
Set \(\ell_1 f=\int_0^1(1-X)f(X)\,dX\), and let \(J\)
be the degree-five factor of the left-Radau nodal \(XJ\).
Let \(q_0=\ell_1 J/J(0)\), and
\(\nu=\ell_1-q_0\operatorname{ev}_0\) through degree ten.
The exact signed seven-point representation of \(\nu\) is on
the roots \(r\) of the monic polynomial
\(N_7=(X-e)(X-s)(J+\varepsilon Z_4)\), at
\(s=9/20,\ \varepsilon=10^{-15}\), with the specified rational
\(Z_4\) in the preceding packet. It has the unique negative
weight \(q_e\) at \(e\). Write \(F=X-e\) and \(P_6=N_7/F\).
Use the positive seven-point functional \(\Lambda\) with weights
\(\nu_r/F(r)^2\) at the six roots of \(P_6\), and weight \(1\)
at \(e\).

Put \(h=P_6/F\) on the ten paid ordinary positions, \(h=0\)
at the origin, and \(h=P_6(e)u\) on the early equal-clock family.
On the paid positions the size-four child primitive errors
will be exactly \(hK_t\) for constants \(K_t\); all errors
through child size three are zero there. The size-five child
primitive errors will be
\[
                 a_t J^\sharp/J(e)+hL_t(C), \qquad \deg L_t\le1 .
\]
Here \(J^\sharp\) is \(J(C)\) off the origin and zero there,
and \(a_t=B F_t-e^5/5\) is the actual virtual intercept.
Interpret the same formula through child size four with
\(a_t=0,\ L_t=K_t\); \(K_t=0\) through child size three.
No error assignment is imposed at \(x\) for children of size
four or more. At \(x\) the actual equation through child size
three makes the physical row nominal through rooted size four.

## The actual causal gates

At \(x\) solve the actual through-three donor equations on the
first eight rows (rank four). The through-four rank then
increases from five to six because the old-zero nominal
polynomial \(f_4=X(X-e)(X-e/2)\) has \(f_4(x)\ne0\).
For each through-four child choose \(K_t\) from the actual
primitive at \(u=1\) on the family, then solve the actual
through-four system at the first paid ordinary \(y\).
Compatibility holds because the old-plus-nominal through-four
rank is six; all new right sides use only that data.
Next read the actual through-five primitives at \(e,u=1\)
and \(y\), subtracting \(a_tJ^\sharp/J(e)\), to determine
each affine \(L_t\) by two evaluations.

On the actual space through size five the old rank is six
and the old-plus-formal rank is ten. The two formal defect
functionals at this grade can be taken as the actual slope
read at \(e\) and the actual nonnominal read at \(x\):
they separate the two independent fixed-head defect
functionals because the first vanishes on the old-zero
\(f_4\) and the second equals \(-I f_4(x)\ne0\) there,
where \(I f(X)=\int_0^X f\).
The shape rank check in the thirteen-paid packet verifies that
these functionals, the old reads, and the five pure coefficients
give rank ten. In the old-zero space the slope at \(e\) is
zero; the remaining data are one free dead error \(k\) and
\(f\in X(X-e)\mathbb R[X]_{\le2}\) (three independent coefficients).
Vanishing at \(x\) fixes \(k=-f(x)\). At any paid ordinary
position the input combination now has its nominal value \(f\);
thus vanishing at \(y\) reduces the relation to exactly
\(f\in X(X-e)(X-y)\mathbb R[X]_{\le1}\).

For such a relation, the virtual old row \(B\) reads zero,
so its intercept error is \(-I f(e)\). The actual read at
\(e,u=1\) forces the combination of affine \(L_t\)'s to vanish at
\(e\), and its read at \(y\) fixes the remaining coefficient.
Its proposed output at an ordinary site is therefore
\[
 R_f(X)=I f(X)-I f(e)\,J(X)/J(e)
      -P_6(X)\frac{I f(y)-I f(e)\,J(y)/J(e)}{P_6(y)}.
\]
Use \(f=X(X-e)(X-y)\) and \(Xf\) as a basis for the two
gates \(R_f(z)/(z-y)=0\). The rational center in [dead.py](dead.py)
and radius \(2^{-230}\) give an outward rational contraction
with center displacement less than \(2^{-80}\) times the
radius and derivative infinity norm less than \(2^{-175}\).
The rational preconditioner is invertible. All denominators
are guarded on the box, and contraction selects a unique oriented
real algebraic pair \(y,z\). Approximately
\(y=0.37946806924143,\ z=0.27723169963432\).
Because they are separated from each other and from \(0,e\),
the rank through five rises from eight at \(y\) to nine at \(z\).
For the final remaining relation
\(f=X(X-e)(X-y)(X-z)\), the residual \(R_f\) has the exact
factors \(X-y,X-z\) (the latter uses the two equations just
paid). The checker selects the simple root \(w\) of the
remaining quartic in \((0.74829,0.74831)\).
Its actual new read \(f(w)\ne0\) advances the rank to ten
on the first twelve physical rows. All later through-five
systems then solve on that same prefix, with zero coefficients
on unused donors. Equality in these rectangular systems
follows from the kernel and rank arguments, not from
interval overlap; the checker separately guards every
pivot in the actual causal rows.

## Ten paid ordinary weights and all actual flats

Use \(y,z,w,-3,4/5\) as the five fixed ordinary clocks.
Their monic nodal polynomial \(B_5\) is strictly positive
at the seven reference roots \(r\).
Define
\[
 \omega_r=\frac{1}{\Lambda_r B_5(r)N_7'(r)^2},\qquad
 \xi=\frac{\sum_r\omega_r r}{\sum_r\omega_r},\qquad
 \kappa=\left(\sum_r\omega_r(r-\xi)^2\right)^{-1}.
\]
The last five ordinary clocks are the roots of \(V_5\)
defined by monic interpolation
\[
                   V_5(r)=\frac{\kappa(r-\xi)}
                               {\Lambda_r B_5(r)N_7'(r)} .
\]
The coefficient of \(X^6\) in the seven-site cardinal
interpolant is zero by the centered \(\omega\)-moment;
the coefficient of \(X^5\) is one by the definition of
\(\kappa\). Since \(\omega_r>0\) and \(\xi\) avoids every
reference node, the alternating signs give five distinct
simple real roots, one in every adjacent interval except
the one containing \(\xi\). All are checked off the already
used clocks, the reference nodes, and \(\xi\).

For the combined ordinary nodal \(N_{10}=B_5V_5\) the
orthogonality \(\Lambda(N_{10}X^j)=0\) for \(0\le j\le4\)
follows from the zero degree-six cardinal coefficients
of \((X-\xi)X^j\).
Consequently the ten ordinary \(\Lambda\)-cardinal weights
reproduce every polynomial through degree fourteen.
Use as actual weights the cardinal weights times \(F(c)^2\)
at their ordinary clocks \(c\). Their formula is
\[
             p_c=-\frac{\kappa F(c)^2(c-\xi)}
                               {N_7(c)N'_{10}(c)} .
\]
Indeed dividing \(N_{10}(X)\) by \(X-c\) in the cardinal
formula reduces to the partial fractions of \(1/N_7\);
the sum of \(1/N'_7(r)\) vanishes. All ten weights are
nonzero. The origin gets \(q_0\); the family gets actual
nonzero signed weights with
\((\mu_0,\mu_1,\mu_2)=(q_e,0,-1)\), fixing \(p_8=1/7\).
This is a negative definite two-dimensional moment block.
The weights of the three early rough rows and of \(x\) are zero.

The resulting pure scalar moments are \(\ell_1(X^j)\)
through \(j=10\) by the signed \(\nu\) representation.
Linear \(p(h C^j)=0\) through \(j=6\) because ordinary
\(F P_6 X^j\) is zero at all reference nodes and \(\mu_1=0\).
For \(p(h^2 C^j)=0\) through \(j=2\), the ordinary reference
value \(P_6(e)^2e^j\) cancels the actual family \(\mu_2\)
term. Both fit degree fourteen. Further
\(p(J^\sharp C^j)=0\) through \(j=5\) and
\(p((J^\sharp)^2)=0\) by the original five-node representation
of \(\nu\); there is no contribution from the origin.
For an actual size-five child error the linear \(hL_t\)
term needs at most \(j=6\), including its affine factor.
A pair of size-five children uses at most that same linear
\(hJ^\sharp L_t\) degree and the paid \(h^2\) degree two.
A mixed pair of sizes four and five admits only one other
leaf and likewise fits both budgets. Two size-four children
admit at most two leaves. No flat through eleven has three
nontrivial error factors, so the expansions prove all flat
equalities for the oriented real literal.

## The dead column, genuine separation, and replay

The old-zero physical through-four relation \(f_4\) has zero
read at \(x\) but \(I f_4(x)=x^2(x-e)^2/4\ne0\).
Its error vanishes at every paid site. After removing the
three genuine early rough axes this produces the physical
unit \(e_x\) in actual size five, with zero nominal data.
The chosen rows satisfy the exact through-five equations
above; on the combination representing \(e_x\) the old
intercept and the family slope vanish. Its affine correction
is thus proportional to \(X-e\), hence
\[
         A e_x=\gamma(C-e)h,\qquad
         A_{y,x}=\frac{y^2(y-e)^2}{4x(x-e)(x-e/2)}\ne0 .
\]
On the right take the lift of \(h\) with zeros on the rough
coordinates and at \(x\); the equation holds physically
everywhere, not just under \(p\). In particular all ten paid
ordinary rows read the actual dead donor. The signed
negative real normalized defect at the unary tree over a
size-six bush is enclosed in
\((-0.000606517,-0.000606515)\).

For \(\Theta\) take the early four-site barycentric row in
\(t\), zero elsewhere. The root primitives through child
size three are constant in \(t\) and all later primitives
affine there. Three nonconstant factors require root size
at least thirteen, so every actual rooted profile through
twelve is annihilated. Adding these new rows does not alter
the early reads by strict chronology.

The independent exact [literal replay](replay.py) constructs
the actual physical rows at a denominator-safe finite place.
The last five rows use a quintic quotient with exact trace.
It checks all 572 rooted flats, all 7,813 early nulls, and
the whole dead column. This is a separate recurrence check,
not the proof of any oriented real equality or separation.
Run with the adjacent protected-twin, thirteen-paid-dormant,
signed-family-phase, and signed-family-pole packets present.
SymPy 1.14 was tested.

~~~sh
python3 -B dead.py
python3 -B replay.py 97 30 87 17
sha256sum -c MANIFEST.sha256
~~~
