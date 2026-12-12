# A hidden cubic at the strict active pair needs two exterior pure axes

**Scoped theorem.** Take a real ordinary lower triangular twenty-stage
order-fourteen tableau with true ranks
\[
 (e_6,\ldots,e_{12})=(12,14,15,16,18,19,20),\qquad
                         \dim U=0,\quad f_5=4.
\]
Grade is rooted size minus one, \(M_j=\operatorname{Ann}E_{13-j}\),
and \(U\) is the maximal invariant part of \(M_4\) for the clock.
Use the strict-support cyclic case with two actual raws at the
affine pole, as in the
[strict-pole ingress](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-equal-support-and-strict-pole-ingress/README.md).
Assume the genuine cubic \(g=Ac^{\odot2}-c^{\odot3}/3\)
vanishes on the physical cyclic support \(R=\operatorname{supp}\xi\).
Let \(K_0\) be the span of all unweighted axes outside \(R\)
except the literal first row. Then \(K_0\) must have rank two
and \(F_4=K_0\). In particular the rank-one case is excluded.
The rank-two case and the nonzero cyclic cubic are separate.

## 1. Genuine clean axes and protected quartic moments

There are exactly five exterior raws, since fourteen
cyclic clocks include the one two-raw pole.
All exterior axes belong to \(E_7\).
At an unweighted exterior axis other than the
literal first, the anchored scalar Gram and unit
clock exit make it pure \(F_6\), as in the
strict-pole proof. Thus \(K_0\) is actual invariant
pure. At each weighted exterior axis the true \(F_6\)
values vanish by testing the axis at grade \(6+7=13\),
and \(F_7=F_6+CF_6\) then vanishes there too.
Two weighted exterior axes cannot share a clock
(the true scalar model of one would have to take
both zero and one there). A weighted exterior at
clock zero has to be the literal first, by the
same model's value at the original first zero.

The true \(b\odot g\in M_3\subset M_4\) is supported
on \(R\), so all weighted exterior \(g\) values are
zero. The true initial \(g\) value is zero, hence
\(0\ne g\in K_0\).

To pay \(f_4=2\), strict pure growth first gives
\(f_4=2\) or \(3\). If \(f_4=3\), the unit gain to
\(f_5=4\) forbids invariant \(F_4\) by the true degree-four
two-detector test: after earliest pure projection, ordinary
moments survive and both the primitive error and omitted
advance lie in \(F_5\), giving rank at most one instead of
the two independent anchored proper reads. Thus in this
case \(F_5=F_4+CF_4\). But the strict-pole proof paid
\(E_4|_R=\mathcal P_4\) on the **whole** cyclic support.
The clock step would then give \(E_5|_R=\mathcal P_5\),
contrary to the nonzero pole-local grade-five variation
at two actual raws. Hence \(f_4=2\), and the forward
invariant [cap \(z\le2\)](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-line-fifth-four-complete/README.md#1-the-true-fifth-trace-and-its-maximal-forward-core)
applies. Thus \(1\le\dim K_0\le2\). Let \(m_c\)
be the number of weighted exterior raws (cleans),
and \(\ell=1\) if the literal first is outside \(R\)
and unweighted, and zero otherwise. Then
\(\dim K_0=5-m_c-\ell\).

For any \(f\in F_4\) its actual trace \(P\) on \(R\)
is a scalar quartic, including on the two pole
raws, by the protected \(4+5=9\) argument.
Moreover \(b\odot f=\xi T(C)\in M_4\) with
\(\deg T\le3\) by the true grade \(4+9=13\). The
whole physical contrast \(bP(C)-\xi T(C)\)
is zero on \(R\), and equals \(bP(C)\) elsewhere.
The true ordinary and signed moments therefore give
\[
       \int_0^1 P(x)p(x)\,dx
          =\sum_{j\ {\rm weighted\ exterior}}
                            b_jP(c_j)p(c_j)\qquad(\deg p\le9).
\tag{1}
\]
The budgets are \(4+9=13\) ordinary and \(3+9=12\)
signed. Every \(P=0\) pure lift belongs to \(K_0\):
it has zero values on \(R\), at all weighted
exteriors by \(b\odot F_4\subset M_4\), and at the
literal first.

For every polynomial multiplier \(D\) of degree
at most two, construct a genuine input
\(D(C)(P(c)-f)\) through grade six. Clear its
entries on \(K_0\) by those actual pure \(F_6\) axes.
Its model is \(DP\), its trace on \(R\) is zero,
and its value at every weighted exterior is
\(D(c_j)P(c_j)\). If the literal first is a joint
zero outside \(R\), the possible remaining first
value is cleared by a factor \(x\) in \(D\).
Whenever the resulting support is strictly later
than a weighted clean \(a\), its genuine primitive
vanishes numerically there. The true \(F_7\) part
is zero there as paid above, so \(J[DP](a)=0\).
Only these real physical reads are used below.

## 2. A rank-one exterior pure space is impossible

Suppose \(\dim K_0=1\). There is a nonzero quartic
trace \(P\) because \(f_4=2\).
If \(m_c=3,\ell=1\), put \(S_3\) for the hull
of the three weighted cleans. Equation (1) makes
\(S_3P\) a nonzero multiple of \(L_7\) by degree
and orthogonality to \(\mathcal P_6\).
All three are proper Gauss roots. At the first
physical clean \(a\), take \(D=x(x-a)\).
The actual earlier origin and its own row are
zero, and the other two cleans \(u,t\) are
strictly later. The input model is proportional
to \(x L_7/[(x-u)(x-t)]\), which the
[verified 105-role Gauss gate, §2](../dirk14-width-twenty-deficient-twelfth-low-nonplateau-complete/README.md#2-fixed-gauss-and-three-later-gates)
forbids at the distinct root \(a\).

It remains \(m_c=4,\ell=0\); write \(S_4\) for
the four clean clocks' monic hull. The exact
clean scalar reciprocity of
[the complete nonplateau proof, §1](../dirk14-width-twenty-deficient-twelfth-low-nonplateau-complete/README.md#1-the-exact-profiles-available-at-the-weighted-clean-rows)
here needs only the paid true \(E_7\) axes and
the zero true \(F_7\) values at every weighted
clean, and the original literal-zero value.
For clarity, their models are
\(b_jK_6(x,c_j)+\gamma_j L_7(x)\).
If the first is not a clean origin, their
initial values zero and kernel symmetry show
the ratios \(K_6(0,c_j)/L_7(c_j)\) agree.
A Gauss clean cannot coexist with any non-Gauss
one, since \(K_6(0,a)\ne0\) at a Gauss root.
If the initial row is weighted clean origin,
its own model gives the same ratio at the
other cleans and prohibits a Gauss clean.
Thus there are either four Gauss cleans or
four non-Gauss cleans among the roots of
\[
     M=L_6-(\lambda x-1)L_7=x(H-\lambda L_7),
     \qquad H=(L_6+L_7)/x,
\]
with a real \(\lambda\).

By (1), \(S_4P\) is orthogonal to \(\mathcal P_5\)
and lies in
\(\operatorname{span}(L_6,L_7,xL_7)\).
For Gauss cleans the \(L_6\) coefficient is
zero since \(L_6\) is nonzero at a Gauss root.
The literal first must be in \(R\) (no initial
ghost and no Gauss at zero), so \(P(0)=0\)
and \(S_4P\propto xL_7\).
Use \(D=(x-a)(x-s)\) at the first clean \(a\)
for any other clean \(s\); the model is
\(xL_7\) divided by the other two factors,
and the same 105-role gate applies. No
literal-zero synthetic input is needed.

For non-Gauss cleans, the shared affine ratio
\(L_6/L_7=\lambda x-1\) at two distinct
proper cleans already forces \(S_4P\propto M\).
If \(\lambda=0\), use the first proper clean
\(a\) and eliminate one further factor: \(D=(x-a)(x-s)\)
if all cleans are proper, or \(D=x(x-a)\)
when the literal clean origin is present.
In either case the available model is exactly
a nonzero multiple of \(xH/[(x-u)(x-t)]\)
on the other two strictly later proper cleans.
The [verified fixed 60-role H gate, §2](../dirk14-width-twenty-deficient-twelfth-low-nonplateau-complete/README.md#2-fixed-gauss-and-three-later-gates)
gives the contradiction at \(a\).

For \(\lambda\ne0\) and no clean origin, the
earliest actual clean \(a\) has three later
clean labels \(J\). Use \(D=(x-a)\mathcal P_1\)
to obtain the two actual primitive constraints
on \((M/S_J)\mathcal P_1\).
Here the receiver is nonzero with \(L_7(a),H(a)\)
both nonzero (for the latter use \(\lambda\ne0\)).
These are exactly the
[three-later Jacobi constraints, §2](../dirk14-width-twenty-deficient-twelfth-low-nonplateau-complete/README.md#2-fixed-gauss-and-three-later-gates),
whose checked resultant excludes them. This uses
the original clean liveness and literal order,
not the prior global support count.

Finally suppose the four cleans have actual
physical order \(0,r,a,t\) with \(\lambda\ne0\).
Put
\[
 Q_r(x)=\frac{L_7(r)H(x)-H(r)L_7(x)}{x-r},
 \qquad  M=x(x-r)Q_r/L_7(r).
\]
The true \(D=x(x-r)\) input gives the old
forward equation (3) at \(r\):
\[
              \int_0^r x(x-r)\frac{Q_r(x)}{(x-a)(x-t)}\,dx=0 .
\]
The independent reverse equation is also paid
in this tuple, without a bare \(\xi\) grade-ten
test. Normalize the true \(F_4\) lift \(f\) to
have profile \(P=M/S_4\).
Then \(b\odot f=\xi T_3(C)\in M_4\) with
\(\deg T_3\le3\). Put \(P_*=(x-t)P\) and take
the actual signed input
\[
                   bP_*(C)-\xi(C-tI)T_3(C).
\]
Its scalar part has input degree at most five
and its mark belongs to \(M_5\), of degree at
most four by the true band. The true reflected
primitive error is therefore in \(M_6\), which
vanishes at the clean \(t\). The input is zero
on \(R\), on the target \(t\), and everywhere
later forward than \(t\) (all its other nonzero
possible entries are on earlier weighted cleans).
So the actual reflected output at \(t\) is zero.
Canceling the actual nonzero \(b_t\) and
\(L_7(r)\) yields
\[
                            \int_t^1 \frac{Q_r(x)}{x-a}\,dx=0 .
\]
These are precisely equations (3)–(4) of the
[verified last origin-clean elimination, §3](../dirk14-width-twenty-deficient-twelfth-low-nonplateau-complete/README.md#3-the-last-origin-clean-case),
with actual distinct proper roles and paid
\(H(r)\ne0\). Its exact resultant statement
therefore excludes the final rank-one case.

## 3. What rank two pays

Now \(\dim K_0=2\), so either \(m_c=2,\ell=1\)
or \(m_c=3,\ell=0\). In the first case (1)
tested with \(P S_2^2\) has degree at most
eight and gives \(P=0\). In the second,
a nonzero \(P\) would make \(S_3P\propto L_7\)
as above, and all cleans proper Gauss; with no
literal ghost the initial row is then in \(R\),
so \(P(0)=0\), impossible for \(L_7/S_3\).
Thus every true \(F_4\) lift has zero trace
and belongs to \(K_0\), hence \(F_4=K_0\)
by dimension.

This is a written transfer of the specified
existing exact gates and grade budgets, without a
new arithmetic run. The two rank-two allocations
are not excluded in this packet.
