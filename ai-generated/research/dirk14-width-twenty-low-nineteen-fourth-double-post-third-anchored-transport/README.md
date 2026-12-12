# Anchored transport past the third witness, with later retained zeros allowed

**Scoped theorem.** Use a real ordinary lower triangular twenty-stage
tableau of order fourteen with true ranks
\((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\), grade rooted
size minus one, \(M_j=\operatorname{Ann}E_{13-j}\), and a
three-dimensional maximal clock-invariant \(U\subset M_4\).
In the actual causal \(U\)-quotient suppose no scalar-live reflected
zero precedes its third distinct proper scalar-live witness.
No restriction on the support of \(U\) or on clock invariance
of \(K=M_3\) is used. The fourth scalar family holds at the
actual fourth witness even if scalar-live reflected zeros
occur between third and fourth. In this family a candidate
must have \(z=-2/3\), even if retained weighted zeros occur
anywhere after the third and before the fifth. The exceptional
parameter itself, retained zeros before the third, and
the unrestricted width-twenty question are not excluded here.

Use original reflected \(N,Y,v\), and causal \(U\)-quotient
\(\pi,E,Q_U=I-E\pi,\ \beta=\pi v,\ X=Y|_{\rm retained},\
N'=\pi NE,\ h=\pi\xi\). Scalar-live means \(\beta_i\ne0\),
not a statement about the physical raw weight. The
[buried-weight theorem](../dirk14-width-twenty-low-nineteen-fourth-double-rank-three-buried-weight/README.md)
pays the true bands and actual tilted affine slope. The
[third-slope calculation, §§2–3](../dirk14-width-twenty-low-nineteen-fourth-double-proper-core-third-slope/README.md#2-the-denominator-is-earned-and-the-third-label-is-actual)
transfers with the given no-retained-zero hypothesis:
those sections require only the strict scalar histories in
\(N'\), the actual affine slope with kernel \(K\), and true
reverse grade caps. Its earlier physical sensor is not
imported. Write \(a,b,t,d,e\) for five successive distinct
proper retained scalar witnesses, which exist by the
genuine scalar quadrature (test \(x^2\) times the squared
nodal polynomial if there were at most four proper labels).
The calculation gives
\[
 V=(x-a)(x-b)(x-t),\quad Q_U(vV)\in K,\quad
 N'(\beta V)-\beta F=\kappa h,\quad F=JV,\quad\kappa\ne0,
\]
where \(JP(x)=\int_0^x P(s)\,ds\).
All first three heads are nonzero, and \(F\ne0\) at their
nodes. For \(K_{N'}=XN'-N'X-(N')^2\),
\(K_{N'}(\beta V)=0\) by the affine cap and first two distinct
live heads, and \(K_{N'}(\beta xV)=0\) by the quadratic cap and
first three distinct live heads. Each numerical input history
used to earn these roots is zero through its own witness.
For primitive inputs of degrees four and five the genuine
projected discrepancy caps are respectively \(h\mathcal P_1\)
and \(h\mathcal P_2\); the primitive values themselves then
have degrees five and six. These budgets use real advances
from the original order conditions, including the omitted
\(U\)-input corrections, not any higher multiplier or
order condition on a quotient tableau.

## 1. Two anchored primitive fits from just the first three

Write \(B_1=J(xV)\), \(B_2=J(x^2V)\), and
\(V=x^3-Sx^2+P x-Q_0\), with \(Q_0=abt\ne0\).
From the first three actual inputs (zero through each witness),
\(B_1=\ell_1 F\) on their three numerical nodes for an affine
\(\ell_1=\lambda x+\mu\). Both sides also vanish at zero.
The polynomial identity is therefore
\[
 B_1-\ell_1 F=x(\tau x-\mu)V,\qquad
 \lambda=4/5-4\tau .
\tag{1}
\]
Indeed divisibility by \(xV\) is immediate; the linear coefficient
fixes the constant \(-\mu\) in the quotient because \(Q_0\ne0\),
and the leading coefficient gives the displayed \(\lambda\).
The other coefficients give
\[
 (20\tau-1)S=45\mu,\qquad
 (15\tau-1)P=10\mu S,\qquad
 (30\tau-3)Q_0=5\mu P .
\tag{2}
\]
If \(\mu=0\), the last read forces \(\tau=1/10\), then
\(S=P=0\), contrary to
\(S^2-3P=((a-b)^2+(a-t)^2+(b-t)^2)/2>0\).
If \(\tau=1/5\), (2) gives \(V=(x-5\mu)^3\), impossible.
If \(\tau=-1/5\), (2) gives
\(S=-9\mu,\ P=45\mu^2/2,\ Q_0=-25\mu^3/2\), hence
\(V(-5\mu)=0\). Differentiating (1) gives
\[
             \lambda F=x[(1/5+2\tau)V-(\tau x-\mu)V'] .
\tag{3}
\]
It would follow that \(F(-5\mu)=0\), contrary to the live
first-three \(F\) evaluations. Thus
\(\mu,\lambda,10\tau+2\) are all nonzero. At this stage
\(\tau=0\) has not been discarded.

Put \(k=10/[3(10\tau+2)]\) and
\[
 \ell_2=\tfrac12k\lambda x^2+2k\lambda\mu x+2k\mu^2 .
\]
There is an exact identity, including at \(\tau=0\),
\[
       B_2-\ell_2F=k(x+2\mu)\,x(\tau x-\mu)V .
\tag{4}
\]
To check it by differentiation, use
\(\ell_2'=k\lambda(x+2\mu)\) and (3) to cancel the
\(V'\) terms. The remaining coefficient on \(V\) is
\(\ell_2+kx(\tau x-\mu)+k(x+2\mu)[(1/5+4\tau)x-\mu]\).
Its quadratic coefficient is \(k(3/5+3\tau)=1\), its
linear and constant coefficients are zero, and the
original primitives vanish at zero. This proves (4)
without a limiting argument or division by \(\tau\).
In particular the sole root \(-\mu/\lambda\) of \(\ell_1\)
has \(\ell_2\)-value \(k\mu^2/(2\lambda)\ne0\).

By the degree-four and degree-five genuine caps, (1) and
(4) identify the **global** projected primitive multipliers
for \(xV,x^2 V\) as \(\kappa\ell_1,\kappa\ell_2\): their
agreement at the first three nonzero heads determines
an affine and a quadratic polynomial respectively.
No fourth witness has been used to determine them.

## 2. Transport to the fourth without assuming away retained origins

Both anchored inputs \(\beta xV,\beta x^2 V\) vanish through
the strict fourth prefix, including every retained origin,
repeat and zero-base row. Thus throughout that prefix
their two primitive laws, (1) and (4) imply
\[
                   \ell_1(X)u=\ell_2(X)u=0,\qquad
                   u=N'(\beta V)=\beta F+\kappa h .
\]
Indeed at a scalar-live row the extra residuals are zero
because its label is a root of \(V\) or zero; at a
scalar-zero row the residuals are multiplied by zero.
Since the two multipliers have no common root, \(u\) is
zero throughout that strict prefix. This permits nonzero
original or retained weights at zero: it is the **advance**
that has been proved zero.

The fourth diagonal \(\Delta_d=0\) follows from
\(K_{N'}(\beta xV)=0\), since the anchored input is zero
strictly before it and nonzero at its own node \(d\).
In the strict prefix before that row \(\beta V\) is
supported only at reflected zero, and \(u\) is zero.
Using \(K_{N'}(\beta V)=0\) at the fourth now gives
\(d\,u_{i_d}=0\): the \(N'X(\beta V)\) read is zero
(previous zeros of \(X\) on that input, and its own
zero diagonal) and the \(N'u\) read is zero too.
So the fourth has the \(F\) ratio, and its \(xV\) primitive
law forces \(B_1(d)=\ell_1(d)F(d)\).
Equation (1) and \(dV(d)\ne0\) then give \(\tau d=\mu\).
This earns \(\tau\ne0\) and \(d=\mu/\tau\) as the
**actual** fourth clock. In particular the \(\tau=0\)
possibility is excluded by the physical fourth read,
not by a parametrization guess.

Normalize to the actual \(d=1\) in the numerical
polynomial identities only, scaling \(X,N'\) together.
Then \(m=\mu_{\rm normalized}=\tau=z/10\),
\(\ell_1=2(2-z)x/5+m\). Equation (2) is exactly the
[fourth scalar family](../dirk14-width-twenty-low-nineteen-fourth-double-collision-fourth-scalar-family/README.md#2-affine-primitive-fit-and-all-denominator-guards)
including \(z<2/3\) by the real distinctness of the
three roots, and \(z,2-z,z+2\ne0\).
In this normalization put
\[
 \alpha=z/[3(z+2)],\qquad \omega=z^2/[15(z+2)] .
\]
Equation (4) becomes
\(B_2=\ell_2 F+(\alpha x+\omega)x(x-1)V\).

## 3. Generic fifth closure with no new primitive multiplier

Set \(w=\beta V,\ w_4=\beta P_4=(X-1)w,\ P_4=(x-1)V\).
Write \(u=N'w,\ u_4=N'w_4\), and set
\(L_4=\ell_1-1,\ L_5=\ell_2-\ell_1\).
By linearity of the genuinely fitted primitives we have
\[
\begin{split}
 u&=\beta F+\kappa h,\\
 u_4&=\beta JP_4+\kappa h L_4,\\
 N'(Xw_4)&=\beta J(xP_4)+\kappa h L_5,
\end{split}
\]
and \(K_{N'}(w)=K_{N'}(w_4)=0\) by the two previous
commutator identities. Also, with \(H(x)=x P_4(x)\),
\[
 JP_4=L_4 F+mH,\quad J(xP_4)=L_5 F+n(x)H,\quad
 n(x)=\alpha x+\omega-m .
\tag{5}
\]

Throughout the **strict fifth** prefix each proper
scalar-live label is \(a,b,t,1\), and all other scalar-live
labels are zero. Thus \(w_4\) there is supported only at zero,
and \(Xw_4\) is zero through this prefix regardless of its
retained origin weights. Also \(\beta H(X)=0\) there.
Equation (5) and the three actual fits imply
\(u_4=L_4(X)u,\ L_5(X)u=0\) there.

Suppose \(z\ne-2/3\). The only possible common root of
\(L_4,L_5\) is at \(z=-2/3,\ x=1\), as shown by
[the exact multiplier evaluation](../dirk14-width-twenty-low-nineteen-fourth-double-collision-visible-cubic-fifth/README.md#1-two-exact-primitive-fits-and-literal-fifth-prefix-support).
If \(u\ne0\) first occurs on a strict-prefix row of clock
\(\rho\), then \(L_5(\rho)=0,\ u_4\ne0\) there and both
advances vanish on its strict past. The actual zero
commutator on \(w_4\) forces \(\Delta=\rho\), since
\(Xw_4\) is zero through that row. The commutator on \(w\)
then implies that \(N'Xw\) is zero at that row.
Thus \(u_4=N'Xw-u=-u\) there and \(L_4(\rho)=-1\).
Equivalently \(\ell_1(\rho)=0\), and then \(L_5(\rho)=0\)
forces \(\ell_2(\rho)=0\), contrary to §1.
Hence \(u=u_4=0\) strictly before the fifth. This includes all
possible repeated proper labels, head-only rows and retained
origins, with no assertion that the fifth itself is explicit.

Let \(e\) be the actual fifth distinct proper witness, and
write \(\Delta\) for its actual projected diagonal,
\(q=e-\Delta,\ H_e=e(e-1)V(e)\ne0,\ U_e=u_{i_e}/\beta_{i_e}\).
Here \(\beta_{i_e}\ne0\) and the displayed factors of \(H_e\)
are nonzero by distinct proper labels. The exact reads at
\(i_e\) are
\[
 (q-\ell_1(e))U_e=mH_e,\qquad
 q(q-1)U_e=\Delta H_e,\qquad
 \Delta H_e=L_5(e)U_e+n(e)H_e .
\tag{6}
\]
For the first, the \(w\) commutator reads
\(q u_{i_e}=(N'Xw)_{i_e}=u_{i_e}+u_{4,i_e}\), since
preceding \(u\) is zero. Substitute the \(u_4\) fit from (5).
For the second, the \(w_4\) commutator similarly reads
\(q u_{4,i_e}=(N'Xw_4)_{i_e}=\Delta\beta_{i_e} H_e\),
the last equality using the strict zero history of
\(Xw_4\). Now substitute \(u_{4,i_e}=(q-1)u_{i_e}\).
For the third, that very same numeric read of \(Xw_4\)
is the last fitted primitive in (5). Thus all three reads
are paid in degrees at most five.

Because \(mH_e\ne0\), (6) earns \(U_e\ne0\) and
\(H_e/U_e=(q-\ell_1(e))/m\). The first two reads give
\((e-q)(q-\ell_1(e))=m q(q-1)\).
Combining the other two gives
\(m[q(q-1)-L_5(e)]=n(e)(q-\ell_1(e))\).
Substitute the exact fitted coefficients to obtain
\[
\begin{split}
 (10+z)q^2-[(18-4z)e+2z]q+(8-4z)e^2+ze&=0,\\
 3(z+2)q^2-(10e+2z)q+2(2-z)e^2+ze&=0 .
\end{split}
\]
For the second substitution specifically,
\(1+n(e)/m=(10e+2z)/[3(z+2)]\) and
\((1+n(e)/m)\ell_1(e)-\ell_2(e)
=[2(2-z)e^2+ze]/[3(z+2)]\).
There is no division by \(q,\Delta,h_{i_e}\), or by a clock
that could be zero. The difference of these equations is
\(2(2-z)(q-e)^2=0\). Thus \(q=e\); the second equation
now gives \(z e(e-1)=0\), impossible.

## 4. Exact remaining exception

At \(z=-2/3\) the preceding first-nonzero argument can
fail exactly at clock \(1\), the common root of \(L_4,L_5\).
If \(u\) were zero throughout the strict fifth prefix, the
same (6) and square would give a contradiction even at
this parameter. Thus a survivor must have a first nonzero
\(u\) on that prefix at clock \(1\), at a later actual raw
than the fourth witness, whose \(u\) was zero by §2.
This is an unequal \(F\) ratio or head-only fourth-clock row.
Subsequent \(u\) can only be supported at \(1\) or \(1/15\)
by the factorization \(L_5=(15x-1)L_4/12\);
we do not assume away either slot or further retained zeros.
No claim is made about this exceptional branch or an
origin before the third. This is a written exact proof;
no new arithmetic or Lean run is used.
