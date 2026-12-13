# The regular eighth-clean tie has a proper sixth donor and nonconstant \(m\)

**Exact scope.** Use the original real ordinary width-twenty DIRK14
tuple \((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\), \(\dim U=0\),
\(f_5=3\), strict cyclic \(R\), hidden cubic, and the
[regular rank-nine trace](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-reduction/README.md)
where \(m\) in the actual \(M_2\) generator has no zero on \(R\).
The [actual eighth-clean tie](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-eighth-clean-tie/README.md)
is already necessary in that chart: actual \(a\) is physical 8,
\(a=c_7=c_8\) numerically, raw 7 is a proper live \(R\) donor,
\(\delta_7=\delta_8=0\), \(a-c_6=2\delta_6\), and all five
actual row-\(a\) taps into raws 3–7 are nonzero.
Its true inclusive order-seven prefix has \(D'_1=D'_2=0\).
We exclude **origin raw 6** and **constant \(m\)**. The genuinely
nonconstant regular case with a proper sixth donor remains open.

Use the parent scalings and actual omission of \(s\) for reads
only: normalize by the first retained proper clock, so raws
3,4,5 have proper distinct \(1,x,y\), respectively. Write
\(w=c_6\), \(\nu=(Ae_s)|_{\rm ret}\), \(K_T=CT-TC-T^2\),
\(q_0=X(X-1)(X-x)\), \(S=Jq_0\), \(q=(X-y)q_0\) and
\(G=\Delta\nu-S=-Tq_0\). Here \(\Delta\ne0\) and \(q,G\)
vanish through actual raw 5. Their true advance laws are
\[
       TG=R_1(C)G+\mu Cq,\qquad
       Tq=S_1(C)G+\mu Cq,\qquad
       -(C-yI)G-Tq+TG=0,                                  \tag{1}
\]
where \(S_1=R_1+y-X,\ R_1=(1+2\theta)X/5+B,\
B=-\theta y/5,\ \mu=\theta/10\), and
\[
  \theta=\frac{4x-x^2-1}{(2-x)(2x-1)},\qquad
  y=\frac{x(x+1)}{4x-x^2-1},\qquad \theta\ne0,1 .
\]
The formula for \(y\) is the first-three ratio in the regular
reduction; equivalently \(B=-x(x+1)/(5(2-x)(2x-1))\) from
the first-two affine fit, and the \(X^2\) coefficient in
\(SR_1-JS=\mu Xq\) gives \(B=-\theta y/5\).
No equality between physical donor rows has been used.

## 1. Raw 6 is not an origin peer

If \(w=0\), \(q\) is zero through 6 and \(G_6=\Delta\nu_6\ne0\)
by the actual live origin-peer guard. Thus \(Tq_6=0\) in (1)
gives \(S_1(0)=B+y=0\), hence \(\theta=5\) as \(y\ne0\).
The last (1) gives \(\delta_6=-y\), so the true tie
\(a-w=2\delta_6\) makes \(a=-2y\).
Clearing the known nonzero denominator in \(\theta=5\)
gives \(3x^2-7x+3=0\). Both real roots are positive,
and \(4x-x^2-1=5x/3\) on this equation. Therefore
\(y=3(x+1)/5>0\) and the normalized \(a<0\).

In the actual row-\(a\) scalar quadrature, test
\(X(X-a)(X-1)(X-x)(X-y)\), of degree five.
It vanishes at the actual \(O\), raws 3–5, the origin peer
6, and both actual raws at \(a\), 7 and 8.
The omitted raw \(s\) has actual clean-row tap \(A_{as}=0\),
so it contributes nothing even if its proper clock is not
a root. The true clean grade-seven flag gives scalar exactness
through degree six. But the polynomial is nonzero with fixed
sign on \((a,0)\): the three proper donor labels \(1,x,y\)
are all positive, whereas \(a<X<0\). Its integral from
0 to \(a\) is nonzero also with that reversed orientation.
This contradicts the actual quadrature. Thus 6 is proper.

## 2. The third adjoint is a nonzero exact five-node functional

For the true prefix through 8 normalize now by its endpoint
\(a\), writing \(\widehat A=A_{I,I}/a,\ \widehat b=A_{8,I}/a\),
and \(\widehat c=c_I/a\), with \(I=\{1,\ldots,8\}\).
We retain \(1,x,y,w,a\) for clocks in the earlier raw-3
units so the scalar fits (1) do not change.
Define the exact third adjoint of this prefix by
\[
 D'_3=\widehat A^{\mathsf T}
              (\widehat c^{\odot2}\odot \widehat b)
       -\tfrac13(1-\widehat c^{\odot3})\odot\widehat b .
\]
It annihilates the actual restricted \(E_3\). For a grade
at most three input with scalar model \(p\), the tested
writes have grades at most \(3+1+2=6\) and \(3+3=6\).
The true prefix order seven pays scalar pairings
\(\int_0^1 X^2 Jp(X)\,dX\) and
\(\int_0^1 (1-X^3)p(X)/3\,dX\), equal by Fubini.
The same identities apply to linear combinations of rooted
stage fields. There is no use of order eight.

The entries of \(D'_3\) at \(s,7,8\) are zero: respectively
\(e_s\in E_3\), and the actual zero diagonals at the two
terminal-clock raws with \(\widehat b_8=0\).
Let \(u=w/a\), \(d=\delta_6/a=(1-u)/2\).
At raw 6, subtract the true \(D'_2(6)=0\) from \(D'_3(6)\).
The row-7 contribution cancels since \(\widehat c_7=1\);
row 8 has zero output weight. Thus
\[
  D'_3(6)=\widehat b_6\left((u^2-u)d+
                      \frac{1-u^2}{2}-\frac{1-u^3}{3}\right)
          =\widehat b_6(1-u)^3/6\ne0 .
\]
Here \(\widehat b_6=A_{8,6}/a\ne0\), and \(u\ne1\)
by the distinct actual \(R\) clocks at 6 and 7.

The remaining possible support of \(D'_3\) is the literal
first and actual raws 3,4,5,6, at the five distinct labels
\(0,1,x,y,w\) in raw-3 units (6 is now proper).
Annihilation of degree at most three polynomials in
normalized units is the same after nonzero rescaling.
Consequently this nonzero functional is a scalar multiple
of the five-node barycentric weights \(1/H_5'(d)\), with
\(H_5(X)=X(X-1)(X-x)(X-y)(X-w)\).
This is the exact one-dimensional degree-three interpolation
annihilator on those five actual rows, not a condition on
the signs of the ordinary weights.

## 3. Constant \(m\) contradicts the actual proper raw-6 fit

Suppose \(m\) is constant. The true regular bands give
\(v\) proportional to the sixth head \(W\), and
\(F_6=\mathbb R e_s+v\mathcal P_3(C)\).
The actual clean output \(\widehat b\) kills the restricted
\(F_6\): an original advance of \(F_6\) is in \(F_7\) and
vanishes at the actual clean row. In particular it kills
\(C^2 A v\) and \((1-C^3)v\), with the corresponding
trivial nonzero scalings for \(\widehat A,\widehat C\):
\(Av\in F_5=\mathbb R e_s+v\mathcal P_1(C)\), so both
fields really lie in \(F_6\). Products of \(e_s\) by the
clock remain along that same actual axis.
The \(a\)-prefix advances restrict by triangularity, so
these two **actual clean-row** vanishing reads give
\((D'_3)^\mathsf T v=0\).
This extra fourth-head test is not inferred from general
order-seven Fubini. As \(Ae_s\in\mathbb R e_s+\mathbb R v\)
and \(D'_3(s)=0\), it gives \((D'_3)^\mathsf T\nu=0\) on
the retained coordinates.

Put \(R_* = G_6/q(w)\), with denominator nonzero since
proper \(w\) differs from the first three proper singleton
labels. On the five barycentric support rows,
\(\Delta\nu=S\) at \(0,1,x,y\) and
\(\Delta\nu_6=S(w)+R_*q(w)\).
The coefficient of degree four in \(S\) is \(1/4\),
and \(H_5'(w)=q(w)\). Thus the exact \(D'_3\) pair with
\(\Delta\nu\), after its common nonzero normalization is
removed, gives \(0=1/4+R_*\).

Return to the raw-3 units of (1). Since every \(q,G\)
input through 5 is zero in the actual retained array,
at raw 6 one has \(Tq_6=\delta_6 q(w)\) and
\(TG_6=\delta_6 G_6\), with no outside term from the omitted
stage. The identity \(K_Tq_0=0\), in its form as the
last of (1), now reads
\(\delta_6(1-R_*)=-(w-y)R_*\), so \(R_*=-1/4\)
gives \(\delta_6=(w-y)/5\).
The \(Tq\) law in (1) instead gives
\[
 \delta_6=R_* S_1(w)+\mu w
      =-\tfrac14\left(\tfrac{2\theta-4}{5}w+B+y\right)
                     +\tfrac{\theta}{10}w
      =w/5-(B+y)/4 .
\]
Comparison makes \(B+y=4y/5\).
Since \(B=-\theta y/5\) and \(y\ne0\), this forces
\(\theta=1\), contrary to the real guard
\(x^2-x+1\ne0\) in the first-three fit. Thus constant \(m\)
is impossible. A necessary condition for the remaining nonconstant case follows.

## 4. Necessary affine-root identity for the nonconstant survivor

There is also a genuine fourth-head value of the same adjoint
without assuming \(m\) is constant. Work in raw-3 units and
write \(\widetilde\nu=Ae_s\), so
\(\widetilde\nu=\kappa m(C)W+\gamma e_s\) in the regular pure
basis, \(\kappa\ne0\). The actual \(A\widetilde\nu\) is affine
times \(\widetilde\nu\) modulo the \(s\) axis. Its slope is
\(\theta/2\). To check it from the two actual reads, let
\(\sigma=c_s\) in these units. Original \(C(2)\) and the true
cubic give \(\sigma(\sigma-1)\nu_3=-1/6\) and
\[
   \delta_3=1/2-\sigma\nu_3,\qquad
   \delta_4=\frac{x(x-1)}{2(2x-1)},\qquad
   A_{43}=\frac{x^3}{2(2x-1)}-\sigma\nu_4 .
\]
Indeed subtracting the true clock-linear equation from the
quadratic one at 4 uses
\(\nu_4/\nu_3=x^3(2-x)/(2x-1)\).
The difference quotient of \(T\nu/\nu\) at \(1,x\) is then
\[
  \frac{x}{2(2x-1)}+\frac1{2(2-x)}=\frac{\theta}{2}.
\]
The original omitted column adds only a constant multiple
of \(\nu\), so this is also the full advance's slope.

Write \(\beta_k=A_{a,k}\) for the original row-\(a\) output in
these units, not the tableau's ordinary weight, and let
\(V_5=(X-a)H_5/X\), the five live donor hull.
The true \(W\)-moments of this row through degree three
give \(\beta_k W_k=\lambda/V_5'(c_k)\) on raws 3–7 with
\(\lambda\ne0\); hence
\(\beta^\mathsf T C^4W=\lambda\).
All other coordinates vanish in these pairings, since the
literal first and the clean have \(W=0\), and \(\beta_s=0\).
With \(m_1\) the affine slope, the moments of
\(\widetilde\nu\) through degree two vanish and its degree-three
moment is \(\kappa m_1\lambda\). The exact scaled-back
\(\mathcal D_3=a^4D'_3\) therefore satisfies
\[
             \mathcal D_3^\mathsf T\widetilde\nu
                  =(\theta/2+1/3)\kappa m_1\lambda .
\]
Here the advance term uses only the affine slope just computed
and the actual zero \(\beta_s\), not an increased order budget.

Its five-node multiplier is
\(\tau=\mathcal D_3(6)H_5'(w)=\beta_6(a-w)^3 q(w)/6\).
Using \(\beta_6W_6=\lambda/V_5'(w)\),
\(V_5'(w)=(w-a)W_3(w)\) and \(q(w)=wW_3(w)\), this becomes
\(\tau=-\lambda(a-w)^2w/(6W_6)\).
Its other expression on \(\widetilde\nu\) is
\(\tau(1/4+R_*)/\Delta\), as above.
Consequently, with the actual nonzero
\(F_w=S(w)+R_*q(w)=\Delta\nu_6=\Delta\kappa m(w)W_6\),
\[
        (3\theta+2)m_1 F_w
             =-(a-w)^2w(1/4+R_*)m(w).
\]
The last comparison in §3 rules out \(R_*=-1/4\) independently
of \(m\) once it is proposed; \(w,a-w,m(w)\) are nonzero in this
regular placement. Thus \(3\theta+2\ne0\) also, and the actual
affine root is necessarily
\[
          \rho=w+\frac{(3\theta+2)F_w}
                           {(a-w)^2w(1/4+R_*)}.
\]
This is a necessary scalar formula, not an exclusion of an
off-\(R\) root. The proper-sixth-donor, nonconstant regular
tie remains open. No numerical replay was run.
