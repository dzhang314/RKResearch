# In a multiclock two-escape core the quadratic is a line and the cubic escapes

**Theorem.** Retain the real nineteen-stage ordinary ERK12 aligned
full-spread chart
\[
 bA=b(I-C),\quad (f_5,f_6)=(5,7),\quad F_6=F_5+CF_5,\quad
 W=L_5=\operatorname{Ann}E_6,\quad \dim(W+WC)=7 ,
\]
with multiclock \(h=2b(I-C)A-b(I-C)^2\). Then necessarily:
* The invariant pure core is \(U=\mathbb R d\), where
  \(d=Ac-c^{\odot2}/2\). Its nonzero entries have a single
  clock \(\theta=c_2\ne0\) and amplitude \(d_2=-\theta^2/2\);
  there are at most two physical nonzero entries of \(d\).
* The genuinely escaping cubic is \(v=Ad\notin U\).
  With \(P_j=\mathbb R[X]_{\le j}\) and the actual fifth-grade
  head \(w=A((C-c_3I)v)\),
  \[
     F_3=\langle d,v\rangle,\quad F_4=\mathbb R d+vP_1(C),\quad
     F_5=\mathbb R d+vP_2(C)+\mathbb R w,\quad
     F_6=\mathbb R d+vP_3(C)+wP_1(C).
  \]
  The displayed dimensions are exact direct sums. Further,
  \(d^2=d_2d,\ d\odot v=0\), and the literal first five have
  \(t=c_3\ne0,\ c_4=c_5=2t,\ v_3=-\theta t^2/4,\ 
  v_4=-4v_3,\ v_5\ne v_4,\ A_{54}\ne0,\ Av=(tI-C)v\).
* Write the genuine pure square and terminal marker
  \[
     v^2=v R_3(c)+w Q_1(c),\qquad
     F(c)-e_{19}=a d+v M_3(c)+w N_1(c)
  \]
  where \(F(X)=XD_5(X)\) and subscripts bound polynomial degree.
  Write the genuine row products, for a complement
  \(\sigma\) in \(W=hP_3(C)\oplus\mathbb R\sigma\), as
  \[
    Bv=h P_1(c),\qquad h\odot v=h G_3(c)+\lambda\sigma,\qquad
    Bw=h S_3(c)+\mu\sigma .
  \]
  Then the exact **polynomial identities**
  \[
         \lambda P_1=\mu Q_1,\qquad
         P_1(G_3-R_3)=S_3 Q_1
  \]
  hold. Here \(P_1\) in a product denotes an actual affine
  polynomial, not the polynomial space.
  If either \(\lambda\ne0\) or \(\mu\ne0\), physical stage 2
  is the only nonorigin coordinate with both \(b_i=h_i=0\),
  and \(d=d_2e_2\).
  If \(\lambda=\mu=0,\ Bv\ne0\), the active cubic fit
  \(G_3\) is nonzero and divides the fixed-polynomial product
  \(F P_1\) over the real field:
  \[
                    F P_1=G_3(M_3P_1+S_3N_1).
  \]
  This identity is obtained without assuming ordinary
  coefficient signs or that all active clocks are singleton.

These are structural necessities, not an exclusion of the
remaining core chart. The unrestricted real ERK12 interval
remains **19--20**. No new native Lean certificate is asserted.

## 1. The invariant core has exactly one dimension

Use true grade equal to rooted size minus one. The
[complete noncore exclusion](../erk12-nineteen-aligned-five-seven-two-escape-noncore-complete/README.md)
makes \(d\in U\), and the
[two-escape structure theorem](../erk12-nineteen-aligned-five-seven-two-escape-structure/README.md)
supplies \(\dim U\le3,\ U\subset F_5,\ Bd=h\odot d=0\),
the exact flag \(E_8=\operatorname{Ann}(hP_1(C))\), and zero
invariant adjoint core \(K=0\).

The [width-eighteen floor](../erk12-eighteen-real-coverage-join/PROOF.md)
forbids any duplicate padded physical row. In particular
\(c_2\ne0,\ d_2=-c_2^2/2\ne0\) and \(v_2=(Ad)_2=0\).
As in the generic first-three argument, \(f_3\ge2\):
otherwise \(Cd,Ad\) both lie in \(\mathbb R d\), so \(d\)
is on \(c_2\) and \(Ad=0\) by its second read. This forces
\(A_{32}=0\), and the true \(d_3=-c_3^2/2\) makes row 3
an origin or row 2 duplicate.

The kernel of \(C:F_5\to F_6/F_5\) has dimension
\(5-(7-5)=3\), so \(f_4\le3\) by the genuine marking inclusion.
If \(f_4=f_3\), the equal space is invariant under \(C\), contrary
to the [general invariant-intermediate Hermite lemma](../erk12-eighteen-two-ghost-f6seven-k2-complete/README.md#1-the-small-clock-spread-would-contain-an-invariant-forward-intermediate)
at \(n=4\), which requires a gain of at least two. That lemma
also forbids invariant \(F_4\) when \(f_4-f_3\le1\). We have
therefore proved \(f_3=2,\ f_4=3\) and noninvariance of \(F_4\).

There are at most three active clocks of the invariant \(d\).
If there were three, its genuine marks \(d,Cd,C^2d\) would
span \(F_4\), already invariant, which is impossible.
If there were two, \(F_3=\langle d,Cd\rangle\) would be
invariant within \(U\). The true square \(d^2\in F_4\)
is supported on those same two clocks; its \(C\)-mark is
still in \(F_6\), so its localizations and hence \(d^2\)
lie in \(U\). If \(d^2\notin F_3\), \(F_4\) would be the
three-dimensional \(U\), impossible. Thus \(d^2\in F_3\);
the [invariant cubic two-space first-five theorem](../erk-invariant-rank-two-first-five/README.md)
then gives a duplicate. Hence \(d\) has one active clock,
necessarily \(\theta=c_2\).

Now \(v=Ad\) is not a multiple of \(d\), by the same
first-three argument as above, so \(F_3=\langle d,v\rangle\).
Suppose \(v\in U\). If \(F_3\) were noninvariant, its clock
spread in \(F_4\cap U\) would already fill dimension three
and make \(F_4=U\), impossible. Hence \(F_3\) would be invariant.
The localized \(d^2\in F_4\) belongs to \(U\) and must be
in \(F_3\) (otherwise \(F_4=U\) again). The same first-five
theorem gives a duplicate. Consequently \(v\notin U\).

Consider the quotient by the invariant \(U\). The four
vectors \(v,Cv,C^2v,C^3v\) lie in \(F_6\); their classes
are independent. In fact a first dependence would make
the span of their earlier classes invariant under the
induced \(C\), whose inverse image inside \(F_6\) together
with \(U\) would be an invariant pure superspace containing
\(v\), contrary to maximality of \(U\). Thus \(F_5/U\)
contains three independent \(v\)-marks, forcing
\(\dim U\le2\). If \(\dim U=2\), \(F_5/U\) would equal
their three-dimensional span. Its clock spread would
equal \(F_6/U\) by full spread but have only dimension four,
whereas the latter has dimension five. This contradiction
proves \(U=\mathbb R d\).

The genuine grade-four square and grade-five product
\(d^2,d\odot v\) are localized at \(\theta\); since they
belong to \(F_6\), they lie in \(U=\mathbb R d\).
Their physical second reads give \(d^2=d_2d\) and
\(d\odot v=0\). This proves the constant nonzero dirty
amplitude on the literal support of \(d\).
The four independent quotient marks give
\(F_4=\mathbb R d+vP_1(C)\).
The rank-five \(F_5\) has precisely one further direction
besides \(\mathbb R d+vP_2(C)\); its clock spread with
the lower directions fills rank seven.

## 2. The genuine first-five reserve and choice of the second head

For completeness the initial scalar inputs to the prior
first-five proof are forced without any one-escape
hypothesis. Put \(t=c_3\). If \(d_3\ne0\), then
\(d_3=d_2,\ c_3=\theta\), and the exact quadratic
primitive gives \(A_{32}=0\), a duplicate. If \(c_3=0\),
the same primitive with \(d_3=0\) makes it an origin
duplicate. Hence \(t\ne0,\ d_3=0\),
\(A_{32}=t^2/(2\theta)\), and \(v_3=-\theta t^2/4\ne0\).

The exact grade-three and grade-four primitive discrepancies
have the form
\[
\begin{split}
 Ac^2&=c^3/3+(2\theta/3)d+
                   \frac{4t-6\theta}{3\theta}v,\\
 Ac^3&=c^4/4+(\theta^2/2)d+\ell(c)v,\qquad\deg\ell\le1 .
\end{split}
\]
The coefficients follow by the physical second and third
reads. Also \(Av=\alpha(C-tI)v\) in \(F_4\):
its second read removes the \(d\)-coefficient and its
third removes the constant relative to \(c_3=t\).
These arguments do not use an invariant higher core.
All lower hypotheses of sections 1 and 2 of the
[actual first-five arithmetic](../erk12-nineteen-nonneutral-four-three-first-six/README.md)
are now proved. Those two sections use exactly the
displayed low primitive equations, \(d\odot v=0\), the
constant nonzero \(d\)-amplitude and no duplicates.
They first force \(A_{43}\ne0,\ d_4=0\) and
then, from the two cleared physical fifth-row equations,
\(d_5=0,\ c_4=c_5=2t,\ v_4=-4v_3,\ v_5\ne v_4\),
\(A_{54}\ne0,\ \alpha=-1\).
No claim from its subsequent sixth-row or global head
calculation is imported.

Thus the genuine grade-five vector
\(w=A((C-tI)v)\) is zero at physical 1 through 4 and
has \(w_5=t A_{54}v_4\ne0\) by strictness. At the literal
same-clock clean peers 4 and 5, every vector in
\(\mathbb R d+vP_2\) has a read proportional to \(v\),
but \(w\) does not. This choice is therefore a genuine
fifth-grade complement; full spread and its rank prove
\[
 F_5=\mathbb R d\oplus vP_2\oplus\mathbb Rw,\qquad
 F_6=\mathbb R d\oplus vP_3\oplus wP_1 .
\]
The local \(E_6\) rank at **every** numerical fibre is
full because the local annihilator would belong to
\(K=0\). On any actual dirty peer at clock \(\theta\)
the column features \(1,d,v,w\) reduce to \(1,w\).
Thus at most two physical \(d\)-peers occur. If there
are two, the later has \(w\ne0\) since \(w_2=0\).
In this case the two affine coefficients \(Q_1,N_1\)
of the theorem's pure square and marker both vanish
at \(\theta\): compare the two actual dirty values.
An affine coefficient is allowed to be identically zero.

## 3. The cubic quadratic product and the two possible adjoint images

The pure square \(v^2\) is genuinely grade six, so its
representation in the last displayed \(F_6\) is exact.
Its second read is zero, while \(v_2=w_2=0,d_2\ne0\);
therefore its \(d\)-coefficient vanishes, giving
\(v^2=vR_3+wQ_1\).
The genuine terminal marker \(F(c)-e_{19}\in F_6\) has
the stated representation with \(a=F(\theta)/d_2\),
where \(F=XD_5\).

All three row products are genuine in their stated spaces:
the true total grade tests \(3+8=11,\ 2+3+6=11,\ 5+6=11\)
give respectively \(Bv\in L_3=hP_1(C)\),
\(h\odot v\in W,\ Bw\in W\). From commutation with \(C\)
it follows that
\[
 B(v^2)=(Bv)\odot v
        =hP_1 G_3+\lambda\sigma P_1.
\]
The pure-square representation gives independently
\[
              B(v^2)=h(P_1R_3+S_3Q_1)+\mu\sigma Q_1 .
\]
Since \(W+WC=hP_4(C)\oplus\sigma P_1(C)\) is an actual
direct sum with all seven indicated marks independent,
these identities imply the two asserted polynomial
coefficient identities, not just equalities on occupied
clocks.

Suppose \(\lambda\) or \(\mu\) is nonzero. At any
nonorigin physical coordinate where \(b_i=h_i=0\),
the corresponding identity for \(h\odot v\) or \(Bw\)
forces \(\sigma_i=0\). Its literal axis therefore
belongs to \(E_6=\operatorname{Ann}W\).
It is genuinely pure: the ordinary moments through
degree five of its true scalar model \(p\) vanish because
the actual axis is raw (\(B e_i=0\)); its origin read
gives \(p(0)=0\), so writing \(p=XR\) yields
\(\int_0^1 XR^2=0\), hence \(p=0\).
This axis is localized, and therefore belongs to
\(U=\mathbb R d\). But \(d_2\ne0\), and stage 2
is itself raw and quiet by \(Bd=h\odot d=0\).
Thus stage 2 is the sole such nonorigin physical
coordinate, and \(d=d_2e_2\). No assumption about the
ordinary origin weight was used.

## 4. A fixed cubic identity when both complementary coefficients vanish

Now \(\lambda=\mu=0\), and suppose \(Bv\ne0\).
The actual affine polynomial \(P_1\) is nonzero. At each
\(h\)-active coordinate of clock \(z\) with \(P_1(z)\ne0\),
the three true product relations give
\[
           v_i=G_3(z)\ne0,\qquad b_i\ne0,\qquad
           w_i=\frac{G_3(z)S_3(z)}{P_1(z)} .
\]
The displayed denominators follow directly from
\(b_i v_i=h_i P_1(z)\), not an assumed living census.
Also \(d_i=0\) since \(h\odot d=0\).
Two \(h\)-active peers at such a clock would have the
same \(1,d,v,w\) features, hence a nonzero localized
annihilator of \(E_6\), impossible by \(K=0\).
Thus these are individually nonzero singleton pools of \(h\).

The genuine multiclock flag entails at least five active
labels, so omitting at most one root of the affine \(P_1\)
leaves a nonzero pool. The ten true zero scalar moments of
\(h\) through degree nine require at least eleven distinct
nonzero pools by Vandermonde. In particular at least ten
distinct active labels have \(P_1(z)\ne0\).
The actual terminal is \(h\)-silent, so at each of these
original nonterminal readings the marker and the three
product identities give
\[
         F(z)P_1(z)
                =G_3(z)\big(M_3(z)P_1(z)+S_3(z)N_1(z)\big).
\]
Both sides have degree at most seven. The ten distinct
clocks therefore give equality as real polynomials.
The fit \(G_3\) is nonzero at each of these actual
readings, and consequently is a divisor of \(FP_1\).
The exceptional root of \(P_1\), possible repeated
\(h\)-silent peers, and ordinary-zero origin variations
are all retained.

This narrows the remaining multiclock core chart to
explicitly stated product cases. The argument is a
written structural theorem reusing the exact prior
first-five and invariant-intermediate proofs; no new
arithmetic or numerical parameter search is required.
