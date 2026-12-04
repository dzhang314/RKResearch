# At least one additional doubled-clock peer occurs by original stage seven

**Theorem.** In the remaining real width-nineteen ordinary ERK12
aligned, late-surplus, full-spread, one-escape four/three chart,
at least one of the two additional nondirty doubled-clock peers
occurs at an original stage \(k\le7\). If neither 4,5 nor the
equal-clock 6,7 pair is doubled, then \(c_6\ne c_7\) and this
earlier peer is in \(\{3,6,7\}\). The other peer need not yet
have been located. This statement covers both stationary and
nonstationary backward defects; the unrestricted interval is unchanged.

Suppose instead neither peer occurs through 7. Then 4,5 cannot
be doubled. Their nonscored member is the unique nonmodel donor
and the other is a scored model row. Physical 3,6,7 are all
scored at distinct model clocks. The actual honest proper failure
is 10 or 11 by the [ninth-position exclusion](../erk12-nineteen-late-surplus-four-three-no-ninth-witness/README.md).
Hence each of 8 and 9 must be either model or doubled, and 10 is
honest, model or doubled until the two peers have both been used.

## Four inputs supported beyond seven

Use \(s=c_3,\ x=c/s,\ A_0=A/s,\ V=w/\rho(s)\),
\(P(X)=\rho(sX)/\rho(s)\), \(H=X^2(2-X)\) and \(J=P-H\).
The fixed abscissae of the doubled and other failures are
\(\beta,\epsilon\); put \(D=\beta/s,\ E=\epsilon/s\). Use
\(W=A_0((x-1)V)\), \(W_0=-X^3(3X^2-15X+20)/12\) and
\(W_1=(14-3X^2-3X)/12\).
The three distinct \(1,S=x_6,R=x_7\) are precisely the roots of
\(J\), with \(P\) nonzero there and at 2.
On model rows \(W=VL(x)\), with \(L\) the quadratic interpolating
\(h(X)=-X+4/3+1/[3(X-2)]\) at these three nodes, because their
full invariant read is zero. The actual same-clock rows 4 and 5
give \(V_4=-4,\ V_5\ne-4,\ W_4=0,\ W_5=-(4+V_5)/3\).
Whichever member is model, this forces
\[
 \begin{aligned}
  L&=-X+4/3+\frac{1-J(X)/P(2)}{3(X-2)},\\
  L(2)&=-\frac{4+P(2)}{3P(2)},\qquad P'(2)+P(2)=0 .
 \end{aligned}
\]
The second equality follows by evaluating the first derivative
of the numerator at 2 and comparing these two values of \(L(2)\).
Thus \(s\rho'(2s)+\rho(2s)=0\), a fixed cubic for \(s\).
These are the [harmonic first-seven identities](../erk12-nineteen-late-surplus-four-three-rigid-tail-exclusion/README.md);
they use no assumptions on the first later doubled amplitude.
Write \(U_0=W-VL(x)\). On the nonmodel member \(j\) of the 4,5
pair,
\[
          (U_0)_j=-4[P(2)-V_j]/[3P(2)] .                          \tag{1}
\]
If 5 is model this follows by evaluating at 4. If 4 is model,
then \(P(2)=-4,\ L(2)=0\) and it follows by evaluating at 5.

For \(N\in X\mathcal P_4(X)\) take the quadratic \(M_N\equiv-N/P
\pmod J\), and impose \(M_N(2)=-N(2)/P(2)\). The genuine
grade-at-most-five input
\[
         z_N=N(x)+V M_N(x)+\lambda_N U_0+\gamma_N d_f,\qquad
                          \lambda_N=3N(2)/4 ,
\]
is then zero on 1--7: the three harmonic model sites cancel by
the congruence, the model member of 4,5 cancels by the condition
at 2, and (1) cancels the other member. The origin is zero and
\(\gamma_N\) cancels dirty row 2. Use the four input polynomials
from this kernel specified in the replay below.

Put \(I_N(X)=\int_0^X N(z)\,dz\).
At model sites the true input primitive is \(I_N(x)+P(x)C_N(x)\),
where \(C_N\) is degree at most three and determined by
\(C_N\equiv-I_N/P\pmod J,\ C_N(2)=-I_N(2)/P(2)\).
Indeed all four differently labelled model rows through 7 give
these actual zero primitive evaluations, and the true primitive
error belongs to \(V\mathcal P_3+\langle d_f,U_0,xU_0\rangle\).
Its model values are therefore \((X-2)J(X)Y_N(X)\), where
\[
             Y_N(X)=\frac{I_N(X)+P(X)C_N(X)}{(X-2)J(X)}
\]
has degree at most two. The factor \((X-2)J(X)\) is nonzero on
every later model stage used here because they are scored at
new, distinct numerical clocks.

## Force the two doubled amplitudes without assuming their values

Each of the following columns collects the four entries indexed
by the four inputs:
\[
 \begin{aligned}
 A&=(N(D)+\lambda_N W_0(D))_N,&
 B&=(M_N(D)+\lambda_N[W_1(D)-L(D)])_N,\\
 I&=(I_N(D))_N,& C&=(C_N(D))_N .
 \end{aligned}
\]
These four **columns of evaluations** (written here as \(A,B,I,C\))
are not the original tableau matrix or ordinary weights.
At every doubled site the actual primitive vector is exactly
\(I+V_i C+(U_0)_i T\) for a single as-yet unknown four-vector
\(T\): the numerical clock is fixed and these sites are nondirty.
At the first possible doubled site, physical 8, the actual
[driving formula](../erk12-nineteen-nonneutral-four-three-pure-six-zero-path/README.md)
gives \(W_8=W_0(D)+W_1(D)V_8\); no predecessor through 7
has a nonzero driving input. Thus the four inputs at 8 would
be \(A+V_8 B\).

The first exact gate below shows \(Y(X)\notin\operatorname{span}(A,B)\)
for every possible new model clock \(X\). In particular 8 cannot
be model (its true primitive vector is zero); after 8 is doubled,
9 cannot be model either (its only source would be the column
\(A+V_8 B\)). Thus the two distinct amplitudes necessarily occur
at **8 and 9** in this putative chart.

The numerical columns \(B,I,C\) are independent by the checked
three-row determinant below. Put \(v=V_8\), \(u=(U_0)_8\).
From strictness \(I+vC+uT=0\), so \(u\ne0\).
Write \(r=(A_0)_{98}\). The actual primitive at 9 gives
\[
       r(A+vB)=(1-(U_0)_9/u)I+
                         (V_9-v(U_0)_9/u)C.                       \tag{2}
\]
If \(r=0\), independence of \(I,C\) would first give
\((U_0)_9=u\) and then \(V_9=v\), impossible. Consequently
there are scalars \(g,d\) such that
\[
               A+vB=gI+dC.
\]
The three-by-three system in \(v,g,d\) from the first three
entries is invertible on every fixed input. We solve only its
necessary equations; even if the fourth had been inconsistent
that case would already be impossible.
Equation (2) yields
\[
       (U_0)_9=u(1-rg),\qquad V_9=v+r(d-gv).
\]
The last factor \(d-gv\) is nonzero since \(V_9\ne v\).
On the nondirty doubled fibre \(U_0=kV(V-P(D))\) for one
nonzero \(k\): the true square lies on its single accessory line
and more than three distinct doubled amplitudes force that line
to be nonzero, while \(U_0\) generates the grade-five accessory.
Now substitute the two equations above in this square relation
at 8 and 9 and cancel \(V_9-v\). This uniquely recovers
\[
 V_9=P(D)-v-\frac{g\,v(v-P(D))}{d-gv},\qquad
      u=W_0(D)+(W_1(D)-L(D))v .                                  \tag{3}
\]
The input columns \(z_8,z_9\) are thus known: use \(z_8=A+vB\) and
\((z_9)_N=N(D)+V_9M_N(D)+\lambda_N u(1-gr)\), with
\(r=(V_9-v)/(d-gv)\). In particular neither an independent tap
for each input nor a fitted cubic model at a nonmodel peer was used.

## The tenth original row has no remaining role

If 10 is honest, \((I_N(E))_N\) must lie in
\(\operatorname{span}(z_8,z_9)\); the first three coordinates
give a certified nonzero determinant. If it is model,
\(Y(X)\in\operatorname{span}(z_8,z_9)\), excluded by another
nonzero quadratic resultant. Having already used both extra
doubled peers at 8,9, these are all possible roles for 10.
This proves the claimed global first-peer cutoff.

For both polynomial span tests take the determinants of the
four three-row minors of the columns \(Y(X),u,v\), at the
specified pair \(u,v\). The first minor and the sum of the other
three have nonzero homogeneous quadratic resultant.
The finite arithmetic works over the entire algebra of the
20 ordered distinct fixed-root pairs and the three roots of
\(s\rho'(2s)+\rho(2s)\), 60 algebraic multiplicities in all.
It checks all divisions (including \(J\)-division and interpolation),
the membership minors, the two homogeneous resultants, and the
honest scalar obstruction at two split good primes. The finite
free unit-norm transfer is the one in the
[earlier parameter certificate](../erk12-nineteen-late-surplus-four-three-no-ninth-witness/README.md).
Nonreal critical roots or extraneous numerical configurations need
not be dropped: none is lost in the exact calculation, and no
stage of the alleged tableau is replaced by one over a finite field.
No unrestricted lower-bound increase or Lean-native certificate
is asserted.
