# DIRK14 real width 19, M₄ f₅=3: the core-free two-dimensional forward core is impossible

**Branch closure only.** There is no real width-19 ordinary DIRK of
order 14 with the literal terminal-one C(2), full-E₁₁ M₄ flag,
\(f_4=2,\ f_5=3\), reverse local invariant dimension \(k=0\) and
forward local invariant dimension \(z=2\). The real width-19 stage
floor is not increased by this result alone; it does not exclude the
distinct \(k=0,z=1\) case, nonzero reverse cores, or other surpluses.

The previous
[anchored](../dirk14-m4-rank-three-corefree-anchored-quartic/README.md)
and
[omitted-root](../dirk14-m4-rank-three-corefree-omitted-clock/README.md)
packets reduce to a monic quartic \(P\mid D\), where \(D=L_7'/56\)
and \(L_j\) are shifted Legendre polynomials with \(L_j(1)=1\).
The two omitted roots are \(a,\tau\); \(i_a\) is the chronologically
first proper clean row. The
[head count](../dirk14-m4-rank-three-corefree-head-count/README.md)
gives nine, twelve, or thirteen distinct head labels; the
[exact five-prefix theorem](../dirk14-m4-rank-three-corefree-exactly-five-heads/README.md)
gives exactly five head labels outside \(\tau\) before \(i_a\).
We use both directions of causal chronology without treating the
reverse weighted matrix as a new RK method.

## 1. The paid forward cuts

Let \(Q(x)=(x-\tau)P(x)\), the monic quintic omitting \(a\).
Use the true grade-five clean contrast \(\Theta\), with model \(Q\)
and physical support the three clean sites \(0,a,1\). Write
\[
 T=J[xQ],\qquad S=J_1[(1-x)Q],\qquad H=L_6+L_7,
\]
where \(J\) integrates from zero and \(J_1 f(x)=\int_x^1 f\).
Both \(T,S\) have degree at most seven. Let \(\Omega\) be the monic
hull of the five true head labels outside \(\tau\) before \(i_a\).
Let \(L\) be the monic hull of the remaining head labels outside
\(\tau\), all chronologically after \(i_a\). Each off-\(\tau\) head
label has just one actual dirty head row. If \(m\) is total number
of head labels, then \(\deg L=m-6\), and the complete head hull is
\[
    H_*=(x-\tau)\Omega L.
\]
No \(P\)-root is a head label, and \(\tau\) is not a root of either
\(\Omega\) or \(L\).

The \(A e_{i_a}\) and commutator representations from the exact
five-prefix theorem, multiplying its first representation by
\(aQ(a)\), give the numerical-head polynomials
\[
      N=T+P U_3=\Omega A_2,\qquad
      M=H+P U_4=\Omega C_3,
\]
with subscripts degree caps. Here \(N\) represents the literal
\(A(C\Theta)\), since \(A e_s=0\), and \(M\) is the normalized
\(K_A(C\Theta)\) with nonzero scalar coefficient at \(i_a\).
On every \(P\)-root the equations reduce to \(N=T,\ M=H\).
At \(\tau\) the exact relative trace is
\[
 q_{\rm pool}(\tau) N(\tau)=g T(\tau),\qquad
 q_{\rm pool}(\tau) M(\tau)=g H(\tau),
 \qquad g=q_{\text{clean }\tau}\ne0 .
\]
This uses only the hidden \(\tau\) rows with nonzero \(q\), all
strictly earlier than \(i_a\); their signed total is allowed to
vanish. Thus on the five distinct fixed roots
\(\mathcal R=\mathrm{roots}(D)\setminus\{a\}\) we have
\[
    C_3(r)=A_2(r)H(r)/T(r),\qquad r\in\mathcal R ,
\]
and every required \(T(r)\) is nonzero by the fixed quintic
contacts. Since \(C_3\) has degree at most three, the leading
coefficient in interpolation through \(\mathcal R\) gives
\[
   \sum_{r\in\mathcal R}\frac{A_2(r)H(r)}{T(r)Q'(r)}=0. \tag{1}
\]

## 2. The paid reverse cut, with present and missing clean sites separated

Let \(\mathcal P\) be the subset of the four \(P\)-roots that have
an actual clean row. It has \(13-m\) labels. Put
\(P_T=\prod_{r\in\mathcal P}(x-r)\), \(P_U=P/P_T\).
For ordinary weights \(b\) and actual reverse head \(q\),
the known equality \(bw=qB_2(c)\) gives a degree-at-most-two
\(B_2\), with roots at \(\tau\) and at every label in \(\mathcal P\).
Write \(B_1=B_2/P_T\); when \(m=9\) this is simply zero
and \(P_U=1\).
The head-count theorem gives the exact pooled formulas
\[
  q_{\rm pool}(r)=\frac{\kappa}{(P_T H_*)'(r)}
       \quad (r\in\mathcal P\ \text{or a head label}),\qquad
  \delta_r=\frac{\kappa B_1(r)}{(P H_*)'(r)}
       \quad (r\in\mathrm{roots}(P H_*)),
\]
where \(\kappa\ne0\) and \(\delta\) is the signed difference of
ordinary and exact eight-node Lobatto pooled weights. The
second formula also holds when \(m=9\), with both sides zero.
At a missing \(P\)-root, \(\delta_r=-\beta_r\), where \(\beta_r\)
is its true positive Lobatto weight.

Consider the **actual** read \((b\odot(1-C)\Theta)^\top A\).
Its input is genuine grade six, of model \((1-x)Q\); the reverse
primitive and integration by parts give
\[
  (b\odot(1-C)\Theta)^\top A=(b\odot S(c))^\top+(q\odot R_5(c))^\top
\]
for a polynomial \(R_5\) of degree at most five. Indeed its
error belongs to \(M_7^0=qP_5(c)\); its terminal entry is zero
since \(A e_s=0\) and \(S(1)=0\). Numerically the left side
is a nonzero multiple of \(e_{i_a}^\top A\): the literal
origin has zero row, and the terminal input vanishes by \(1-C\).
Therefore the expression is zero on **all physical columns
strictly after \(i_a\)**, including the unique clean row at
\(\tau\) and every actual clean \(P\)-root row.

For any late off-\(\tau\) head label, its physical dirty row has
\(w=P(c)\), and its actual \(q\) is its nonzero pool (all other
physical rows at that same label are separate masks or
\(q\)-zero clean rows). Divide the preceding zero by that \(q\)
and multiply by \(P_U\) to conclude that
\[
 R_*=B_1 S+P_U R_5
\]
vanishes at every such late head label. For \(m=12,13\),
\(\deg B_1\le m-11\), \(\deg P_U=m-9\); for \(m=9\),
\(B_1=0,\ P_U=1\). Uniformly \(\deg R_*\le m-4\).
Hence \(R_*=L\,B\) for a polynomial \(B\) of degree at most two.

At a missing \(P\)-root \(r\) (\(P_U(r)=0\)), the signed
difference formula gives directly
\[
 R_*(r)=B_1(r)S(r)=-\beta_r P'(r)H_*(r)S(r)/\kappa .
\]
At a **present** \(P\)-root \(r\), write its actual weight
\(b_r=\beta_r+\delta_r\). It is the only possible weighted
row at its clock, and \(q_r\) is the nonzero pool; a separate
cubic mask at that clock has both \(b=q=0\). Causality at the
clean row gives \(R_5(r)=-b_r S(r)/q_r\). Substituting the
two pooled formulas and \(P'(r)=P_T'(r)P_U(r)\) yields the
same identity:
\[
 R_*(r)= [\delta_r-b_r] P'(r)H_*(r)S(r)/\kappa
        =-\beta_r P'(r)H_*(r)S(r)/\kappa .
\]
This does not require \(b_r\) itself to be nonzero or positive.

Since \(H_*=(x-\tau)\Omega L\), \(N=\Omega A_2\), and \(N=T\)
at each \(P\)-root, we obtain
\[
      \kappa A_2(r) B(r)=-\beta_r Q'(r)S(r)T(r)
          \qquad(r\in\mathrm{roots}(P)).
\]
At the exceptional clock, the actual single clean row has weight
\(\beta_\tau\), \(q=g\ne0\), and is later than \(i_a\); hence
\(R_5(\tau)=-\beta_\tau S(\tau)/g\).
Since \(B_1(\tau)=0\),
\(R_*(\tau)=-\beta_\tau P_U(\tau)S(\tau)/g\).
There is no division by a hidden-only \(q\)-pool. The forward
trace and full barycentric pool give
\[
 g=\frac{q_{\rm pool}(\tau)\Omega(\tau) A_2(\tau)}{T(\tau)}
   =\frac{\kappa A_2(\tau)}
             {P_T(\tau)L(\tau)T(\tau)} .
\]
All displayed divisors are nonzero as proved above. Substituting
into \(\kappa A_2(\tau)R_*(\tau)/L(\tau)\) gives the same formula
at \(\tau\), since \(Q'(\tau)=P(\tau)\). The two sides thus
agree at **all five** roots in \(\mathcal R\).

## 3. Fixed quartic divisibility contradicts the forward condition

Let \(F_a\) be the unique polynomial of degree at most four with
\[
 F_a(r)=-\beta_r Q'(r)S(r)T(r)\quad(r\in\mathcal R).
\]
It depends only on \(a\), not on which of the other roots was
\(\tau\), the actual head clocks, their chronology, or their
individual signed amplitudes. By the preceding identities and
degree at most four, \(\kappa A_2 B=F_a\) identically.
The exact replay shows \(\deg F_a=4\) for all six \(a\), so
both factors must be quadratic. Normalize \(A_2\) to its monic
form \(x^2+u x+v\). Condition (1) is homogeneous and becomes
\[
 \sigma_0 v+\sigma_1 u+\sigma_2=0,\qquad
 \sigma_j=\sum_{r\in\mathcal R}\frac{r^j H(r)}{T(r)Q'(r)} .
\]
The fixed \(\sigma_0\ne0\); substitute
\(v=-(\sigma_1 u+\sigma_2)/\sigma_0\).
For \(F_a(x)=\sum_{j=0}^4 f_j x^j\), actual
divisibility forces the two remainders to be zero:
\[
 f_0-f_2v+f_3uv+f_4(v^2-u^2v)=0,\qquad
 f_1-f_2u+f_3(u^2-v)+f_4(-u^3+2uv)=0 .
\]
Both are polynomials of degree at most three in \(u\).
They attain degree three after reduction and have nonzero
Sylvester determinant at both split places for every \(a\).
This contradiction closes the omitted-root pocket and hence
the specified \(k=0,z=2,f_5=3\) branch.

## Exact certificate

The standalone Python replay derives each \(\beta_r\)
by integrating the degree-seven Lagrange cardinal on the fixed
eight Lobatto labels; it separately checks the usual formula
\(1/(56L_7(r)^2)\) in both finite fields. It constructs the exact
interpolant samples and \(\sigma_j\); it checks all nonzero
divisors, the leading degree and the cubic Sylvester determinant.
Products over the six possible \(a\)'s, in the order
(leading coefficient, \(\sigma_0\), resultant), are
\[
 (748,43,1087)\pmod{1237},\qquad
 (954,661,1335)\pmod{1361}.
\]
The six \(D\) roots remain distinct, the leading coefficient
429 is a unit, and the primitive denominators divide products
of integers at most eight; the other pivots are checked.
All relevant arithmetic is in the fixed \(D\) splitting field.
Both causal cuts were established before reducing
any algebraic quantities. A characteristic-zero common root
would force its fixed-size cubic resultant to be zero and
hence reduce to zero, contradicting the two unit receipts.
This is not a specialization of the unknown head clocks or
unknown tableau coefficients.

    python3 -B replay.py
    lean -j1 QuarticFactor.lean
    sha256sum -c SHA256SUMS

Stock Lean checks the generic remainder identity and the signed
subtraction; the branch proof is mathematical and the fixed finite
census is replayed in standard-library Python.
