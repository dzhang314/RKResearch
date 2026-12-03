# Real DIRK14 M6 (1,2): the actual lower exterior rate projection has degree 182 and a monic local lift

**Scope.** The same original real width-19 ordinary order-14,
full \(E_{11}\), M6 \((1,2)\), nonzero \(q\)-pool, nonlocal cubic
\(d\), zero \(bw\)-pool, \(F_4=U_f,\ h=e=2\) both-late nongrid
fourth-opening chart as the
[finite-locus proof](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-three-proper-fourth-copy-interposed-paid-quartic-finite-locus/README.md).
The first signed copy is after all three true proper predecessors
of its repeat; the sole exterior is strictly between the pair.
Use the regular \(R(U,z)=0\) branch in actual normalized \(1,b,c\)
proper clocks. We prove the **exact** degree and leading-unit
transfer of the necessary projected polynomial \(A_B(U)\) from
that packet. This ensures that every original candidate rate \(U\)
has a residue at both complete primes. It neither excludes those
residues nor asserts the degree of the separate \(A_C\) projection.

## 1. An exact product at infinity

Over the fixed proper field, \(F_n(U,V)\) is the true third signed
numerator, and \(R(U,z)\) is the exact local fourth law.
Write \(f_2(U)=[V^2]F_n\), \(r_2(U)=[z^2]R\).
The input table gives \(\deg_U f_2=1,\ \deg_U r_2=3\) generically:
\([U]f_2\) is the nonzero linear coefficient of the explicit
\(L(U)\) times the original fixed scalar, and
\([U^3]r_2=216(c^2-4c+1)\).
The replay checks both leaders are units in every fixed proper
place.

Let \(Q_0,B_0\) be the same **cleared** physical two probes as in
the finite-locus proof, with \(D=UVB_z\) and
\(\Delta(s)=(s-1)(s-b)(s-c)\):
\[
 Q_0=UV\Delta(z)Q,\qquad B_0=D\,UV\Delta(z)B.
\]
Let \(T_B=\operatorname{Res}^{(2,3)}_x(Q_0,B_0)\).
For any extension containing the two formal \(V\)- and \(z\)-roots,
the two subsequent padded determinants, in \(V\) with \((2,11)\)
and in \(z\) with \((2,38)\), give exactly
\[
 A_B(U)=r_2(U)^{38} f_2(U)^{22}
                 \prod_{i=0}^{1}\prod_{j=0}^{1}
                   T_B(U,V_i(U),z_j(U)).
\]
This is the product formula for padded Sylvester determinants
with first argument of degree two: over a splitting field it
follows either by successive linear factor evaluation or by the
companion-matrix norm. Missing leading coefficients of second
arguments cause no additional lost roots; their padding changes
only the displayed powers.

Set \(t=1/U\) and \(w=tV\). Each coefficient of
\(\widehat F(t,w)=t^3F_n(1/t,w/t)\) is polynomial in \(t\),
since its original total \(U,V\) support is at most three.
At \(t=0\), its roots are \(0\) and
\(-[U^2V]F_n/[UV^2]F_n\), distinct with nonzero derivatives.
The two roots of the constant term of
\(\widehat R(t,z)=t^3R(1/t,z)\) are \(1\) and
\(-c(c+1)/(c^2-4c+1)\); its \(U^3\) coefficient is
\(216(z-1)((c^2-4c+1)z+c^2+c)\). Both are also simple.
These root identities and the total support are checked
from the two pinned polynomial tables. A simple root \(r\)
of a constant term extends uniquely to a formal root:
if \(s_{<k}\) is the partial root through degree \(k-1\),
the next coefficient is
\(-[t^k]\widehat F(t,s_{<k})/(\partial_w\widehat F(0,r))\),
or the corresponding \(z\)-derivative of \(\widehat R\).
No analytic convergence or numerical limiting argument is used.

## 2. Exact original coefficient forms and four true pole orders

The reduced calculation avoids dividing by a moving clock.
On the three proper labels \(T_0=(1,b,c)\), if \(u,v\) are
the other two and \(d_t\) here denotes the true ratio \(D_t\),
set
\[
 \begin{split}
 \mathcal N_t(x)
 &=UV\bigl(L_5(x)-(z+u+v)L_4(x)+z(u+v)+uv\bigr),\\
 \mathcal N_z(x)
 &=UV\bigl(L_5(x)-(1+b+c)L_4(x)+(b+c+bc)\bigr).
 \end{split}
\]
Use the literal scaled early moment polynomials \(UH,UL_4\),
\(UVK_1,UVL_5\) from the paid local norm, with only constant
proper-cardinal denominators. The actual filtered coefficient
at the fourth is
\[
 D=\sum_{t\in T_0}\frac{D_t\mathcal N_t(z)}{t(t-u)(t-v)}
                          -UV(K_1(z)-zH(z)).
\]
Set \(\mu=M_0/z^3=\sum_{t\in T_0}
       D_t(-3z^2+5(u+v)z-10uv)/(60\,t(t-u)(t-v))\),
viewed as a polynomial. The exact cleared cubic is
\[
 \begin{split}
 B_0(x)={}&D\Delta(z)\,UV(K_1(x)-xH(x))\\
     &+D\sum_{t\in T_0}
      \frac{D_t(t-x)(z-u)(z-v)\mathcal N_t(x)}{t(t-u)(t-v)}
       +UVz^2\mu(z-x)\mathcal N_z(x).
 \end{split}
\]
This follows by the common positive-degree cardinal denominators
and the true \(W=-UV M_0/D\). The signs in the proper sum use
\(\Delta(z)/(t-z)=-(z-u)(z-v)\). In particular the polynomial
expression is valid at the *auxiliary* \(z=1\) leading direction;
no pole is divided out after specialization. The proper samples of
the exact \(Q_0\) are
\((UV/D_t)(z-u)(z-v)I q_5(t)\), with
\(UV/D_t\) respectively \(6UV,V,U\).
These are the very same cleared polynomials as in the prior
finite-locus proof, not another exterior test.

Build the two formal roots through degree four and set \(V=w/t\).
Exact Laurent arithmetic over \(\mathbb Q(b,c)\) shows the first
nonzero exponents of the padded \(T_B\) for the four actual
scaled branches are
\[
 \begin{array}{c|cc}
 &z(0)=1&z(0)=-c(c+1)/(c^2-4c+1)\\ \hline
 w(0)=0&-7&-9\\
 w(0)=-[U^2V]F_n/[UV^2]F_n&-14&-16
 \end{array}
\]
including zero checks for all earlier exponents. Each finite
Laurent array carries its first uncomputed exponent; addition
takes the minimum precision, and multiplication takes the
minimum precision after adding the other operand's lowest
possible exponent. Thus the truncated tails cannot contribute
at these decisive powers.

In the standard run compute the literal five-row determinant.
The direct run uses a separate quadratic norm: for
\(Q_0=q_2x^2+q_1x+q_0,\ B_0=b_3x^3+b_2x^2+b_1x+b_0\), write
\(q_2^2B_0\equiv Ax+E\pmod{Q_0}\); polynomial reduction gives
\[
 A=q_2^2b_1-q_2q_0b_3-q_2q_1b_2+q_1^2b_3,\qquad
 E=q_2^2b_0-q_2q_0b_2+q_1q_0b_3.
\]
Then \(q_2^2 T_B=A^2q_0-AE q_1+E^2q_2\).
The rational Laurent leading exponents and values are taken
by subtracting the known nonzero \(q_2^2\) leading power only.
This is an exact algebraic identity, and is not imposed at
the actual exterior clock. The only formal-root divides are
by the two simple constant-term derivatives.

Adding the orders in the product formula proves
\[
                 \deg_U A_B=3\cdot38+2\cdot11+7+9+14+16=182.
\]
Therefore the earlier safe upper cap 202 is reduced by
**exact characteristic-zero** cancellation computations,
not by trusting a modular drop.

## 3. Complete fixed proper places and genuine local integrality

At both primes \(202751,202987\), the six fixed proper
clock roots are distinct and nonendpoint. For all 120 physical
ordered triples the replay normalizes by the first clock,
checks the original clock differences, both displayed
\(F_n,R\) leading coefficients and their formal-root derivatives,
all constant denominators, and the four actual Laurent leaders.
The leaders and every guard are units in both exact modes.
Thus the characteristic-zero degree-182 coefficient of
\(A_B\) has unit residue at every actual proper place.
Its coefficients are integral there by the explicit
polynomial clears and the padded determinant definitions.

For any actual real candidate \(U\), the true equation
\(A_B(U)=0\) holds. Its characteristic-zero leading coefficient
is nonzero and a unit at every such prime, so dividing by it
gives a monic equation over the local proper coefficient ring.
Every root, in particular the actual candidate, is integral
at any extended place. All possible finite residues can now
be used in a subsequent saturated elimination. No residue
for \(V,z,X\), or any complete common-root exclusion, is
claimed by this packet alone. No Lean, floating solve, or
broader lower bound is used.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~

