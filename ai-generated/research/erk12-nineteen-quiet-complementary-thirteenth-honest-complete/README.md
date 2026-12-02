# Both quiet complementary triples with second honest at thirteen are impossible

**Result.** In the real fixed literal quiet complementary
rank-seventeen chart, neither \((10,13,14)\) nor \((10,13,15)\)
is possible. The interleaved last rough stage is kept in its
actual location. The new gate is its literal zero tap into the
earlier second honest row, not the stronger all-honest-tail
constant-fit assertion. Either or both of the two later
\(AP\)-reads may vanish. Only \((10,12,14)\) and \((10,12,15)\)
remain in this quiet chart.

Use the actual [three-pole pencil](../erk12-nineteen-quiet-complementary-three-pole-pencil/README.md)
with \(x=c_{11}\), \(\rho=c_{12}\), and last rough clock
\(\tau=c_{15}\) or \(c_{14}\), respectively.
The first two roughs are before the second honest \(a\)
at 13; the last rough \(\tau\) is **after** \(a\).
All three numerical labels are distinct, distinct from the four
later honest sites \(\mathcal H\), and have nonzero \(s\)-reads.
The actual earliest tap \(AP_{11}\ne0\), and
\(x\ne0,1\) by the [endpoint result](../erk12-nineteen-quiet-complementary-first-rough-endpoints/README.md).
As in that proof, \(s_{18}=s_{19}=0\) and the optional honest
pair at 18 remains in the actual tableau.

## 1. The actual shared-root sextic survives, not the full last-column fit

The [four-consecutive-honest proof](../erk12-nineteen-quiet-complementary-four-honest-complete/README.md)
constructs the exact polynomials \(E,\mathcal P,A_k,P_A,S_k,T_k\)
and \(L_1,L_2\) on the true left pencil, and their exterior
coefficients \(Z,Y,M\).
Only the facts \(T_0 P_2=P_2\) and
\((T_0[(X-x)P_1])(\rho)=0\) were used in this construction
and for its common-root condition \(\mathcal F=ZM-Y^2=0\),
with \(Z\ne0,\ \rho=-Y/Z\).
Both facts were proved by the shared marked rows for the
present interleaved arrangements. In particular neither
requires that every honest row come after \(\tau\).

The exact regular quotient and the fixed boundary valuation
arguments in §§2–4 of that proof are solely about \(E\) and
\(\mathcal F\); they make no reference to the a14 full-column
condition or to \(\mathcal G\).
They therefore give the same degree-six necessary polynomial
\[
     \mathcal Q(x)=
      \frac{\mathcal N(\mathcal F)}
                    {\mathcal N(P_A)^3(x-1)^{30}H(x)^3}=0 .
\]
In particular this is the original characteristic-zero sextic,
not a new division inferred from a modular gcd.
We do **not** import the a14 recovery of \(\tau\) as a second
root, nor its \(gA\) contact on an honest column with no raw
successor.

## 2. Four true values at the earlier honest receiver

Write \(P_a=P_{p,a}\in P_3\) for the actual forward rough-row
comparison, \(F'(z)=z(z-p)G_p'(z)\),
\(U(z)=U_1(z)\), and \(n\) for the true three-pole numerator
up to its nonzero scale, so \(N=\xi n\).
The actual comparison is strict zero at \(\tau\): both the
original first row \(i_p=10\) and second honest \(i_a=13\)
precede that rough donor. Its nonzero \(s\)-read then gives
\(P_a(\tau)=0\).

Every \(z\in\mathcal H\) is at or after \(a\), including
its strict diagonal. The four genuine grade-six scalar-cardinal
comparisons give
\[
        \xi P_a(z)=-\beta_z K_{p,a}(z)/F'(z),\qquad
        \beta_z=(z-\tau)B_z,\quad
        B_z=\frac{(z-x)(z-\rho)G_p'(z)U(z)}{n(z)} .
\]
The second expression is the **true** three-pole honest
residue and \(n(z)\ne0\); neither raw \(n(\rho)\) nor
\(n(\tau)\) is divided.
Interpolate the known degree-at-most-three polynomial at
the actual \(\tau\). The fixed site cardinal is
\(H(\tau)/[(\tau-z)H'(z)]\). Therefore
\[
  0=\xi P_a(\tau)
     =H(\tau)\sum_{z\in\mathcal H}
                   \frac{B_z K_{p,a}(z)}{F'(z)H'(z)}.
\]
Because \(H(\tau)\ne0\), cancellation and the definition
of the fixed matrix \(\mathsf M\) give
\[
    \big(\mathsf M ((z-x)(z-\rho)/n(z))_z\big)_a=0 .
\]
Indeed after multiplying by \(f(a)/U(a)\) the sum is
exactly this row of \(\mathsf M\).
Multiplying the row by the nonzero \(n(a)/(a-x)\) therefore
says \(T_0((X-x)(X-\rho))(a)=0\).
Here the second root forced by this literal a13 contact is
the **honest** \(a\), not the unknown last rough \(\tau\).

In the finite algebra of the preceding proof,
\(L_2(a)-\rho L_1(a)=A_a(T_a-\rho S_a)\), and
\(Z,A_a\ne0\) at an actual tuple.
Thus the new fixed polynomial
\[
                         \mathcal G_a=Z T_a+Y S_a
\]
must be zero at the actual \((x,\lambda)\).
Its total degree is at most 33 by the unchanged
\(24/9\) degree caps on \(Z,Y\) and \(S,T\).
The monic \(E\) therefore gives
\(\deg\mathcal N(\mathcal G_a)\le132\), with the same
monic norm degree argument as before.
The exact product \(\mathcal N(\mathcal G_a)(x)=0\)
is a second necessary equation and contains no \(\tau\).

## 3. Exact residue check

[replay.py](replay.py) reuses the complete four-honest packet's
fixed norm construction and exact reduced sextic.
At the same two complete split primes 1013 and 1549,
the degree of \(\mathcal N(\mathcal G_a)\) is exactly 132
and all 20 assignments of distinct fixed \(p,a\) are covered.
The products of the degree-six/degree-132 resultants are
**18** and **849**, respectively, and every determinant is
nonzero. For the rest of the honest clocks only their unordered
set is used; this covers both actual \(b,c,d\) orientations.
The real polynomial leading degrees and original algebraic
division guards are inherited from the exact sextic arguments.
At every extending place the five fixed roots reduce distinctly,
so the checked nonzero unit resultants rule out a common original
real \(x\). No variable clock is reduced.

This is a complete written exclusion of both a13 triples, not
an unrestricted width-nineteen lower bound. The two remaining
a12 placements do not have the same shared mark on all honest
columns and are not included here.
