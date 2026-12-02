# Real DIRK14 M6 (1,2): the actual raw-15 three-receiver ghost cannot have a fixed-grid clock

**Exact scope.** Original real width-19 order-14 lower triangular RK
with full \(E_{11}\), actual M6 gain, \((k,z)=(1,2)\),
zero numerical \(bw\) pools and \(F_4=U_f\).
Use the
[literal three-receiver raw-15 opening](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-no-late-raw15-primitive/README.md),
including its no-late tail and shared-clock mismatch hypotheses
for both-proper or origin-shared \(h=e=2\), \(\theta\) distinct.
The extra original raw \(j=15\) has \(b_j=0,d^\sharp_j\ne0\)
and three later genuine proper weighted receivers plus terminal.
We exclude the case where its reflected clock \(z=1-c_j\)
is **any fixed Lobatto grid label**, including either endpoint.
The nongrid raw-15 case and any extra ordinary-live raw remain.
This does not improve the unrestricted stage interval.

## 1. The actual primitive determines the ratio of two proper cubics

Use \(Y=1-C\), \(v\) the original reverse ordinary weights,
\(N=A^{\mathsf T}\) in inverse physical order, and
\(d^\sharp=N(vY^2)-vY^3/3\).
Let \(a,b,c\) be the first, second and third proper rows
in true reverse order, named by their respective nonzero
fixed clock values. In this true prefix the only prior
nondesignated row is the literal terminal at zero.
The ghost occurs **after** all three in reverse order
and has \(v_j=0\). Thus no ghost donor appears at the
three earlier proper rows in any of the ensuing advances.
Let \(D_t=d^\sharp_{i_t}/v_{i_t}\) on those ordinary rows.

The measured scalar discrepancies in \(M_4,M_5\) are
\(d^\sharp L_4(Y)\) on \(Y^3\) and \(d^\sharp L_5(Y)\)
on \(Y^4\), where \(L_4\in P_1,L_5\in P_2\).
Let \(p(Y)=Y(Y-a)(Y-b)(Y-c)\), \(\xi_t=-I p(t)\),
and \(J=L_5-(a+b+c)L_4+(ab+ac+bc)\).
The actual raw-15 primitive proof gives
\(D_tJ(t)=\xi_t\ne0\) for \(t=a,b,c\) and \(J(z)=0\).
In particular the aliases \(z=a,b,c\) are already
excluded by this literal scalar test.
For the other fixed placements let \(l_a,l_b,l_c\)
be the Lagrange values at \(z\) for the nodes \(a,b,c\);
all three are nonzero since the four labels are distinct.
They refer to fixed labels, not artificial earlier stages.
Define
\[
 e=D_a=a^3/6,\qquad
 A=l_a\xi_a/e,\qquad B=l_b\xi_b,\qquad C_*=l_c\xi_c,\qquad
 X=D_b,\qquad D=AX+B.
\]
Then \(X,C_*\ne0\) and \(J(z)=0\) is
\(A+B/X+C_*/D_c=0\).
It gives the actual nonzero pivot \(D\ne0\) and
\[
                         D_c=-C_*X/D .
\]
These are characteristic-zero necessary relations before
any arithmetic reduction. No root of \(D\) or \(X\) is
silently removed from a finite polynomial system.

## 2. First original signed cubic from the proper \(c\) row

Write the normalized proper-to-proper actual tap from \(a\)
to \(b\) as \(T_{ba}=N_{i_b,i_a}v_{i_a}/v_{i_b}\).
The literal \(C(2)\) and cubic comparison give
\[
 T_{ba}(X)=(b^3/6-X)/(a(b-a)),\qquad
 \delta_b(X)=b/2-(a/b)T_{ba}(X),\qquad \delta_a=a/2.
\]
The true scalar and signed advances yield
\[
\begin{array}{ll}
 L_4(a)=3a/2,& X L_4(b)=X(a+b)+b^3(b-2a)/12,\\
 H(a)=a/2,& X H(b)=X\delta_b+T_{ba}e,
\end{array}
\]
where \(Nd^\sharp=d^\sharp H(Y)\) with \(H\in P_1\).
For \(L_4(b)\), use the identity
\(Y^3=(a+b)Y^2-abY\) on the actual weighted prefix
\(0,a,b\); no ghost is present there.
Let \(\ell_t=X L_4(t)\) and \(h_t=X H(t)\) be their
linear-in-clock interpolations: as polynomials in \(X\)
they have degrees at most one and two, respectively.

On the actual proper \(c\) row let \(T_t=N_{i_c,i_t}v_{i_t}/v_{i_c}\)
for \(t=a,b,c\), and \(S_t=D T_t\). With the literal zero
terminal clock and no earlier ghost, the true scalar
degree-one, -two and -three tests give
\[
 \sum t S_t=D c^2/2,\quad
 \sum t^2 S_t=D c^3/3-C_*X,\quad
 \sum t^3 S_t=D c^4/4-C_*\ell_c .
\]
They determine each \(S_t\) of degree at most one in \(X\)
by the constant nonsingular fixed-node moment matrix.
Now \(\sum T_tD_t=D_cH(c)\) is the original \(Nd^\sharp\)
at that row. Multiply by \(D^2\) to get the actual
necessary cubic
\[
 {\cal P}(X)=e S_aD+X S_bD-C_* X S_c+C_*h_c D=0.
\]

## 3. Second original signed cubic from the true ghost equation

The original \(N((Y-z)d^\sharp)=d^\sharp K(Y)\)
has \(K\in P_2\) by the true \(M_4,M_5\) advances.
At the first three weighted proper rows it has values
\[
 \begin{split}
 K(a)&=a(a-z)/2,\\
 X K(b)&=X\delta_b(b-z)+T_{ba}e(a-z)=:k_b(X),\\
 K(c)&=-[eS_a(a-z)+X S_b(b-z)]/(C_*X)+S_c(c-z)/D .
 \end{split}
\]
Here the ghost is physically later in reverse, and its
factor \(Y-z\) will also remove its own donor at its row.
Consequently multiplying the degree-two interpolation at
\(z\) by \(C_* X D\) yields the polynomial
\[
 L=l_a C_* X D\,a(a-z)/2+l_b C_*D k_b
    +l_c[-D(eS_a(a-z)+XS_b(b-z))+C_* X S_c(c-z)].
\]

On the ghost itself use the three actual outgoing taps
from the input-paved column proof. With
\(\Sigma=a+b+c\), \(\Delta_t=\prod_{s\in\{a,b,c\},s\ne t}(t-s)\),
their weighted values divided by \(d^\sharp_j\) are
\([L_4(z)-(\Sigma-t)]/(t\Delta_t)\).
Put \(F_t=\ell_z-(\Sigma-t)X\).
The measured ghost \(K(z)\) is their contraction against
\(D_t(t-z)\). Its product with \(C_* X D\) is
\[
 R=\frac{C_*D F_a e(a-z)}{a\Delta_a}
   +\frac{C_*D F_b X(b-z)}{b\Delta_b}
   -\frac{C_*^2 X F_c(c-z)}{c\Delta_c}.
\]
No ordinary weight is ascribed to the ghost and no
unmeasured diagonal retained in this contraction.
Thus the second necessary polynomial
\({\cal Q}(X)=L-R\) also has degree at most three.
Every denominator in both cubic polynomials is a
fixed nonzero difference or elementary primitive
denominator, not an untested variable.

## 4. Complete exact fixed-root transfer

The proper reflected set is again the six fixed
proper Lobatto roots by reflection symmetry.
There are \(6\cdot5\cdot4=120\) ordered triples
of actual \(a,b,c\); for each, five possible fixed \(z\)
remain after the three earned alias exclusions.
At each complete split prime 1237 and 202987 all
600 cases have both degrees **exactly** three and
nonzero Sylvester resultant. Standard mode uses modular
cardinals, Euclidean polynomial gcd and modular determinant.
Direct mode uses original scaled moment elimination over the
rationals, then a fraction-free subset determinant with
denominators cleared. The two modes give the same products.

The fixed hull is monic integral on dividing leading
429, with distinct complete reductions at both primes.
All elementary denominators (including root differences,
nonzero proper values and the checked primitive guards)
are units in the appropriate localizations. The two cubic
leading coefficients preserve degree in every assignment.
Thus the reduced determinants are precisely reductions of
the original characteristic-zero Sylvester determinants.
Their nonzero values imply no actual common root \(X\)
over the real field, even if \(X\) itself is not integral
at those primes. Exploratory 1361 and 202751 are not used
as complete primes because of primitive or degree drops;
they are not evidence of a characteristic-zero exceptional
solution. This excludes the whole stated fixed-grid
three-receiver case, with nongrid \(z\) separate.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~

Both modes verify the two direct pins, rerun the original
three-receiver primitive and all 600 modular/exact guards.
No compiler is used.
