# Four consecutive honest recipients cannot have only the penultimate rough tap

**Result.** In the real fixed literal quiet complementary rank-seventeen
chart, suppose the four positive honest stages after \(p\) are
actual **14,15,16,17**. If the only nonzero true rough \(AP\)-read
is at actual12, with actual13 rough but its \(AP\)-read zero,
the chart is impossible. The first \(p\) may be at 10 or 11;
an additional earlier AP-silent raw at 11 is permitted.
Together with the
[last-rough sole-tap result](../erk12-nineteen-quiet-complementary-last-raw-first-tap/README.md),
this means that in \((11,14,15)\) **both** actual rough first
taps 12 and 13 must be nonzero. For \((10,14,15)\), a sole
rough first tap is possible under these deductions only at
old11. These are scope restrictions, not a whole width bound.

Use the actual re-anchored tableau and notation of the last-rough
proof. In particular \(p\) is the first positive honest, with
genuine honest indicator \(P\in E_6\); the four distinct fixed
positive honest clocks \(\mathcal H\) after it are in consecutive
physical positions 14–17. Write \(\rho=c_{12}\) for the actual
nonzero first rough read and \(\tau=c_{13}\) for the later,
silent rough row. These are distinct active signed head clocks
with nonzero individual \(s\)-reads, and disjoint from
\(\mathcal H\). We do not assume either rough time is positive.
The fixed positive roots and coefficients \(F=XD,\ f=JF,\
G_p=D/(X-p),\ U(k)=U_1(k)\) and \(H=\prod_{k\in\mathcal H}(X-k)\)
are as in the last-rough proof, so \(G_p=132H\).

## 1. Two literal adjoint columns with distinct marks

The true \(s\odot AP\) Cauchy row, using its three paid
\(sP_2\)-moments, is \(N/[G_p(X)(X-\rho)]\), \(\deg N\le1\).
Here only the actual nonzero rough first-tap read is included:
no later raw **stage** is deleted. The honest read at \(z\)
fixes \(s_{i_z}/\xi=1/\beta_z\), where
\[
 N=\xi n,\quad \xi\ne0,\qquad
 t_z=\frac{z-\rho}{n(z)},\qquad
 \beta_z=G_p'(z)U(z)t_z .
\]
As before \(n=1\) or \(n(X)=X-v\). The genuine nonzero
residues prove \(n(z)\ne0\) on \(\mathcal H\), and
\(n(\rho)\ne0\) at the actual active raw.
No condition \(n(\tau)\ne0\) is presumed.

Define the fixed matrix \(\mathsf M\) on the four clock sites by
\[
  \mathsf M_{kz}=\frac{f(k)\mathcal C_k(z)}{U(k)H'(z)},\qquad
  \mathcal C_k(z)=\frac{U(z)K_{p,k}(z)}{z(z-p)},
\]
with the same genuine \(K_{p,k}\) and fixed cubic \(I_k\)
interpolating \(\mathcal C_k\) as in the last-rough packet.
Let \(w\) be either actual rough column 12 or 13, and let a
real \(\phi\in P_2\) kill every actual rough successor of
that column. The true \(s\phi(C)A\) is \(sV_\phi(C)\),
\(V_\phi\in P_3\), by the exact \(L_4,W\) and strict zero 18
argument of the last-rough proof.

Interpolate \(V_\phi\) from the four actual honest columns,
then evaluate the true column \(w\). The unknown genuine
degree-three comparisons \(P_{p,k}\) cancel just as in that
proof, independently for each receiving honest \(k\):
the \(\xi P_{p,k}\) part of an honest coefficient satisfies
the same four-point interpolation as its actual raw
coefficient divided by \(s_{i_w}/\xi\).
For the remaining scalar primitive term, the exact relation
\[
 L_z(w)=\frac{H(w)}{(w-z)H'(z)},\qquad
 F'(z)=z(z-p)G_p'(z)
\]
leaves, after cancelling the true nonzero common factors,
\[
  \sum_{k\in\mathcal H}\frac{\phi(k)}{H'(k)}
       \frac{\bigl(\mathsf M (\,t_z/(z-w)\,)_{z\in\mathcal H}\bigr)_k}
            {t_k}=0 .                                         \tag{1}
\]
This uses the actual four consecutive honest receivers, the
same earlier true cardinal test for any donating honest \(z\),
and the gauged \(s_{18}=s_{19}=0\).
At actual13 all \(\phi\in P_2\) are valid. Thus the quotient
in (1) is a **constant** in \(k\) by the four-site barycentric
kernel. At actual12 all \(\phi(X)=(X-\tau)\psi(X)\),
\(\psi\in P_1\), are valid: the only subsequent rough row is
13, killed by this paid mark. Thus the quotient multiplied
by \(k-\tau\) is an **affine** function of \(k\).
If old11 is rough it is earlier, not a successor.

## 2. The exact map and the repeated-root branch

Use the fixed polynomials
\[
 D_k(v)=\frac{f(k)}{U(k)}(v-k)I_k(v),\qquad
 P(v,X)=I_{\mathcal H}\,[D_k(v)](X),
\]
where the second notation means interpolation in the honest
site \(k\), not in the parameter \(v\).
Let \(\alpha(v)=[X^3]P(v,X)\) and
\(\beta(v)=[X^3]\operatorname{rem}_H(XP(v,X))\);
both have degree at most four in \(v\).
For \(v\notin\mathcal H\),
\[
 \bigl(\mathsf M(1/(z-v))_z\bigr)_k
              =D_k(v)/[(k-v)H(v)]
\]
by the exact Lagrange partial fraction. Also
\(\bigl(\mathsf M(1)_z\bigr)_k=[v^4]D_k(v)\).
The last-rough arithmetic proves that the \(D_k(v)\) do
not form an affine table in \(k\) at **any** real finite \(v\);
the degree-four coefficient table likewise is not affine.
Indeed the fixed pair of quartic affine tests is coprime
and has nonzero leaders.

For affine \(n=X-v\), the actual earlier column \(\rho\)
has \(t_z/(z-\rho)=1/(z-v)\).
Its affine fit in (1) says that the four numbers
\((k-\tau)D_k(v)\) are the values of a degree-at-most-two
polynomial divisible by \(X-\rho\).
Taking the cubic coefficient gives \(\beta(v)-\tau\alpha(v)=0\).
Here \(\alpha(v)\ne0\): if \(\alpha,\beta\) both vanished,
\(P(v,X)\) would have degree at most one, contradicting
the preceding exact fixed nonaffineness.
Thus \(\tau=\beta(v)/\alpha(v)\), and
\[
 Q_{v,\tau}(X)=(X-\tau)P(v,X)-\alpha(v)H(X)
\]
has degree at most two and \(Q_{v,\tau}(\rho)=0\).

If \(v=\tau\), the last raw sees
\[
       t_z/(z-\tau)=1/(z-v)+(v-\rho)/(z-v)^2 .
\]
The second term is the derivative with respect to \(v\) of
\(1/(z-v)\). Multiply the constant-fit equation at \(\tau\)
by \((k-v)^2H(v)\). Using the displayed partial fraction
identity and subtracting a scalar multiple of the earlier
quadratic table \((k-v)D_k(v)\), this proves that
\((k-v)D_k'(v)+D_k(v)\), as a table in \(k\), is again
of degree at most two. Here \(v-\rho\ne0\) by the actual
nonzero first rough residue, and \(H(v)\ne0\).
The cubic coefficient of this table is
\(\beta'(v)-v\alpha'(v)+\alpha(v)\).
Thus two fixed conditions for this singular case are
\[
  B_{\rm fix}(v)=\beta(v)-v\alpha(v)=0,\qquad
  B_{\rm sing}(v)=\beta'(v)-v\alpha'(v)+\alpha(v)=0 .
\]
The resultant check below excludes them.

If \(n=1\), let \(D_k^\infty=[v^4]D_k(v)\) and similarly
\(\alpha_4,\beta_4\).
The same earlier marked column says that \((k-\tau)D_k^\infty\)
is a quadratic table divisible by \(X-\rho\).
The checked \(\alpha_4\ne0\) gives \(\tau=\beta_4/\alpha_4\).
The last raw sees \(t_z/(z-\tau)=1+(\tau-\rho)/(z-\tau)\).
After multiplication of its constant fit by \(k-\tau\), the
first contribution is precisely that earlier quadratic table,
and the second is \((\tau-\rho)D_k(\tau)/H(\tau)\).
The total is again quadratic, and \(\tau-\rho\ne0\).
Thus \(\alpha(\beta_4/\alpha_4)=0\), also excluded below.

## 3. The distinct-root two-cycle and joint actual root

For \(n=X-v\) and \(v\ne\tau\), the last raw has the exact
partial fraction
\[
 \frac{t_z}{z-\tau}=
    \frac{v-\rho}{v-\tau}\frac1{z-v}
                +\frac{\tau-\rho}{\tau-v}\frac1{z-\tau}.
\]
Multiply its constant fit in (1) by \((k-v)(k-\tau)\).
The first term is a fixed multiple of the earlier quadratic
table \((k-\tau)D_k(v)\), and the right side is a multiple
of \((k-\rho)(k-\tau)\).
The other coefficient is nonzero since \(\tau\ne\rho,v\)
and \(H(\tau)\ne0\).
Therefore \((k-v)D_k(\tau)\) is a quadratic table divisible
by \(X-\rho\), too. In particular \(\alpha(\tau)\ne0\)
by the same nonaffineness, \(\beta(\tau)=v\alpha(\tau)\),
and \(Q_{\tau,v}(\rho)=0\).
The two rational assignments \(v\mapsto\tau\mapsto v\)
and the common root \(\rho\) concern actual tableau reads.

For a polynomial \(T\) of degree at most four, write
\(T_h(v)=\sum_{j=0}^4 T_j\,\beta(v)^j\alpha(v)^{4-j}\).
Then the two-cycle numerator is
\(\beta_h(v)-v\alpha_h(v)\) of degree at most 17.
It has **exact factor** \(B_{\rm fix}\): formally reducing
modulo \(\beta-v\alpha\) replaces \(\beta\) by \(v\alpha\)
in each power. The quotient \(C(v)\) has degree at most 12,
since \(B_{\rm fix}\) has degree five by \(\alpha_4\ne0\).
At an actual \(v\ne\tau\), \(B_{\rm fix}(v)\ne0\) by
\(\alpha(v)\ne0\) and \(\tau=\beta(v)/\alpha(v)\).
Hence \(C(v)=0\) is a necessary polynomial condition, with
the possibly singular fixed points already tested separately.

Clear the actual \(\alpha(v)\) scale from the pair of
quadratics by using
\[
 \begin{aligned}
  R_1(v,X)&=(\alpha(v)X-\beta(v))P(v,X)-\alpha(v)^2H(X),\\
  R_2(v,X)&=\big[(X-v)P_h(v,X)-\alpha_h(v)H(X)\big]_{\le2}.
 \end{aligned}
\]
Here \(P_h\) homogenizes in its first argument as above,
and the brackets keep coefficients in \(X\) through degree
two. The first is identically quadratic by its exact
leading coefficient relations. At the actual two-cycle the
untruncated second has true degree at most two as well:
its degree four cancels identically, and its cubic
coefficient is the two-cycle numerator. The truncation
therefore leaves both true polynomials zero at \(\rho\).
Their padded \(4\times4\) Sylvester determinant \(S(v)\)
vanishes. Its degree is at most \(2\cdot8+2\cdot17=50\)
from the actual coefficient bounds. No common root is
asserted at extraneous points from clearing the denominators.

## 4. Exact checks and scope

[replay.py](replay.py) specializes the fixed cardinals and exact
univariate formulas at both complete split primes 479 and
1021 using rational lifts. At each of the five possible
residues of \(p\) it checks that \(\alpha_4\) and the constant
gate \(\alpha(\beta_4/\alpha_4)\) are nonzero, and computes
the resultants of \(B_{\rm fix},B_{\rm sing}\) and of \(C,S\).
The two degree pairs \(5/4\) and \(12/50\) are preserved at
both primes, with all divided coefficients checked as units
and the exact fixed-factor quotient replayed as a division
with zero remainder. The four ordered products
(leader, constant gate, singular resultant, distinct resultant)
are **6,20,224,320** modulo 479 and **870,859,973,204**
modulo 1021. All five original roots of \(D/132\) have
distinct reductions at any extending place, and the whole
four-site table is independent of their actual order.
Consequently the resultants and gates are nonzero in the
original coefficient fields. Unknown actual rough clocks
and an unknown \(v\) were never reduced modulo a prime.

Thus this sole first-tap support chart is impossible.
The normalized finite algebra does not apply to two or more
nonzero rough AP residues, nor to a possible sole first tap
at old11 with two later rough successors.
The result is not a new unrestricted width lower bound or
a native tableau theorem.
