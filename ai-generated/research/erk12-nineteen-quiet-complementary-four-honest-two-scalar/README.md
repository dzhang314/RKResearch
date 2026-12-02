# The four-consecutive-honest residual reduces to two true scalar parameters

**Result.** In the real fixed literal quiet complementary
rank-seventeen triple \((10,14,15)\), the remaining actual
three-pole chart has a two-scalar rational description of its
necessary last-four contacts, with no unknown raw position,
numerator coefficient, or normalized honest tap left in those
contacts. The parameters are the actual first rough clock \(x\)
and its true left-pencil scalar \(\lambda\).
A genuinely paid \(gA\) condition gives an extra equation in
the two parameters. This is a necessary model, not a real
exclusion or a reconstruction of a full tableau.

## 1. Unique actual numerator and raw labels from the pencil

Use the actual [three-pole transport](../erk12-nineteen-quiet-complementary-three-pole-pencil/README.md)
and [endpoint proof](../erk12-nineteen-quiet-complementary-first-rough-endpoints/README.md).
The first three rough clocks after \(p\) are \(x=c_{11}\),
\(\rho=c_{12}\), \(\tau=c_{13}\); later honest positive clocks
\(a,b,c,d\) occupy 14–17. They are the four fixed sites
\(\mathcal H\), with hull \(H\).
In particular \(x\ne0,1\), all three raw labels are distinct
from each other and \(\mathcal H\), and the actual numerator
is nonzero at \(x\) and at the four honest sites. We do not
require its reads at \(\rho,\tau\) to be nonzero.
There may still be an actual honest duplicate at 18, with
the previously proved \(s_{18}=g_{18}=0\).

The cubic left-pencil polynomial \(P_*(X)\) satisfies
\[
 (X-1)(X-x)P_*'+[2(X-x)+\lambda(X-1)]P_*=\kappa H
\]
with \(\kappa\ne0\). Normalize it to \(\kappa=1\);
equivalently rescale the true Cauchy numerator shape \(n\)
and absorb its reciprocal scale into \(\xi\), leaving \(N=\xi n\)
unchanged. Thus \(P_*(k)=x_k^2H'(k)n(k)/U_1(k)\)
with \(x_k=k(k-p)\) and the normalized \(n\).
Write \(\delta=1-x\ne0\),
\(h_j=[Y^j]H(1+Y)\), and \(P_*(1+Y)=\sum_{j=0}^3 P_jY^j\).
The exact coefficient equations are
\[
 P_{-1}=0,\qquad
 \delta(j+2)P_j+(j+1+\lambda)P_{j-1}=h_j
   \quad(j=0,1,2,3),\qquad (5+\lambda)P_3=1 .                   \tag{1}
\]
The first four are triangular in the coefficients, with only
nonzero \(\delta\) and integers as denominators.
In particular they determine the polynomial uniquely even
if \(\lambda=-2,-3,-4\); no free alternative eigenvector
or rank-drop branch is assumed. The last equation is a
degree-at-most-four necessary condition in the two parameters
after clearing the genuine denominator \(\delta^4\)
and fixed integers. Conversely its satisfaction with the
first four gives the left-pencil identity, though no
sufficiency for a tableau is claimed.

The four evaluations \(P_*(k)\ne0\) are known for any
actual solution. Therefore reconstruct the exact operator
\[
        T_0=\operatorname{diag}(P_*(k)/(k-x))\,
                 \mathsf B^{-1}\,\operatorname{diag}(1/P_*(z)),
\]
where \(\mathsf B\) is the fixed invertible matrix in the
pencil packet. This is \(\mathcal T/132\).
Compute the two genuine quadratics (using interpolation on
the four fixed sites)
\[
        L_1=T_0(X-x),\qquad L_2=T_0(X(X-x)).
\]
The notation includes possible degree drop to one or zero
for either. They are independent by invertibility, and both
vanish at the same actual \(\rho\).
In particular their cubic coefficients are zero; moreover
at least one quadratic coefficient is nonzero, since
independent degree-at-most-one polynomials cannot have a
common root. The true leading-term cancellation
\[
          E=[X^2]L_2\;L_1-[X^2]L_1\;L_2
\]
is nonzero by independence and has degree at most one.
Since \(E(\rho)=0\), it has degree exactly one and
\[
                           \rho=-[X^0]E/[X^1]E .                \tag{2}
\]
The displayed denominator is thus proven nonzero, covering
a dropped leading term in either individual polynomial.
The exact conditions \(L_1(\rho)=L_2(\rho)=0\) are retained.
The full last rough test in this consecutive chart gives
\[
                   L_3=T_0((X-x)(X-\rho))
                              =\lambda_3 (X-\rho)(X-\tau),
                              \qquad \lambda_3\ne0 .
\]
So it also fixes
\[
                    \tau=-[X]L_3/[X^2]L_3-\rho .                \tag{3}
\]
Neither of these dependent clocks is a new search variable.
This step uses the full last-raw grade in this chart alone;
it is not transferred to an interleaved honest row.

## 2. A genuine independent paid \(gA\) contact at actual14

Let \(U_z=U_1(z)\) and put
\[
 \beta_z=\frac{(z-x)(z-\rho)(z-\tau)G_p'(z)U_z}{n(z)}
         =\frac{132\,x_z^2 H'(z)^2
                               (z-x)(z-\rho)(z-\tau)}{P_*(z)} .
\]
These are the true normalized inverse honest reads
\(\beta_z=\xi/s_{i_z}\), with every denominator nonzero.
No evaluation of \(n\) at a raw clock is divided.
The normalization of \(g=sL(C)\) is
\(\ell=(\xi/\eta)L\), \(\eta=1-\kappa_{\rm clock}\ne0\);
here \(\kappa_{\rm clock}\) is the original neutral clock,
not the already normalized right side of the cubic ODE.
Its affine interpolation at \(c,d\) is
\(\ell(z)=G_z\beta_z\), \(G_z=g_{i_z}/\eta\), using
the true fixed last two adjoint reads.

Use \(r_z,t_z,F_z,Q_z,\mathcal S,G_c,G_d,W_{dc}\)
from the
[two-mid-rough calibration](../erk12-nineteen-quiet-complementary-two-mid-rough/README.md).
Thus \(\mathcal S\) solves against the genuine two corrected
adjoint rows at \(c,d\), and \(W_{dc}=A_{17,16}\) is the
fixed actual tap. On actual column \(b\) the two remaining
older-to-later taps scaled by \(\beta_b\) are
\[
         (\widetilde W_{cb},\widetilde W_{db})
               =\mathcal S(\beta_b F_b+\ell(b),\beta_b Q_b).
\]
Only actual \(c,d\) have potentially nonzero weighted
successors there. The genuine \(gA=(\eta/\xi)sV(C)\)
has \(V\in P_2\), not just \(P_3\): it kills \(E_7\)
because \(g\) kills \(E_8\), and the \(K\)-component
is zero by the actual 18 read. Its three late values are
\[
 V(b)=G_c\widetilde W_{cb}+G_d\widetilde W_{db},\qquad
 V(c)=G_d\beta_c W_{dc},\qquad V(d)=0 .
\]
They determine \(V\) by a true quadratic interpolation.

For the tap from actual \(b\) into the earlier honest \(a\)
as a donor, define the actual polynomial
\(\widetilde P_a=\xi P_{p,a}\) by its four values
\(-\beta_z K_{p,a}(z)/F'(z)\) at \(z=a,b,c,d\).
These four values are the previous genuine strict-zero
cardinal comparisons, including the diagonal.
Define \(\widetilde P_b=\xi P_{p,b}\) by its values
\(-\beta_z K_{p,b}(z)/F'(z)\) at \(b,c,d\) and its
true cubic leader \((b-p)[X^3]\widetilde P_a/(a-p)\).
The leader ratio uses the paid normalized reverse leader law,
not an assumption about these reconstructed columns.
The actual earlier honest donor cardinal therefore gives
\[
 \widetilde W_{ba}:=\beta_a A_{i_b,i_a}
       = f(b)\bigl(\widetilde P_b(a)
                       +\beta_a K_{p,b}(a)/F'(a)\bigr).
\]
The other two actual scaled taps are
\[
 (\widetilde W_{ca},\widetilde W_{da})
 =\mathcal S(\beta_a F_a+\ell(a)-r_b\widetilde W_{ba},\
                                     \beta_a Q_a-t_b\widetilde W_{ba}).
\]
All three \(\widetilde W_{za}\) refer to actual column14.
In particular there is **no** rough successor of it;
physical18 and 19 have zero \(g\)-reads.
Consequently the original allowed-grade \(gA\) identity at 14
is the further necessary equation
\[
    \beta_b\bigl[V(a)-G_c\widetilde W_{ca}
                        -G_d\widetilde W_{da}\bigr]
                            -\ell(b)\widetilde W_{ba}=0 .        \tag{4}
\]
The extra input here is the true degree-two output of \(gA\)
at an earlier honest column. The mere degree-three cancellation
used to form \(T_0\) does not impose that degree-two condition.

Equations (1)–(4) and the explicit stated genuine denominator
guards yield a two-variable exact necessary system over the
fixed Lobatto coefficient field, separately for each
chronological orientation of \(p,a,b,c,d\). They do not imply
that a solution extends to the full tableau. In particular
no resultant of this system or real exclusion is asserted.
