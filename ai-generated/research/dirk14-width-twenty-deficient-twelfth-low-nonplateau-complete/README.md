# Complete exclusion of the deficient twelfth nonplateau at real DIRK14 width twenty

**Theorem.** There is no original real ordinary lower triangular twenty-stage Runge–Kutta tableau of order fourteen with
\[
                   (e_6,e_7,e_{11},e_{12})=(12,14,18,19).
\]
Thus a deficient \(E_{12}\) can only occur in the three **plateau** rank patterns identified by the earlier rank theorem. No one of those plateau patterns is excluded here, and the unrestricted stage interval remains 20–21.

## 1. The exact profiles available at the weighted clean rows

Use the [nonplateau reduction](../dirk14-width-twenty-deficient-twelfth-low-nonplateau-reduction/README.md). Grades are rooted order minus one. We have \(C(2)\), a nonlocal generator \(\eta\) of \(\operatorname{Ann}E_{12}\), exactly fourteen distinct singleton dirty clocks with nonzero \(\eta\), and six other physical rows. A weighted clean has \(b_i\ne0,\eta_i=0\). Write \(m\) for their number and \(K_0\) for the literal joint-zero axes except a possible first joint-zero axis. If the first row is joint-zero, all cleans are Gauss and \(m\ge3\); otherwise \(m\ge4\). The clean clocks are distinct. Their axes are in \(E_7\), and \(F_6,F_7\) vanish there. A weighted clean at zero would have to be the literal first row.

For a true \(f\in F_6\) the dirty profile \(P\) has degree at most six, with \(\eta f=\eta P(C)\) and \(bf=\eta T(C)\), \(\deg T\le5\). For every \(\deg q\le7\),
\[
           \int_0^1 P(x)q(x)\,dx
                           =\sum_{i\ {\rm clean}} b_iP(c_i)q(c_i).
\tag{1}
\]
Thus \(P\) is determined by the clean amplitudes \(b_iP(c_i)\). Their space has dimension \(m-1\) if the first row is not joint-zero, and dimension \(m\) otherwise, by the saturated rank. We use \(\mathcal P_j\) for polynomials through degree \(j\). The reproducing kernel for the ordinary integral on \(\mathcal P_6\) is \(K_6\). Equation (1) represents every profile as \(\sum b_iP(c_i)K_6(x,c_i)\).

Here are the two explicit descriptions used below.

* If the cleans are Gauss, \(K_6(x,a)\) is a nonzero constant times \(L_7(x)/(x-a)\) for a clean root \(a\), by Christoffel–Darboux. In the first-joint-zero case the whole clean amplitude space is available. In the other Gauss case the first row is dirty and imposes \(P(0)=0\); the amplitude space is exactly this hyperplane. Thus for a subset \(J\) of \(j\ge2\) Gauss clean labels, all profiles \(xL_7(x)q(x)/S_J(x)\) with \(\deg q\le j-2\) occur, where \(S_J\) is the monic hull of \(J\). Indeed the kernels for the labels in \(J\) span \((L_7/S_J)\mathcal P_{j-1}\), and the displayed profiles vanish at zero.
* Otherwise all cleans are non-Gauss. As in the earlier scalar reciprocity (valid for any number of cleans), let \(P_a(x)=b_a K_6(x,a)+\gamma_a L_7(x)\) be the scalar model of the actual clean axis at \(a\), obtained by ordinary degree-six pairings. If the first row is not clean, the conditions \(P_a(0)=P_t(0)=P_a(t)=P_t(a)=0\), and kernel symmetry, make \(K_6(0,a)/L_7(a)\) constant on the clean set. A Gauss and a non-Gauss cannot coexist, since \(K_6(0,a)\ne0\) at a Gauss root. If the first row is the clean origin, use \(P_0(a)=0\) at the other cleans to obtain the same ratio there and exclude a Gauss clean. In either case Christoffel–Darboux gives \(L_6(a)/L_7(a)=\lambda a-1\) throughout the clean set, including the origin when present. Put
\[
             M=L_6-(\lambda x-1)L_7,\qquad H=(L_6+L_7)/x .
\]
Then every clean is a root of \(M=x(H-\lambda L_7)\). By (1) the amplitude constraint is the single nonzero row \(L_7\) on the clean set, and the profile dimension \(m-1\) fills that hyperplane. In particular \(K_6(x,a)/L_7(a)-K_6(x,t)/L_7(t)\) is an available profile for any two distinct cleans \(a,t\). Christoffel–Darboux and the affine ratio calculate it as a nonzero constant times \(M/[(x-a)(x-t)]\). For every clean subset \(J\) of \(j\ge2\) labels these pair profiles span \((M/S_J)\mathcal P_{j-2}\): fix one member of \(J\) and pair it with each of the others; the polynomial factors \(S_J/[(x-a)(x-t)]\) are independent by evaluation at those other labels.

For any available profile \(P\) with clean support in \(J\), take its genuine \(f\in F_6\) and subtract it from \(P(\mathbf c)\). Clear the actual entries on \(K_0\) by subtracting true pure axes. The result is an \(E_6\) column, with scalar model \(P\), supported on \(J\). If the literal first row is joint-zero there would also be an entry \(P(0)\) there, but the stated Gauss profiles have \(P(0)=0\). Consequently, if a clean row \(r\) physically precedes \(J\), triangularity and the true grade-seven primitive, whose pure part vanishes at \(r\), give
\[
                             JP(r)=0,\qquad Jp(x)=\int_0^x p(t)\,dt.
\tag{2}
\]

## 2. Fixed Gauss and three-later gates

If all cleans are Gauss, choose their earliest physical row \(r\) and two later \(a,t\), possible since \(m\ge3\). The profile \(xL_7/[(x-a)(x-t)]\) is available and gives (2). The fixed exact product over all 105 roles (two unordered omitted roots and a distinct receiver) is nonzero, verified at the split primes 643 and 673 in the replay. Hence all-Gauss cases are impossible.

Now assume non-Gauss and use the actual \(M,H,\lambda\) of §1. When \(\lambda=0\), every nonzero clean is a root of the fixed degree-six \(H\). In all surviving geometries the earliest proper clean \(r\) has at least two later proper cleans \(a,t\): there are at least four cleans and the only origin clean, if present, is literally first. The profile \(xH/[(x-a)(x-t)]\) now contradicts (2) by the same fixed exact norm on the six roots (60 roles, split prime 40849). For both fixed norms, the product is a symmetric rational function obtained by polynomial integration of complementary factors in the roots. The only possible denominator primes divide the leading coefficient or the integration denominators. The listed primes avoid them and the polynomials split simply there, so a nonzero modular product proves nonzero in characteristic zero.

Take \(\lambda\ne0\). Suppose the earliest proper clean \(r\) has three distinct later cleans \(J\). All are proper. We have \(r,L_7(r),H(r)\ne0\). Define the polynomial
\[
    Q_r(x)=\frac{L_7(r)H(x)-H(r)L_7(x)}{x-r},\qquad
    M(x)=\frac{x(x-r)Q_r(x)}{L_7(r)}.
\]
Here \(\lambda=H(r)/L_7(r)\) and \(Q_r\) has degree six. The profile family \((M/S_J)\mathcal P_1\) and (2) give
\[
                 \int_0^r x(x-r)\frac{Q_r(x)}{S_J(x)} q(x)\,dx=0,
                        \qquad q\in\mathcal P_1 .
\]
The quotient \(Q_r/S_J\) is a cubic. On changing variable \(x=r y\) and making it monic, it must be \(J_3(y)+uJ_2(y)\) for some real \(u\), where \(J_2,J_3\) are the monic second and third orthogonal polynomials for \(y(1-y)\,dy\) on \([0,1]\):
\[
           J_2=y^2-y+1/5,\qquad J_3=y^3-3y^2/2+9y/14-1/14 .
\]
This uses the nonsingular positive Gram even if \(r<0\): the change of variable introduces only a common nonzero scalar in both integrals. The cubic must divide \(Q_r(r y)\). The three coefficients of the exact remainder give three polynomials in \(r,u\). Their pairwise resultants with respect to \(u\) have primitive greatest common divisor \(r^{24}H(r)^4\), up to a nonzero numerical factor, as checked by both exact modes. Neither factor can vanish, a contradiction.

If the first physical row is dirty, the earliest proper clean indeed has at least three later, since \(m\ge4\) and no origin clean is possible. If the first row is the weighted clean origin and \(m\ge5\), the same is true. The only remaining case is therefore **four non-Gauss cleans in actual order \(0,r,a,t\)**, with the first literally the weighted clean origin and \(\lambda\ne0\).

## 3. The last origin-clean case

Use the actual forward profile \(M/[(x-a)(x-t)]\) supported only on the last two cleans. Equation (2) at \(r\) gives the first necessary condition
\[
                      \int_0^r x(x-r)\frac{Q_r(x)}{(x-a)(x-t)}\,dx=0 .
\tag{3}
\]
To obtain an independent reverse condition without spending a higher signed grade, let \(G=M/[x(x-r)(x-a)(x-t)]\). All \(G\mathcal P_2\) are paid genuine \(F_6\) profiles by §1. Write \(bG=\eta T_0\) on dirty rows, with \(\deg T_0\le5\), using the pure lift of \(G\). The lift of \(x^2G\) makes \(x^2 T_0\) agree with a polynomial of degree at most five on all fourteen dirty clocks. Therefore \(\deg T_0\le3\). For \(P=(x-t)G\), the true contrast
\[
                         b P(C)-\eta(C-tI)T_0(C)
\]
has only the three earlier clean rows in its support. Its scalar profile has degree at most five, and the subtracted mark lies in \(M_5=\eta\mathcal P_4\). Its genuine reflected primitive error therefore belongs to \(M_6\), which is zero at the latest clean \(t\). Triangularity gives zero actual output at this first reflected clean, since the contrast is zero through it. As its ordinary weight is nonzero, the scalar primitive is zero:
\[
                           \int_t^1 \frac{Q_r(x)}{x-a}\,dx=0 ,
\tag{4}
\]
after removing the nonzero common scalar. This transfer does not require that \(P\) itself be a fifth-grade pure lift: it uses the actual degree and the earned \(M_5\) mark.

For the exact elimination, all three proper labels are distinct, so \(Q_r(t)=0\) and the divided difference
\[
                         D_r(a,t)=\frac{Q_r(a)-Q_r(t)}{a-t}
\]
vanishes. Construct polynomials \(F(r,a,t)\) and \(B(r,a,t)\) by integrating, respectively, \(x(x-r)\) times the polynomial quotient of \(Q_r(x)\) by \((x-a)(x-t)\) on \([0,r]\), and the polynomial quotient by \(x-a\) on \([t,1]\). On the true role the divisors are exact, so (3) and (4) say \(F=B=0\). Take \(\operatorname{Res}_a(D_r,F)\) and \(\operatorname{Res}_a(D_r,B)\), then take each resultant with \(Q_r(t)\) in \(t\). Both resulting univariate polynomials in \(r\) must vanish. Their degrees are 654 and 540 and their primitive greatest common divisor is exactly \(H(r)^{40}\) up to a numerical constant. The second replay mode uses separate synthetic quotients and verifies after exact guard division the coprimality of the integer cofactors at a prime preserving both full degrees. This certifies rational coprimality without reducing an unknown real tableau parameter. Since \(H(r)\ne0\) by the paid \(\lambda\ne0\), there is no such \(r\). This closes the last actual origin-clean allocation.

## Verification

The proof combines the genuine nonplateau reduction with new exact scalar and reverse primitive tests and the included exact arithmetic. The normal and direct modes agree on all outputs. This is not a native Lean certificate and does not claim any plateau or full-\(E_{12}\) exclusion.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
