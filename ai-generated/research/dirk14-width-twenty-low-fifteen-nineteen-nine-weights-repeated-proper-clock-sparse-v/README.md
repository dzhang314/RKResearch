# A sparse-v obstruction for a repeated proper weighted clock

In the normalized real width-twenty DIRK14 seven-pair chart of ranks \((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\), suppose there are nine nonzero ordinary weights, exactly eight numerical weighted clocks, and a nonzero ordinary pool at the repeated clock \(\tau\ne0\). Then a nonzero explicit polynomial of degree at most \(2640\) must vanish on the ordinary hull parameter. In particular the pooled Lobatto grid is impossible, **without a terminal-clock condition**. This is a result about the original repeated tableau, not a claim that concentration makes the unrestricted weighted-literal-origin Lobatto case impossible.

## 1. The fourth trace of the original tableau is sparse

Nine weights give the rank-four mask \(K=F_6^0\) and a weighted literal first class; its literal first raw is weighted by the usual nonzero head-difference argument. The ordinary zero clock is thus present and is not the repeated \(\tau\). By degree-thirteen quadrature the pooled grid has the form \(xW_\theta\), with \(W_\theta=J_7+\theta J_6\) as in the [eight-node ordinary hull argument](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-parametric-chronology/README.md). Its seven nonzero pooled nodes are distinct. No concentration is needed in what follows.

Use the physical mask projection of the [rank-four fourth proof](../dirk14-width-twenty-low-fifteen-nineteen-rank-four-mask-fourth-obstruction/README.md), with \(\mathbf h\) the genuine projected sixth head. Subtract the two head profiles from a grade-seven vector. Its zero-profile remainder is constant on each dirty class and is zero at the literal first class. Its ordinary pairings through scalar degree six force its **pooled weighted values** at all seven proper labels to vanish, by the seven-node Vandermonde matrix. At the six singleton weighted labels this says that the value is zero. At \(\tau\) the two separate physical weighted raws have values satisfying \(b_i v_i+b_j v_j=0\). Thus their values lie on one line, are both nonzero on a nonzero representative, and are unequal because the actual nonzero weights have \(b_i+b_j\ne0\). Use \(\mathbf v\) for that residual vector, extended by identical values on both raws of an unmasked pair and by zero on masked projections. This gives
\[
                 \pi F_6=\mathbb R\mathbf h,\qquad
          \pi F_7\subset\mathbf h\mathcal P_1(C)+\mathbb R\mathbf v .
\tag{1}
\]
Here \(\mathbf v\) is supported on the two **actual classes** at \(\tau\), not on the numerical pool as a single coordinate.

Let \(a,t,d,e\) be the first four distinct nonzero base-live numerical debuts in the actual prefix. The parent degree-six primitive test on \(x(x-a)(x-t)(x-d)\mathcal P_2\) still gives independent three-coordinate evaluations: the only kernel primitive would have four double roots in degree at most seven. Therefore the three columns from (1) are independent on \(a,t,d\), so \(\tau\) occurs among these three. On the strict prefix into \(e\) the actual compensated inputs are zero. A completed dirty pair would force the affine head multiplier to vanish at its clock for all three coefficients, as in the parent proof. Also the two different actual classes at \(\tau\) cannot both have debuted before \(e\): their scalar primitive values agree, but their \(\mathbf v\) values do not, contradicting free choice of the \(\mathbf v\)-coefficient alone. Thus on the first three chosen roles exactly one \(\mathbf v\) entry is nonzero, and at \(e\) it is zero. The later repeated class cannot create an extra input in the marked strict prefix. The rank-four third-diagonal and fourth scalar/mark equations now apply, with this sparse \(\mathbf v\).

## 2. A symmetric third relation and the fourth coefficient matrix

Use the parent's scaled heads \(\widehat{\mathbf h}=P'(d)\mathbf h\) with \(P=x^2(x-a)^2(x-t)^2\), its two-label calibration \(\phi_2\), and its first-three Hermite scalar \(\phi\). In this section a dummy polynomial variable in either calibration is not a role label. In fact
\[
                 \phi=P'(d)\phi_2-\phi_2(d)P'.
\tag{2}
\]
The right side vanishes at \(0,a,t,d\). Its primitive equals the scaled head values on \(a,t,d\) by the genuine third diagonal relation, so it is the same degree-six calibration by uniqueness. In particular \(\phi\) has degree at most five.

Normalize the fourth **clock** to one in the ensuing polynomial identities (divide all the role clocks and the fourth diagonal by \(e\ne0\)); this is just a change of clock units in the equations. Write \(x=\tau/e\), and let \(y,z\) be the other two first-three clock ratios. For \(r_1=x,r_2=y,r_3=z\), define
\[
 \Lambda_i\coloneqq r_i\prod_{j\ne i}(r_i-r_j),\qquad
 L_i\coloneqq\frac1{r_i}+\sum_{j\ne i}\frac1{r_i-r_j},\qquad
 u_i\coloneqq\frac1{1-r_i},\qquad
 q_*\coloneqq1+\sum_i u_i .
\tag{3}
\]
All denominators are nonzero because all four roles are distinct and nonzero. Put
\[
 A_i\coloneqq u_i^2-2L_i u_i,\qquad
 B_i\coloneqq-2u_i^3+2L_i u_i^2,\qquad
 F_i\coloneqq 2q_* A_i+B_i .
\tag{4}
\]
After dividing the \(i\)-th head by \(\Lambda_i^2\) write \(z_i^*=\widehat h_i/\Lambda_i^2\). This is a nonzero vector of three coordinates. In the first-three Hermite formulas, \(L_i\) is the cardinal slope at its own node; the coefficient of degree seven in the primitive of \(\phi\) is \(-2\sum_i L_i z_i^*\). Equation (2) therefore gives the first relation \(\sum_i L_i z_i^*=0\).

For clarity, writing \(S(t)=t(t-x)(t-y)(t-z)\), the primitive \(Jf_i(1)\) and value \(f_i(1)\) from the parent formula are \(S(1)^2 A_i/\Lambda_i^2\) and \(S(1)^2 F_i/\Lambda_i^2\), respectively, by differentiating the rational expression for the squared cardinal. The corresponding mark values are \(Jm_i(1)=-S(1)^2u_i/\Lambda_i^2\) and \(m_i(1)=S(1)^2(u_i^2-2q_*u_i)/\Lambda_i^2\). The stated time-unit change follows from the chain rule: the primitive of \(f_i\) is unchanged in the new units, \(f_i\) has inverse clock units, and the primitive of \(m_i\) has clock units. No tableau coefficient or actual stage order is changed in this calculation.

The scalar \(\omega\) is a nonzero multiple of \(f_1\), with \(v_e=0\). Hence the actual normalized fourth diagonal \(\delta\) satisfies \(\delta F_1=A_1\). This earns \(F_1\ne0\): otherwise \(A_1=0\) and \(B_1=-u_1^3\ne0\), a contradiction. There is no division by \(A_1\). Put
\[
 N_i\coloneqq A_1 B_i-B_1 A_i,\qquad
 E_i\coloneqq N_i/u_i,\qquad
 T_i\coloneqq F_1u_i(A_1u_i+B_1)-A_1N_i .
\tag{5}
\]
The fourth equation for \(\psi-\phi\) gives \(\sum_i E_i z_i^*=0\) (use \(\delta F_i-A_i=N_i/F_1\)); the marked equation after eliminating the fourth head gives \(\sum_i T_i z_i^*=0\). For the latter, its normalized \(i\)-th coefficient before clearing is \(\delta(u_i^2-2q_*u_i)-\delta N_i/F_1+u_i\), so multiplying by \(F_1^2\) gives \(T_i\) directly. Thus the matrix with rows \(L,E,T\) has zero determinant.

## 3. Two small factors and the ordinary parameter norm

The exact rational identity is
\[
 \det\begin{pmatrix}L\\E\\T\end{pmatrix}
   =
 \frac{-12\,\mathcal A(x,y,z)^2\mathcal H(x,y,z)}
 {x^4yz(x-1)^8(x-y)^2(x-z)^2(y-1)^3(y-z)(z-1)^3}.
\tag{6}
\]
Here \(\mathcal A=7x^3-5x^2s-6x^2+3xp+4xs-2p\), with \(s=y+z,\ p=yz\). The explicit polynomial \(\mathcal H\) is the following cubic in \(x\), with coefficients read from degree three to zero:
\[
\begin{aligned}
&7p^2s+133p^2-49ps^2+14ps-63p+7s^3+7s^2,\\
&17p^3-8p^2s^2-137p^2s+18p^2+41ps^3+18ps^2-17ps+57p-8s^4+s^3-8s^2,\\
&2p^3s+41p^3-12p^2s^2+39p^2s-27p^2-12ps^3+9ps^2-18ps+2s^4+2s^3,\\
&-p^3s-16p^3+6p^2s^2-p^2s+8p^2-ps^3-ps^2 .
\end{aligned}
\tag{7}
\]
Both modes verify (6) in exact rational polynomial arithmetic. In particular \(\deg\mathcal A\le3,\ \deg\mathcal H\le8\) in \(x,y,z\). The vanishing condition is \(\mathcal A\mathcal H=0\); the square may be discarded, but its zero branch may not. This retains the case \(A_1=0\).

For a role \((\tau,\{r,s\},e)\) use the homogeneous factor \(e^{11}\mathcal A(\tau/e,r/e,s/e)\mathcal H(\tau/e,r/e,s/e)\). There are \(7\binom62\cdot4=420\) roles. Their product is symmetric in the seven roots of the fixed-leading hull \(W_\theta\), hence a polynomial in \(\theta\). One of these factors vanishes for any actual tableau of this scope. At large \(|\theta|\), six roots stay bounded near the simple \(J_6\) roots and the remaining root is \(O(|\theta|)\). Only \(240\) factors contain that root, each of total degree at most eleven. Thus the polynomial has degree at most \(2640\).

The exact tests at \(3877,6709\) cover all \(420\) roles at the Gauss-seven degeneration \(\theta=7/8\) and find both factors nonzero. This certifies a nonzero necessary polynomial. Although the formal ordinary origin weight vanishes at that degeneration, (6) only uses proper clock ratios. The unequal residual values were used in characteristic zero before deriving (6); no cancelled or merged weight is reduced to prove the identity.

At \(\theta=-1\) the exact tests at \(3203,4253\) cover the same roles on the six interior Lobatto nodes and the endpoint one. Both factors are nonzero in every role. The monic hull splits simply, so this excludes the actual Lobatto parameter by the nonzero norm, with no premise on the terminal row. If a nine-weight noncancelling repeat instead occurs at zero, the [ordinary concentration dispatch](../dirk14-width-twenty-low-fifteen-nineteen-nine-weights-cancelling-pool-complete/README.md#4-what-remains-of-repeated-nine-weights) reduces to the [separate weighted-zero case](../dirk14-width-twenty-low-fifteen-nineteen-rank-four-mask-separate-weighted-zero/README.md), which also excludes Lobatto. The cancelling pool is already excluded. This closes the pooled Lobatto grid for the nine-weight repeated-clock cases in this normalization, not for an unrestricted nine-weight distinct grid and not for the eight-weight nonterminal chart.

## Replay

The standard mode checks (6) by exact polynomial factorization after clearing denominators and checks both factors in the specified split roles. The direct mode uses an explicit coefficient determinant and rational cancellation, and checks its value against (6) in every finite role. This is a written proof plus exact arithmetic, not Lean-native and not an unrestricted increase in the lower bound.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
