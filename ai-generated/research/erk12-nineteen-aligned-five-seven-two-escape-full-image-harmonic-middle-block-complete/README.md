# A five-site middle-block obstruction closes the full-image lower endpoint marker

**Theorem (middle-block obstruction).** In the real nineteen-stage, ordinary order-twelve, full-image aligned \((f_5,f_6)=(5,7)\) two-escape single-clock core chart, it is impossible to have the two opposite first-seven harmonic inlets described below with distinct fixed interior hosts \(p,q\) and the complementary fixed cubic \(P_0\). This conclusion does not require any information about the other five stages or the coefficients of the square relation. In particular, it applies to all three possible occupations of an affine square root, including repeated exterior clocks.

**Corollary.** The entire full-image **lower-endpoint-marker** chart
\[
D_5(c)+e_1-e_{19}\in \mathbb Rd+vP_2
\]
is impossible. The unrestricted real ERK12 interval remains **19--20**. This is an exact original-tableau proof with a finite characteristic-zero rank certificate. It is not native Lean.

The proof reduces the causal middle block to six bilinear equations. Every one of 180 fixed harmonic-clock configurations gives a \(54\times36\) coefficient matrix of rank 36. This avoids the multi-parameter pole reconstruction and does not assume that any nonfixed numerical coefficient has good reduction at a prime.

## 1. Hypotheses on the two actual inlets

Use true grade equal to rooted order minus one, with \(E_j,F_j\) the genuine numerical and zero-scalar-model spaces. The scalar polynomial model sends extension to \(Jf(X)=\int_0^X f(T)\,dT\), rooted sum to multiplication, and the leaf to \(1\). Write \(B=\operatorname{diag}(b)\).

In the stated full-image chart, \(B\) is invertible and the genuine weighted reflected transpose is \(A^\dagger=B^{-1}A^{\mathsf T}B\), with actual clock \(1-c\). Its ordinary order is twelve. The [weighted-reflection theorem](../erk-weighted-reflected-transpose-order-criterion/README.md), equation (3), gives the stronger paid mixed pairing: if \(u\) is an original represented grade-\(i\) column with scalar model \(f(X)\), and \(v\) is a reflected represented grade-\(j\) column with scalar model \(g(1-X)\) in physical coordinates, then for \(i+j\le11\)
\[
v^{\mathsf T}Bu=\int_0^1 g(1-X)f(X)\,dX.
\]
Indeed the reflected defect annihilates the relevant original grade, and the remaining original product is paid by ordinary order. We will apply this also after one original extension or clock mark.

In the original direction \(F_5=\mathbb Rd+vP_2+\mathbb Rw\), where \(P_j\) denotes polynomials of degree at most \(j\). In its normalized units \(x=c/t\), \(t=p/2\), the first-seven harmonic inlet has the following features:
\[
\begin{array}{c|c|c|c|c}
\text{physical stage}&x&D&V&W\\ \hline
1&0&0&0&0\\
2&\vartheta&1&0&0\\
3&1&0&1&0\\
4&2&0&-4&0\\
5&2&0&\beta&-(\beta+4)/3\\
6&z&0&f(z)&k(z)\\
7&y&0&f(y)&k(y)
\end{array}
\quad
f(X)=X^2(2-X),\qquad k(X)=X^2(X-1)(3X-7)/3.
\]
Here \(D=d/d_2\), \(V=v/v_3\), \(W=w/(t^2v_3)\) are actual scaled columns; \(t,v_3,d_2,\beta+4\ne0\), and \(1,2,z,y\) are four distinct nonzero labels. No further assumption on \(\vartheta,\beta\) is needed.

The reversed direction has the identical normalized inlet at physical stages \(19,18,\ldots,13\), with its own scale \(\bar t=(1-q)/2\), normalized reflected clock \((1-c)/\bar t\), and corresponding two other harmonic labels \(\bar z,\bar y\).

For the fixed cubic condition, set
\[
\begin{aligned}
D_5(X)&=132X^5-330X^4+300X^3-120X^2+20X-1,\\
P_0(X)&=\frac{D_5(X)}{132(X-p)(X-q)},\\
r&=(1+q)/2,\qquad P_t=P_0(t),\qquad P_r=P_0(r).
\end{aligned}
\]
The hosts \(p,q\) are distinct roots of \(D_5\). Each forward new harmonic receiver is either an exterior stage, with physical clock a root other than \(t\) of
\[
P_0(X)-P_t X^2(p-X)/t^3,
\]
or the third \(q\)-peer of physical clock \(q\). There is only one possible such opposite-host receiver. The analogous reflected cubic is
\[
P_0(X)-P_r(1-X)^2(X-q)/\bar t^3.
\]
Thus each inlet has three unordered possibilities for its two new harmonic clocks: both other cubic roots, or either one of these and the opposite host. The fixed arithmetic checks the cubic degrees, simple quadratic quotient roots, scale denominators and distinct normalized labels for all possibilities.

These hypotheses are precisely the two-ended harmonic inlet necessities already established by the [central first-seven theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-central-three-peer-exit/README.md) and, in every remaining affine occupation branch, by the [affine pole-moment theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-double-affine-pole-moments/README.md), §3. The latter proof excludes a repeated exterior clock within the same inlet by its local contrast, and excludes the zero-amplitude complementary-root singleton from the early harmonic slots. It does not require that the two inlets have disjoint numerical clock sets. This obstruction likewise does not require cross-inlet numerical distinctness.

## 2. The four-dimensional space of grade-five columns vanishing on an inlet

Our immediate goal is to obtain a grade-five scalar model space from each inlet, eliminating the unknown quadratic clock and the unknown fifth amplitude.

The grade-five scalar model is well-defined on actual numerical columns: if a numerical zero has scalar model \(h\) of degree at most five, ordinary order applied to its product with itself gives \(\int_0^1h^2=0\), so \(h=0\) over the reals. Consequently
\[
E_5=P_5(c)\oplus F_5.
\]
The displayed actual basis of \(F_5\) and its dimension five give every grade-five column, in one normalized direction, uniquely as
\[
\pi(x)+aD+V R(x)+\gamma W,\qquad
\deg\pi\le5,\quad \deg R\le2.
\]
Here and below evaluation is entrywise. Vanishing at stages 1 and 2 requires \(\pi(0)=0,\ a=-\pi(\vartheta)\). The two paired rows with clock 2 give
\[
\pi(2)-4R(2)=0,\qquad \gamma=3R(2)
\]
by \(\beta+4\ne0\). The remaining four equations are consequently
\[
\pi(x_i)+\sum_{j=0}^2\bigl(V_i x_i^j+3W_i2^j\bigr)R_j=0,
\qquad x_i=1,2,z,y,
\]
where \((V_i,W_i)=(1,0),(-4,0),(f(z),k(z)),(f(y),k(y))\).

Let \(M\) be this \(4\times3\) matrix of coefficients of \(R\). The fixed arithmetic below checks rank three in every component. Choose a nonzero row \(\ell\) annihilating \(M\), uniquely up to scale. The scalar model space is therefore exactly
\[
\mathcal P=\left\{\pi\in P_5:\ \pi(0)=0,\
       \sum_i\ell_i\pi(x_i)=0\right\}.
\]
The two equations on polynomial coefficients have rank two (also checked). Given such a scalar model, \(R\), then \(\gamma,a\), are uniquely recovered. Thus the actual grade-five prefix-zero space has dimension four, and its scalar model is an isomorphism onto \(\mathcal P\). This construction depends only on the fixed harmonic clocks, not on \(\vartheta\) or \(\beta\). Apply it at the reflected inlet as well.

In physical coordinates let \(f_0(X)=X^2(X-p)^2\). There is a genuine grade-four prefix-zero column with this scalar model: after normalization it is precisely the compensated input
\[
K_1=x^2(x-2)^2+(x-2)V-\vartheta^2(\vartheta-2)^2D
\]
of the first-seven theorem, multiplied by \(t^4\). The displayed harmonic features show directly that it vanishes on all seven inlet stages. Its original extension and physical clock mark both belong to the grade-five prefix-zero space, with models
\[
f_1=J f_0,\qquad f_2=Xf_0.
\]
Choose a fourth polynomial \(f_3\) completing these three to a basis of the physical model space; the arithmetic verifies the basis rank four. Denote the corresponding actual columns by \(u_0,u_1,u_2,u_3\). In particular \(Au_0=u_1\) as actual columns, by the injectivity of the model map for this prefix-zero space.

In the opposite direction choose
\[
g_0(X)=(1-X)^2(X-q)^2,\quad
g_1(X)=\int_X^1g_0(T)\,dT,\quad
g_2(X)=Xg_0(X),
\]
and a fourth completing polynomial \(g_3\), in physical coordinates. The actual suffix-zero columns \(v_0,v_1,v_2,v_3\) satisfy \(A^\dagger v_0=v_1\). The clock mark \(Xg_0\) is valid in the reflected grade-five space because physical \(c\) is \(1\) minus the actual reflected clock. This establishes both identities before imposing any conditions on the middle five stages.

## 3. Three paid pairing matrices constrain the actual five-site middle block

Let
\[
G_0=(\int_0^1g_i f_j),\qquad
G_A=(\int_0^1g_i Jf_j),\qquad
G_C=(\int_0^1g_i Xf_j)
\]
with \(0\le i,j\le3\). These are fixed scalar polynomial integrals. The mixed pairing theorem gives exactly the numerical \(B\)-pairings of the corresponding original and reflected columns, through total grade ten or eleven.

Write \(M_0=\{8,9,10,11,12\}\) for middle physical indices, and let \(U,V_0\) be the \(5\times4\) matrices of the \(u_j,v_i\) restricted to \(M_0\). Strictness and the vanishing of \(u_j\) on the first seven and \(v_i\) on the last seven imply
\[
G_0=V_0^{\mathsf T}B_{M_0}U,\quad
G_A=V_0^{\mathsf T}B_{M_0}A_{M_0,M_0}U,\quad
G_C=V_0^{\mathsf T}B_{M_0}C_{M_0,M_0}U.
\]
There are no leaked outside-block terms in the advanced pairing: every nonzero input index is at least 8, and every nonzero output read is at most 12.

The fixed certificate verifies that \(G_0,G_A\) are invertible. In particular the middle strictly lower triangular \(5\times5\) matrix \(A_{M_0,M_0}\) has rank four. The only possible nonzero order-four minor uses rows 2--5 and columns 1--4 in middle coordinates; it is the product of its four subdiagonal entries. Thus they are all nonzero. For every \(k=1,\ldots,5\), its \(k\)-th power has rank \(5-k\), with kernel exactly the span of the last \(k\) coordinate axes. Its diagonal clock matrix \(C_{M_0,M_0}\) preserves every one of these kernel spaces.

Use the four columns of \(U\) and any nonzero vector in the one-dimensional kernel of \(V_0^{\mathsf T}B_{M_0}\) as a basis of the five-site space. This is a basis by the invertibility of \(G_0\). In that basis the middle matrices have forms
\[
\mathcal A=\begin{pmatrix}T&\mathbf a\\\mathbf b^{\mathsf T}&\alpha\end{pmatrix},
\qquad
\mathcal C=\begin{pmatrix}S&*\\ *&*\end{pmatrix},
\quad T=G_0^{-1}G_A,\quad S=G_0^{-1}G_C.
\]
Here \(T,S\) are fixed \(4\times4\) matrices. The unknown row \(\mathbf b^{\mathsf T}\) is a **middle-block coupling**, not the tableau weight vector. The two exact identities at the end of §2 imply
\[
\mathbf b^{\mathsf T}e_1=0,\qquad
\ell_0\mathbf a=0,\qquad \ell_0=(G_0)_{0,*}.
\]
For the first, \(Au_0=u_1\) restricts to the middle block because of the prefix-zero condition. For the second, the hidden basis vector has zero read by all \(v_i\), so its advanced read by \(v_0\) vanishes as well, using \(A^\dagger v_0=v_1\). These restrictions leave three coordinates for each coupling.

Our remaining goal is to prove that no choices of these couplings can make \(\mathcal A\) nilpotent with \(\mathcal C\) preserving its kernel flag.

## 4. Nilpotence gives three bilinear equations and a fixed companion form

Write
\[
\chi(Z)=\det(ZI-T)=Z^4+c_3 Z^3+c_2 Z^2+c_1 Z+c_0.
\]
Nilpotence of \(\mathcal A\) gives \(\alpha=c_3\) by trace and the exact block determinant identity
\[
\mathbf b^{\mathsf T}\operatorname{adj}(ZI-T)\mathbf a
 =(Z-\alpha)\chi(Z)-Z^5.
\]
The right side has degree at most three, and the coefficients of the adjugate from degree three down to zero are
\(I,\ T+c_3I,\ T^2+c_3T+c_2I,\ T^3+c_3T^2+c_2T+c_1I\).
Hence this identity determines the four scalars
\[
s_j=\mathbf b^{\mathsf T}T^j\mathbf a,\qquad 0\le j\le3
\]
solely from \(T\), by triangular coefficient comparison. Extend \(s_4,s_5,s_6\) by the characteristic-polynomial recurrence.

Define the fixed Hankel matrix \(K=(s_{i+j})_{0\le i,j\le3}\). Its invertibility is checked in all components. If
\[
H=[\mathbf a,T\mathbf a,T^2\mathbf a,T^3\mathbf a],
\qquad
L=\begin{pmatrix}\mathbf b^{\mathsf T}\\
\mathbf b^{\mathsf T}T\\\mathbf b^{\mathsf T}T^2\\
\mathbf b^{\mathsf T}T^3\end{pmatrix},
\]
then \(LH=K\). Both \(L,H\) are invertible, so both unknown couplings are nonzero. Also \(H^{-1}=K^{-1}L\).

Choose an index \(j_0\le3\) with \(s_{j_0}\ne0\). Every actual pair must satisfy the three homogeneous bilinear equations
\[
s_{j_0}\mathbf b^{\mathsf T}T^j\mathbf a
 -s_j\mathbf b^{\mathsf T}T^{j_0}\mathbf a=0,\quad
0\le j\le3,\ j\ne j_0.                                      \tag{1}
\]
The construction makes no integrality assumption on the actual couplings. We will use a projective coefficient-matrix argument, so their exact affine normalization is unnecessary.

In the basis obtained by changing the four nonhidden coordinates by \(H\), the nilpotent matrix is the **fixed** matrix
\[
A_*=
\begin{pmatrix}T_*&e_1\\(s_0,s_1,s_2,s_3)&c_3\end{pmatrix},
\]
where the columns of \(T_*\) are \(e_2,e_3,e_4,-(c_0,c_1,c_2,c_3)^{\mathsf T}\), by the definition of \(H\) and Cayley--Hamilton. This is similar to the actual regular nilpotent matrix \(\mathcal A\). In fact its block determinant identity gives characteristic polynomial \(Z^5\) and \(e_5\) is cyclic: the top four components of its successive first through fourth advances have leading independent components \(e_1,e_2,e_3,e_4\). In particular
\[
Q=[e_5,A_*e_5,A_*^2e_5,A_*^3e_5,A_*^4e_5]
\]
is invertible. In these coordinates the upper-left block of the transformed \(\mathcal C\) is exactly
\[
H^{-1} S H=K^{-1}L S H.                                    \tag{2}
\]

## 5. The preserved strict kernel flag gives three further bilinear equations

Because the middle clock matrix preserves the kernels of all powers of the middle strict matrix, after the same basis change the transformed clock matrix lies in
\[
\mathcal D=\{Q R Q^{-1}: R\text{ is lower triangular}\}.
\]
Indeed in the cyclic basis \(Q\), \(A_*\) is the downward nilpotent shift, and its successive kernels are the spans of the final coordinate axes. This is a fixed 15-dimensional matrix space.

Let \(\mathcal M\) be the \(16\times15\) matrix whose columns are the upper-left \(4\times4\) blocks, flattened in row-major order, of \(Q E_{ij}Q^{-1}\), \(0\le j\le i\le4\). It describes the projection of the flag-preserving space onto that block. Its rank is **at most thirteen in characteristic zero**, not merely in the residue computation. To see this, put \(q_j=A_*^j e_5\). The kernel contains two independent matrices:
* the projection in the \(Q\) basis onto the line of \(q_0=e_5\), zero on \(q_1,\ldots,q_4\); its entire image is the hidden fifth coordinate;
* the map \(\mathbf x\mapsto (e_5^{\mathsf T}\mathbf x)q_4\); its restriction to the first four coordinates is zero, and its image lies in the smallest nonzero kernel of \(A_*\).

Both preserve the kernel flag and have zero upper-left block. Their images are different independent lines, so they are independent. The fixed certificate checks an order-thirteen nonzero minor of \(\mathcal M\) in each component. Together these facts give rank exactly thirteen and a three-dimensional annihilator of its column space. This rank upper bound is important for lifting the annihilator equations, rather than using an accidental modular rank drop.

Choose a basis \(\nu_1,\nu_2,\nu_3\) of this annihilator. Applying each to (2) gives three more necessary equations
\[
\nu_i\bigl(\operatorname{vec}(K^{-1}L S H)\bigr)=0,
\qquad i=1,2,3.                                             \tag{3}
\]
Each is bilinear in the two unknown couplings: \(L\) is linear in \(\mathbf b\), and \(H\) in \(\mathbf a\). No inverses of the unknown couplings remain.

Choose bases of the three-dimensional spaces \(\ker\ell_0\) and \(\ker e_1^{\mathsf T}\) for the two couplings, respectively. Write their coordinates as \(\mathbf x,\mathbf y\in\mathbb R^3\), both nonzero by §4. Equations (1) and (3) are exactly six polynomials homogeneous of bidegree \((1,1)\) in \((\mathbf x,\mathbf y)\).

## 6. A fixed rank calculation proves these equations impossible

Multiply the six bilinear polynomials by each of the nine monomials \(x_i y_j\). This gives a \(54\times36\) coefficient matrix in the 36 monomials of bidegree \((2,2)\) in the two triples (six quadratics in each group). If this matrix has rank 36 over the characteristic-zero coefficient field, then every such monomial lies in its row span. At a common zero of the six equations every monomial is therefore zero. This is impossible when both \(\mathbf x,\mathbf y\) are nonzero: choose their nonzero coordinates \(x_i,y_j\), and \(x_i^2 y_j^2\ne0\). This proof handles every boundary point too; it is not a modular saturation or a search for integral values of unknowns.

The standalone exact JavaScript replay checks the coefficient matrix at prime 491. This prime gives a simple full split of \(D_5\) at \(45,232,246,260,447\). For each of the twenty ordered distinct host pairs, the two monic harmonic cubics are constructed with all fixed divisions checked. Their quadratic quotients by the known half-clock factors split in \(\mathbb F_{491^2}\) and have distinct roots. Both quotients' roots are computed exactly and their equations checked. Each side has three unordered choices (both remaining roots, or either one plus opposite host), giving \(20\cdot3\cdot3=180\) components. The order of the two harmonic receivers within a prefix does not change its zero-space. Components are counted as 20 without an early cross, 80 with exactly one, and 80 with two.

The checker constructs the four-dimensional model spaces in §2 by exact linear elimination, checks the indicated basis ranks and seed relations, forms the three polynomial integral matrices exactly, and checks their required determinant guards. The characteristic polynomial is calculated by the five distinct exact determinant evaluations of a degree-four polynomial. It constructs the Hankel matrix, the fixed companion nilpotent and cyclic basis, checks nilpotence and its rank, then computes the rank-thirteen projection and a basis of its three-dimensional annihilator. It forms exactly the six bilinear polynomials (1),(3) as coefficient arrays, and chooses a nonzero order-36 minor of their degree-\((2,2)\) coefficient matrix in every component. All field operations are exact (two base-field integer coordinates in the quadratic extension, with intermediate integer products within JavaScript's exact integer range).

The products over all components of the checked determinants of \(G_0,G_A,K\), the selected projection rank-thirteen minors, and the selected Macaulay rank-36 minors are respectively
\[
380,\ 400,\ 445,\ 120,\ 306\pmod{491}.
\]
Each component has a \(54\times36\) matrix of rank 36.

For characteristic-zero transfer, fix any ordered algebraic roots \(p,q\) and either choice of the two quadratic harmonic roots as required by an actual tableau. Extend a place above 491 to their splitting field. The fixed normalizations have unit leading coefficients and denominators under that place, and the quadratic roots are integral by their monic equations. Their reductions occur among the complete explicit components. All pivot choices in the associated linear eliminations may be lifted using the same unit pivot minors at that component. In particular the \(4\times3\) inlet matrices have rank exactly three, the two model equations rank two, and their chosen kernel bases lift with those same denominators. The basis-completion minor is nonzero; its seed vectors belong to the actual model space by §2. The projection rank cannot increase in characteristic zero by the independent kernel maps proved in §5. Its rank-thirteen minor is a unit, so the chosen modular annihilator basis lifts to an exact three-row characteristic-zero annihilator, using its unit pivots. Every other inverse used is a checked unit.

Thus the actual fixed-coefficient polynomial system has a coefficient matrix reducing exactly to the tested matrix with a nonzero order-36 minor. This proves the rank 36 in characteristic zero. We have not reduced the unknown middle entries, abscissae, couplings, or any affine pole value. The rank argument is over the coefficient field of the fixed harmonic clocks, and excludes common zeros over any field extension. This proves the middle-block obstruction.

## 7. Application to the complete lower-marker chart

The preceding [uniform-square and endpoint-marker theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-endpoint-uniform-exit/README.md) gives distinct fixed hosts \(p=c_4=c_5,\ q=c_{15}=c_{16}\), each with three nondirty peers, and the complementary cubic at every other nondirty nonliteral-endpoint nonhost position. It excludes the identically zero square coefficient. The genuine quadratic support has either two or three physical peers. The three-peer case is already closed by the [complete triple-quadratic theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-triple-quadratic-complete/README.md) and its preceding one/no-cross exits. For two quadratic peers the [complete constant-coefficient theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-double-constant-complete/README.md) and the [host-root exit](../erk12-nineteen-aligned-five-seven-two-escape-full-image-double-affine-host-root-exit/README.md) exclude the constant and affine-at-host possibilities. They leave precisely a genuinely affine coefficient with root away from the two hosts.

In each of the unoccupied, singly occupied and doubly occupied exterior affine-root cases, §3 of the [affine pole-moment theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-double-affine-pole-moments/README.md) proves exactly the first-seven hypotheses of §1, including the exceptional-clock checks. The new obstruction excludes all of these simultaneously, independently of where the two third host peers or exceptional exterior peers actually occur later. This finishes the full-image lower-marker chart. The argument leaves the independent fifth-head marker and other image/core/rank charts separate; it does not improve the unrestricted real ERK12 interval.

    sha256sum -c SHA256SUMS
    set -o pipefail
    node replay.js | diff -u replay.expected.txt -
