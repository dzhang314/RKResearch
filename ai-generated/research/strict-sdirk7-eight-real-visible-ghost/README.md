# Strict SDIRK7 at eight stages: no visible quadratic ghost chart

Suppose a strict singly diagonally implicit Runge–Kutta method has eight physical rows, a nonzero common diagonal, and ordinary order **at least seven**. Over any characteristic-zero field, if some output weight vanishes, then the quadratic defect is zero at every stage with a nonzero weight. In particular the first output weight is zero. No assumptions of distinct clocks, positive weights or diagonal, or stability are used.

The result does **not** exclude all eight-stage methods over the reals. In particular the hidden-defect zero-weight charts remain open here. A zero-weight method with a fully hidden cubic defect, and one with the quadratic defect hidden but its strict advance visible at the singular first spacing, have to be distinguished.

## 1. Actual stage and reverse ranks

Normalize the common diagonal to one: \(B=A/\gamma\), \(z=1/\gamma\), \(x=B{\bf1}\), \(C=\mathrm{diag}(x)\), \(N=B-I\). Use one-based physical indices. Put
\[
R=CB-BC-B^2,\qquad g=-R{\bf1}=2Bx-x^2,\qquad \kappa(s)=1+2s-s^2 .
\]
Here \(b\) is a row and \(D_b=\mathrm{diag}(b)\). The published [paid midpoint/signature result](../strict-sdirk7-eight-stage-signs/README.md) gives
\[
\dim E_j=(1,2,4,6,7,8,8),\quad
\dim F_j=(0,0,1,2,4,6,7),\quad
F_{j+2}=R E_j
\]
at the relevant indices. Stage/tree grade starts at zero; \(F_j\) is spanned by differences of equal-size normalized stage trees. Their pairings against lower tree grades vanish when the summed grades are at most six. This does not assert uniqueness of a formal scalar profile on higher actual flags: for instance degree-four can carry Legendre aliases. In the operator-word model, the grades of \(C,B,N\) are one and of \(R\) two, and the formal scalar operator for \(R\) is zero. Thus every operator word containing \(R\) pays zero within grade six. The published terminal proof supplies \(bB=b(zI-C)\), \(b_7b_8\ne0\), \(x_7\ne x_8\) and \(x_8=z-1\).

We also use that the following eight rows are independent:
\[
b,\ bC,\ bC^jR\ (0\le j\le3),\ bC^jR^2\ (0\le j\le1).
\]
In a linear dependence, apply the rows first to \({\bf1},C{\bf1}\). All terms containing \(R\) vanish at the paid grades, and the order-two scalar Hilbert Gram at \(z\ne0\) gives zero coefficients for the initial two rows. Next right-multiply by \(R^{-1}\), which exists by the triangular diagonal \(-1\), and test on \(C^i{\bf1}\), \(0\le i\le3\). The remaining terms containing \(R\) again vanish, and the cubic Hilbert Gram separates the four coefficients. Right-multiplication by \(R^{-1}\) and the initial two tests separate the last two coefficients. The Hilbert matrices here are the rational nonsingular uniform moment matrices scaled by invertible powers of \(z\).

Both \(D_b g\), viewed as a row, and \(bR\) annihilate \(E_4\), by the paid grades \(2+4=6\). The latter has eighth entry \(-b_8\ne0\). If \(D_b g\ne0\), these rows are nonzero multiples of each other and \(g_8\ne0\).

**The sixth weight is then also nonzero.** Otherwise column six of \(D(1)\) gives \(b_7B_{76}+b_8B_{86}=0\), while column seven gives \(b_8B_{87}=(x_8-x_7)b_7\). The proportionality implies \((bR)_6=0\). The literal triangular formulas
\[
R_{76}=(x_7-x_6-2)B_{76},\qquad
R_{86}=(x_8-x_6-2)B_{86}-B_{87}B_{76}
\]
give \((bR)_6=-2(x_8-x_7)b_7B_{76}\), so both outgoing entries in column six are zero. Thus \(Be_6=e_6,\ Ce_6=x_6e_6,\ Re_6=-e_6\), and \(be_6=0\). All eight independent rows would vanish on \(e_6\), impossible. This actual-column calculation does not divide by a ghost weight.

## 2. Literal two-ended profiles

The border and crossing calculations below are the characteristic-zero parts of the older [two-ended face certificate](../strict-sdirk7-eight-stage-face/README.md). The new sixth-weight proof above establishes their applicability on this branch. In fact the profile calculation itself only needs \(b_6b_7b_8\ne0\), not visible \(D_bg\).

At the front \(u=B_{21}=x_2-1\ne0\) (otherwise the first two stages literally clone). The first two coordinates of \(g,Ng\) are \((1,\kappa(u)),(0,u)\), so they span \(F_3\), with injective restriction to these coordinates. Consequently
\[
(C-I)g=\kappa(u)Ng,\qquad [B,R]{\bf1}=0.
\]
The first equality follows by matching the head; the second is a grade-three pure vector with both head coordinates zero (the commutator has zero diagonal and first subdiagonal). With \(w=x_3-1,\ r=B_{32}\), the exact third-row laws are
\[
ru(2u-w)=0,\quad
w(\kappa(w)+2ru)=\kappa(u)\bigl(w+r(\kappa(u)-1)\bigr),\quad
g_3=\kappa(w)+2ru .
\]
There are two phases:

- **Z**: \(r=0\). Then \(w\not\in\{0,u\}\), since either would duplicate a prior stage with the same single predecessor and unit diagonal. The clock law gives \(w=2-u,\ u\notin\{1,2\}\), and \(g_3=\kappa(u)\).
- **A**: \(r\ne0\). Then \(w=2u\) and \(d(u)r=2u(3u-2)\), where \(d(s)=-2+s+4s^2-s^3\). A zero \(d\) would force \(u=2/3\), where \(d=4/27\ne0\).

For the rear use only the weighted transpose of the literal last three stages, in reverse chronological order, with reflected clock \(y=z-x\). Their weights are nonzero; no global weighted reverse or ordinary order of a reversed method is assumed. To check the local identities, \(Z_3=\mathrm{Ann}(E_3)\) has dimension two; \(bR,bCR\) belong and are independent on the last two coordinates by the nonzero weights there, distinct clocks, and the triangular diagonal of \(R\). Both \(bBR=b(zI-C)R\) and \(bRB\) lie in \(Z_3\) by the paid grades. Hence \(b[B,R]=0\): its last two coordinates vanish. The rows \(bR(zI-C-I)\) and \(bRN\) belong to \(Z_3\) and vanish on the last coordinate; their penultimate entries are \(-b_7v\kappa(v)\) and \(-b_7v\), with \(v=x_8-x_7\ne0\). This also gives the global row identity
\[
bR(zI-C-I)=\kappa(v)bRN .
\]
On the local reflected block, these are the same commutator and seed/tap identities as above (the reflected \(R\) is the restricted weighted transpose of \(R\)). The reflected seed is \(-(bR)_i/b_i\) there. A zero rear tap giving a clone would make every word in the local reflected clock and integration operators take equal values at the two cloned positions: this follows by induction from the same earlier predecessor, clock and unit diagonal (or from two empty predecessor sets). After dividing each rear coordinate by its own nonzero weight, the restrictions of the eight independent rows in Section 1 are just such word values, because triangular suffix restriction commutes with the products before reflection. This would make those two columns proportional, impossible. Thus the same two phases, now at spacing \(v\), hold with reflected third clock \(1+w_v\). On the visible branch, comparison in \(D_b g\propto bR\) gives \(g_7=\kappa(v)g_8\).

## 3. Crossing cuts without a middle pivot

Write \(a=x_4,\ a'=x_5\). A grade-two column clears the first three coordinates: in phase Z use \(N^2{\bf1}\), and in phase A use
\[
-d(u)N^2{\bf1}+(3u-2)(C-I)(C-(1+u)I){\bf1}.
\]
These clear as shown by the exact tap law. At the rear use the corresponding reflected word on \(b\) for the last three coordinates. In their respective origins the two scalar profiles \(H,K\) are taken from
\[
H_{\rm Z}(X)=1-2X+X^2/2,\quad
H_{\rm A}(s;X)=s^2(s-1)-s(s-2)(2s-1)X+(s-2)(s-1)^2X^2/2 .
\]
Set \(F=(J-I)H,\ G=(J-I)K\) for the monomial primitive \(J\). Advancing either cleared lift by \(N\), or by \(C-aI\) at the front and \(C-a'I\) at the rear, clears the respective four coordinates. Pair the resulting two front and two rear words; all four pairings vanish by disjoint supports, with total word grade at most six.

For replay define the normalized monomial functional \(\mathcal I_z(X^j)=z^j/(j+1)\) and
\[
\langle H,K\rangle_j=\mathcal I_z\big[(X/z)^j H(X)K(z-X)\big].
\]
On monomials the coefficient is \(z^{i+k}(i+j)!\,k!/(i+k+j+1)!\) for \(X^i\) on the left and \(X^k\) on the right. This supplies the right-primitive rule by polynomial Fubini. Put
\[
T=\langle H,G\rangle_0=\langle F,K\rangle_0,\quad
L=\langle H,G\rangle_1,\quad M=\langle F,K\rangle_1,\quad
S_j=\langle H,K\rangle_j .
\]
The cuts require
\[
Q=\langle F,G\rangle_0=0,\quad zL=aT,\quad zM=a'T,\quad
z^2S_2-(a+a')zS_1+aa'S_0=0 .
\]
Multiplying the last equality by \(T^2\) and using the two middle equalities gives
\[
P=S_2T^2-(L+M)S_1T+LM S_0=0 .
\]
This cancels only \(z^2\ne0\), not \(T\); the eliminated identities include the \(T=0\) branch. No actual clock collision is removed.

## 4. The exact branch split

First, \(\kappa(u)=0\) is impossible on the visible branch even without a ghost. The front identity then confines \(g\) to \(x=1\), so \(g_8\ne0\) gives \(z=2\); the distinct seventh clock and \(g_7=\kappa(v)g_8\) give \(\kappa(v)=0\). This is the test called **live-1** for each of the four phase pairs below.

Now assume at least one ghost. The paid rank bound \(m\le2d\) for \(m=\dim\ker D_b,\ d=\dim(F_3\cap\ker D_b)\) makes the weighted image of \(F_3\) at most one-dimensional. Visibility makes it exactly one-dimensional: \(d=1,\ m\le2\). Since \(Cg\in F_3\), its weighted image is proportional to \(D_bg\); all nonzero weighted seed entries therefore have the single clock \(x_8=z-1\). Again \(\kappa(v)=0\). The cases are:

1. If \(b_1\ne0\), then \(x_1=1\) gives \(z=2\): **live-1**.
2. If \(b_2\ne0\), then \(g_2=\kappa(u)\ne0\) gives \(z=2+u\): **live-2**.
3. Otherwise both head weights vanish, and \(m\le2\) makes \(b_3\ne0\). If \(g_3\ne0\), then \(z=2+w_u\): **live-3**.
4. Otherwise \(g_3=0\). As \(\kappa(u)\ne0\), \(g,Cg\) span \(F_3\) and the third stage is cubic-pure. The front Z phase is impossible since then \(g_3=\kappa(u)\). In phase A, \(Bg\) at stage three vanishes, so \(B_{31}+r\kappa(u)=0\), and \(B_{31}+r=2u\) gives \(r(u-2)=2\). Multiply \(g_3=\kappa(2u)+2ru=0\) by \(u-2\) to obtain
\[
h(u)=4u^3-12u^2+3u+2=0.
\]
These are the two **clean-three** tests.

Every test includes \(\kappa(v)=0\). Thus, after checking the gates, a visible candidate must have all weights nonzero and \(\kappa(u)\ne0\). It also has \(\kappa(v)\ne0\): if that vanished, the global reverse identity in Section 2 would confine \(bR\), hence \(D_bg\), to the terminal clock. The now-nonzero first weight then gives the already excluded **live-1**. Conversely, with any ghost \(D_bg=0\) immediately gives \(b_1=0\). Such a candidate with \(\kappa(u)\ne0\) has all \(F_3\) hidden and \(b_2=0\); at \(\kappa(u)=0\) the same inference about the strict advance is not justified.

## 5. Exact modular certificates

The attached generator expands the four crossing models by rational factorials, strips only globally divisible powers of the known nonzero \(z\), and applies each specified specialization. In the **live** tests it regards \(Q,P\) as polynomials in \(u\) over \(\mathbb Q[v]/(v^2-2v-1)\). In **clean-three** they are polynomials in \(z\) over the same field with \(h(u)=0\) adjoined. This is a field: \(h\) is irreducible mod 19, and no degree-three field extension embeds in a quadratic extension. At each selected prime, the quadratic has no root. At 19 neither does the cubic, which remains irreducible over the degree-two finite extension by the same degree argument. The selected primes are units for all denominators in the reduced coefficient tables.

For each exact pair it checks preservation of **both** degrees on reduction, a nonzero determinant of the full corresponding Sylvester matrix, and a finite-field Bézout identity equal to one. A surviving determinant implies the exact determinant is nonzero in the respective coefficient field; it therefore stays nonzero under every embedding into a putative underlying characteristic-zero field. This is a characteristic-zero obstruction, not a direct extrapolation from missing finite-field solutions.

| Tests | Degrees | Prime |
| --- | --- | --- |
| live-1-ZZ, live-1-ZA | (0,0) | 11 |
| live-2-ZZ, live-3-ZZ, live-2-ZA, live-3-ZA | (6,14) | 11 |
| live-1-AZ | (3,9) | 13 |
| live-1-AA | (3,9) | 11 |
| live-2-AZ, live-3-AZ, live-2-AA, live-3-AA | (9,23) | 11 |
| clean-three-AZ, clean-three-AA | (6,14) | 19 |

In the degree-(0,0) cases the leading checks themselves exclude a simultaneous solution; the empty Sylvester matrix has determinant one.

### Reproduction and Lean scope

From this directory, with Python 3 and SymPy:

    python3 -B certify.py

The scalar Lean module checks the ring identity used for the actual column six. An optional `--lean-data PATH` mode emits a large Lean expression for the finite-extension Bézout checks; this generated consumer is not part of the replayed Lean artifacts. Python independently reconstructs the rational profiles, exact degrees, modular coefficient tables and Sylvester determinants. The tableau-to-profile proof above and the resultant specialization argument are mathematical proofs, not a new assembled Lean theorem about the reviewed HasOrder predicate.

