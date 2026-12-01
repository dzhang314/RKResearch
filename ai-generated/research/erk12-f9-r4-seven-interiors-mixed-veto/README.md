# A true mixed-root veto for the seven-interior F9/R4 width-20 splice

Use the literal \(F_9,D_F\) forward bank of the exact 21-stage
construction, with the genuine source ranks verified in the
[Radau witness](../erk12-twenty-f9-r4-radau-eleven/README.md).
Use a four-row old reverse bank with the true quadratic frame
and literal truthful last old clock \(r\) (so its actual \(V_3,B_4\)
are as in the [four-row classification](../erk12-four-reverse-bank-true-cubic-rank/README.md)).
Use seven distinct live nonendpoint scalar clocks, with \(r\)
one of them. Additional endpoint scalar clocks, if present, are
nontransmitting. The scalar rule is exact through degree eleven;
strict causal scalar innovations and the signed old-copy
normalization are as in the Radau packet. This includes the
new nine-site layout with two silent scalar endpoint folds:
there are \(9+4+4+9\) raw rows and the four old negative
folds and two forward endpoint folds leave exactly 20 slots.

The real obstruction below allows arbitrary chronology, signed
weights and exterior abscissae. Suppose the last **interior**
scalar clock \(\ell\) is not \(1/2\). If any of the two adjacent
coefficients \(\eta_h\) on \(U_6\) is nonzero, ordinary order
twelve is impossible. If both vanish, the actual cubic defect
must be rank one and supported only at a literal first
midpoint. The separate midpoint-first packet treats that
case for the two-endpoint nine-site quadrature. Nothing here
excludes an interior midpoint in the last position.

## Genuine spaces and the new mixed tree

Use reverse coordinate \(Y=1-X\), \(J=Y(1-Y)\),
\(K=J(2Y-1)\), \(B=Y(Y-r)\). The actual source spaces are
\(U_6=K\langle1,(2Y-1)^2\rangle\), \(U_4=K\mathcal P_3\),
\(U_8=K\mathcal P_4\), with original rooted sizes described
in the Radau packet. When \(g\in U_j\) we mean that its
reflected forward discrepancy \(g(1-Y)\) lies in this space.
The actual short reverse excess \(V_3=B\mathcal P_1\),
and its clock-prefix spaces are \(B_4=B\mathcal P_2\),
\(B_5=B\mathcal P_3\). Write
\[
 \delta_i(f)=\sum_{j<i}\Gamma_{ij}f(y_j)-I_{y_i}f,\quad
 E_g(f)=\sum_i\lambda_i g(1-y_i)\delta_i(f),\quad
 C_{g,j}=\sum_i\lambda_i g(1-y_i)\Gamma_{ij}.
\]
Silent scalar endpoints do not contribute to these source
moments or to the relevant \(C\) rows. The order-twelve
prerequisites \(E_{U_8}(V_3)=E_{U_4}(B_4)=E_{U_6}(B_5)=0\)
are obtained by prime sources of sizes six, seven and eight,
and by leading zero/one/two extra leaf siblings, as in the
Radau fibre proof. The actual unary-pair identities are
\[
 C_h\cdot\delta(\sigma)+\eta_h I_r\sigma=0
 \quad(h\in U_6,\ \sigma\in B_4),
 \qquad \eta_h=E_h(Y)/r.                                    \tag{1}
\]
For \(\sigma\in V_3\) they use the size-six source and
actual size-seven unary parent at total size eleven.
For its extra clock prefix they are literal sizes six/seven
under one additional leaf, at size twelve; adding the leaf
creates only later source contexts of length at most two.
These identities use the paid \(B_4,B_5\) moments and the
actual next old primitive at \(r\), equal to \(I_r\sigma\)
as explained in the Radau packet.

There is a **different** size-twelve condition. For a real
source tree \(\tau\) of size six with discrepancy \(h\), use
the actual size-eight parent \(T=[\tau,\bullet]\) (one
extra leaf sibling), under the same outside word \(W\) of
length three. Its two source contributions have the same
total size twelve: \(8+3+1=6+5+1=12\). They are
\({\cal R}_{\rho_T}(W)+{\cal R}_h(XLW)\), with \(X=1-Y\)
the primal clock multiplication. The other source exposures
have length at most two and vanish. The nominal factors
of the leaf are literally \(X\).

At forward \(X=0,1/2,1\), the actual incoming rows equal
\(I_X D_F\). For any size-six original profile, this gives
\[
                   \rho_T-XI_X h\in U_8
\]
because both polynomials have degree at most seven and their
difference vanishes at the three indicated points. The
rational replay checks this on all 20 original size-six
sources, not just on a nominal basis. Hence \(E_{\rho_T}(V_3)\)
can be replaced by \(E_{XI_X h}(V_3)\).
The scalar value defect of \(XLW\) is \(X\delta(\sigma)\),
and its next old excess, modulo \(B_5\), is
\(((1-r)I_r\sigma/r)Y\): at \(r\) it is the actual old
primitive multiplied by \(1-r\). The true summed residual
at size twelve therefore reduces to
\[
 (1-r)\eta_h I_r\sigma+C_h\cdot(1-Y)\delta(\sigma).
\]
Subtract \((1-r)\) times the already-earned size-eleven
identity (1) on \(V_3\). This last subtraction uses a smaller
ordinary order identity, not an assertion that it is itself
another size-twelve tree. The new mixed gate is
\[
                  C_h\cdot(Y-r)\delta(\sigma)=0
                       \quad(h\in U_6,\ \sigma\in V_3).     \tag{2}
\]

## Real rank obstruction

The weighted \(U_4,U_8\) spaces have ranks 4 and 5 on the
seven interior coordinates. There are at least six \(K\)-live
distinct coordinates, since only \(1/2\) can be a zero of
\(K\) among nonendpoint sites, and every scalar mass is live.
The rank claims follow by polynomial evaluation. Denote the
orthogonal complements of the two weighted row spaces by
\(N_4,N_8\), of dimensions 3 and 2.

First, if \(0\ne h\in U_6\) and \(\eta_h=0\), then
\(C_h\) is not in the weighted \(U_4\) space. Indeed the four
\(B_5\) moments and \(E_h(Y)=0\) give exact moments on
\(Y\mathcal P_4\). Put \(F_h(Y)=I_{1-Y}h\).
If \(C_h=\lambda K S\) with \(\deg S\le3\), degree-eleven
Fubini and quadrature imply
\[
 \int_0^1 Y^2(1-Y)
  \bigl((2Y-1)S-F_h/J\bigr)P(Y)\,dY=0
       \quad(P\in\mathcal P_4).
\]
The expression in parentheses is in \(\mathcal P_4\) and
can serve as \(P\); positivity forces it to vanish. This
makes \(C_h=\lambda F_h\), so \(F_h(1/2)=0\).
The true primitives on the two basis rows are
\(J^2/2,\ J^2/2-4J^3/3\). The only nonzero midpoint-zero
line is proportional to \(J^2(2Y-1)^2/3\), which is not
zero at any nonendpoint \(\ell\ne1/2\). But \(C_{h,\ell}=0\)
literally by chronology and silent endpoints. Contradiction.

If some \(\eta_h\ne0\), then \(\delta(V_3)\) has rank exactly
two. A vector in its kernel must be killed by \(I_r\) by
(1) and by the first actual scalar primitive \(I_p\).
For \(p\ne r\), their determinant on \(B,YB\) is
\(p^2r^3(p-r)^2/24\) up to ordering, hence nonzero.
If \(p=r\), the second actual scalar clock \(s\) has no
nonzero preceding \(B\)-read, since both \(B,YB\) vanish at
\(r\) and endpoints are nontransmitting. Its row therefore
reads \(-I_s\) on \(V_3\) and supplies the same nonzero
determinant with \(s\) in place of \(p\).
Thus \(\delta(V_3)=N_8\).

Take a nonzero \(h\in U_6\) with \(\eta_h=0\), which
exists by dimension two. Equations (1) and (2) show that
both \(C_h\) and \(YC_h\) annihilate \(N_8\); both are
weighted evaluations of \(K\mathcal P_4\). Let their
polynomial factors be \(S,T\) in \(\mathcal P_4\).
At at least six \(K\)-live sites \(YS-T=0\); its degree
is at most five, so it vanishes identically. Thus
\(\deg S\le3\) and \(C_h\) belongs to weighted \(U_4\),
contradicting the real Gram/last-site observation.

If every \(\eta_h=0\), the two \(C_h\) classes modulo
weighted \(U_4\) are independent by the same observation.
Equation (1) and \(\delta(B_4)\subset N_4\) therefore force
\(\operatorname{rank}\delta(B_4)\le1\). The first row
on \(B,YB\) is nonzero: its two nominal primitives cannot
both vanish at a nonzero \(p\). Thus \(\delta(V_3)\ne0\).
For a nonzero line generator \(D\), both \(D,YD\) belong
to \(N_4\), since \(Y U_4\subset U_8\). Both are killed
by the two \(C_h\) rows via (1),(2). They must be dependent
in the one-dimensional common kernel inside \(N_4\).
Since the clocks are distinct, \(D\) is supported at one
coordinate. The only possible one from \(D\in N_8\) is
the midpoint and, by the nonzero first row, it must be first.
Its \(C_h\) column is zero by (1), despite its strictly
nonzero scalar mass. This is the remaining singular case.

## Replay

Run python3 -B verify.py and sha256sum -c MANIFEST.sha256.
The replay checks all true forward mixed-source pairs
against the canonical rational bank, the first-primitive
determinant and the real primitive polynomials. SymPy and
the linked Radau packet are required; no native build.
