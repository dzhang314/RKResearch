# Full-eleven M4-double: complete exclusion of a visible cubic with one forward invariant direction

**Scoped theorem.** No real ordinary lower-triangular width-twenty order-fourteen tableau of original rank tuple
\[
                 (e_6,e_7,e_8,e_9,e_{10},e_{11})=(13,15,16,17,19,20)
\]
has one-dimensional reverse and forward invariant cores, live numerical \(q\)-pools, and true reflected cubic \(d\notin U_r\). This closes the entire visible-cubic rank-one-forward cell. The invisible cubic \(d\in U_r\) and higher forward ranks remain separate.

## 1. The genuine quartic and its clean-supported contrast

Use the [one-core live profile dispatch](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-one-core-live-profile-dispatch/README.md). Its exact rank-one saturation gives \(C(2)\), the literal terminal-one and zero-origin data,
\[
 F_3=U_f,\quad F_6=U_f+h\mathcal P_4,\quad
 F_7=U_f+h\mathcal P_5,\quad bF_6\subset U_r
\]
(the last product is coordinatewise), and the eight positive ordinary Lobatto pools. There are exactly ten nonzero head pools \(H_x=[qh]_x\). At each clock, modulo \(U_r\), the fibre consists precisely of its forward invariant part, one scalar direction when the ordinary pool \(B_x=[b]_x\ne0\), and one head direction when \(H_x\ne0\). The reverse core is supported at its single forward clock \(\tau\).

Write \(d=\lambda q+u_d\), with \(\lambda\ne0,\ u_d\in U_r\). By the genuine third-grade hiding, every \(F_3\) vector \(f\) has \(qf=0\) and \(bf\in M_3\cap U_r=0\), so these products vanish pointwise. The actual nonzero joint grade-three class indicator \(m\) spans \(U_f=F_3\), and has one numerical clock and \(b_i=q_i=0\) on its support. The reverse core is invariant under multiplication by \(m\) (the joint-class proof of the ingress), so it is supported either entirely on that mask or entirely off it.

In particular \(h\) is pointwise zero on the actual mask. To see this even if that mask contains the reverse relation, every clock-local vector on its support orthogonal to \(U_r\) lies in \(U_f\) by the exact local characterization: its two pointwise ordinary/head products vanish. Since \(h\perp U_f\) and \(h\perp U_r\), its restriction to that support is therefore zero. This also shows that the mask contains just one raw coordinate, or two if it contains the sole reverse relation.

Because \(f_4\ge2>1=\dim U_f\) and the zero-profile kernel lies in \(U_f\), the genuine quartic profile is nonzero. The dispatch proves precisely two off-core weighted clean rows at the literal origin and a proper root \(r\) of \(D=L_7'/56\), and that \(\tau\) is a second, distinct proper root of \(D\). The scalar profile is proportional to the degree-four polynomial
\[
                           P(x)=\frac{D(x)}{(x-r)(x-\tau)} .
\]
Normalize it to be monic (the scale of \(f\) is changed correspondingly). Choose a genuine \(f\in F_4\) with this profile; subtract its actual \(U_f\) component, obtaining \(f=hR(C)\) for some nonzero \(R\in\mathcal P_2\) by the lower clock cap. Its true product identity and off-core values are
\[
                      d f=u'+\lambda qP(C),\quad u'\in U_r,
                  \qquad f_i=P(c_i)\ (c_i\ne\tau,\ q_i\ne0).
\tag{1}
\]
No profile is assumed at the actual core clock.

Let \(\Theta\in E_4\) be \(P(\mathbf c)-f\) with its constant scalar value on the single actual mask subtracted by \(m\). This is a true grade-four representative with scalar polynomial \(P\). At any off-core row with \(h_i\ne0\) we have \(q_i\ne0\): the actual ordinary product \(bh\in U_r\) is zero there, and if both \(b_i=q_i=0\) then the localized axis belongs to \(U_f\), contradicting \(h\perp U_f\). Thus
\[
                         \Theta_i h_i=0\quad(c_i\ne\tau).
\tag{2}
\]

## 2. Restore the actual core-clock values

If \(H_\tau=0\), then \(h\) is zero on the whole core fibre. Indeed \(B_\tau>0\) on the proper Lobatto root and its saturated quotient trace is just the local \(U_f\) and the unit. The local ordinary pairing of \(h\) is zero, and \(h\perp U_f\), so its possible scalar and invariant components are both zero.

If \(H_\tau\ne0\) but \(R(\tau)=0\), the true vector \(f\) is zero throughout that fibre. On its nonmask rows \(\Theta=P(\tau)\); on the mask \(h=0\). Therefore by (2) the actual product \(\Theta h\) is clock-local at \(\tau\) and equals \(P(\tau)h\) there. The genuine \(E_4F_6\subset E_{10}\) product is annihilated by \(d\in M_3\). On the other hand \(u_d\perp h\) locally at \(\tau\), so
\[
                        d^{\mathsf T}(\Theta h)
                               =\lambda P(\tau)H_\tau\ne0 ,
\]
a contradiction. This eliminates the actual pole case without a division by \(R(\tau)\).

It remains that \(H_\tau\ne0,\ R(\tau)\ne0\). The raw unmasked core fibre has dimension two if the reverse relation is within the mask, and dimension three otherwise, by exact local saturation. Its \(h\)-values cannot be constant, since \(B_\tau>0\), its ordinary \(h\)-pool is zero, and \(H_\tau\ne0\). If there are three unmasked raw coordinates and reverse relation \(u\), then
\[
             \sum u_i=\sum u_i h_i=\sum u_i h_i^2=0.
\]
The first two sums are the actual local annihilations of the unit and \(h\). The third follows from the genuine \(f^2\in E_8\) and \(u\in U_r\subset M_4\), since \(f_i=R(\tau)h_i\) and the factor is nonzero. Three distinct \(h\)-values would give an invertible three-site Vandermonde and \(u=0\). Consequently there are exactly two amplitude classes; the reverse local line, if on the unmasked fibre, is a difference within the duplicate class and has zero sum on each class. If the relation lies in the mask, these class sums are zero directly as well.

Because \(bh\in U_r\), the ordinary \(h\)-product sum on each class vanishes. Since their total ordinary pool is nonzero, one amplitude must be zero; the other is some \(h_*\ne0\) with nonzero \(q\)-pool from \(H_\tau\ne0\). Pool (1) on this nonzero class. The \(U_r\) contributions sum to zero there, while \(f\) has value \(h_*R(\tau)\) and \(d\) has pooled value \(\lambda[q]_{\rm class}\). Thus \(h_*R(\tau)=P(\tau)\). The profile at every actual live head at the core clock is now paid, too.

In each surviving case \(\Theta\) is supported solely on unmasked head-zero rows throughout the original tableau. Those rows have the fixed Lobatto clocks from the actual terminal identity \(e_s=xD(\mathbf c)+u_s+hS(C)\). Its only possible nonzero labels are \(0,r,\tau,1\), since \(P\) vanishes at the other four roots of \(D\). In particular \(\Theta\) has the nonzero value \(P(r)\) at the actual off-core proper clean \(r\). At the terminal its value is \(P(1)\), and the literal terminal is last. This is a physical support statement even if the core clean class contains two raw copies.

## 3. First-current commutator refunds the proper diagonal

The actual input \(C\Theta\) has grade five and scalar polynomial \(xP\). Its first nonzero physical coordinate is at a proper clean clock \(a\in\{r,\tau\}\), since its origin values are zero and a nonzero proper value precedes the terminal. At that row the genuine commutator \((CA-AC-A^2)(C\Theta)\) belongs to \(F_7=U_f+h\mathcal P_5\), by \(xJ-Jx=J^2\) for the scalar primitive. It vanishes at the clean row. By lower triangularity its value is minus the actual diagonal squared times the nonzero first-current input, so the diagonal is zero. Hence \(A(C\Theta)\) is zero at that actual row. Its scalar primitive is \(J[xP](a)\) and its actual error lies in \(F_6\), also zero there. Thus
\[
                                  J[xP](a)=0.
\tag{3}
\]

The replay gives a small exact obstruction to (3). The six distinct roots of
\[
 D(x)=429x^6-1287x^5+1485x^4-825x^3+225x^2-27x+1
\]
reduce injectively at the split prime \(1361\) to
\[
                              228,425,610,752,937,1134.
\]
The leading coefficient is a unit and the six residues are distinct. For each of the thirty ordered choices of \(a\) and the other distinct root, form the monic quartic on the remaining four roots and evaluate \(J[xP](a)\). The product of these thirty residues is \(1033\ne0\pmod{1361}\). The replay constructs all these polynomials and integrals directly. The actual roots of \(D\) are integral at any prime above \(1361\) in its splitting field by the unit-leading monic normalization. Their reductions are therefore among these six distinct residues, and every primitive denominator is a unit (at most six). An actual zero integral would reduce to zero in one of the checked ordered cases. This contradicts (3).

The proof covers both placements of the local reverse relation, repeated clean representatives and the actual possible pole at the core clock. It establishes the complete scoped exclusion, not a new unrestricted DIRK14 stage bound or a whole-tableau Lean certificate.

## Replay

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
