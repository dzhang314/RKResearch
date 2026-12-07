# Full-eleven M4-double: rank-one forward fifth-rank and low-profile exclusions

**Scoped theorem.** In the original real ordinary width-twenty order-fourteen rank tuple
\[
 (e_6,e_7,e_8,e_9,e_{10},e_{11})=(13,15,16,17,19,20)
\]
with one reverse and one forward invariant direction and live numerical \(q\)-pools, \(f_5=5\) is impossible. If \(f_5=4\), write the moving fifth space as \(hV\), \(V\subset\mathcal P_3\), and the moving fourth as \(h\mathbb RR\). With \(\gcd V=1\), the polynomial profile \(hR=T\) on the actual head rows must have degree five, and \(V=\mathcal P_2\). The other possible rank-four fifth has \(V=L\mathcal P_2\) for an affine \(L\), with the actual rational profile recorded below. These deductions hold independently of whether \(d\in U_r\). They do not yet exclude \(f_5=3\) or the two stated rank-four fifth cases.

## 1. Genuine mixed products at grade nine

Use the [rank-one fourth-rank exclusion](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-one-core-live-rankone-fourth-exclusion/README.md). Its actual local saturation gives \(C(2),F_3=U_f=\mathbb R m\) for one genuine localized mask indicator, \(h\) pointwise zero on that mask, and exactly ten distinct head support labels. Every local ordinary weighted pairing of \(F_6\) is zero, with the stronger \(bF_6\subset U_r\), where \(U_r\) is the one localized reverse relation. The ordinary pools are the eight positive Lobatto weights. Also
\[
 F_4=U_f+\mathbb R hR,\quad 0\ne R\in\mathcal P_2,\qquad
 F_5=U_f+hV,\quad V\subset\mathcal P_3,\quad R,xR\in V.
\]
The polynomials in these expressions act by evaluation at the actual clocks. The terminal identity \(e_s=G(\mathbf c)+u_s+hS_5(C)\), \(G=xD,\ D=L_7'/56\), \(\deg S_5\le5\), and the two true unit clock gains give
\[
 E_8=\mathcal P_7(\mathbf c)+U_f+h\mathcal P_6,\qquad
 E_9=\mathcal P_7(\mathbf c)+U_f+h\mathcal P_7,
\]
using \((C-I)e_s=0\) to reduce the scalar degree-eight term.

For each \(S\in V\), the product of the actual grade-four and grade-five marks, \(h^2 R(C)S(C)\), lies in \(E_9\). Its local ordinary weighted sums vanish because the ordinary product of the first factor belongs to the localized \(U_r\), which annihilates the second factor. All local ordinary pairings of head-polynomial and mask terms also vanish. Hence its scalar component of degree at most seven is zero at the eight Lobatto labels, and its mask component is zero by its actual mask values. Therefore there are polynomials \(P_S\in\mathcal P_7\) such that on every actual head-live row
\[
                            h R S=P_S .
\tag{1}
\]
For \(S=R\), the analogous grade-eight square gives \(\deg P_R\le6\).

It follows that \(RP_S=SP_R\) as polynomials, since both sides have degree at most nine and agree at the ten head labels. Let \(g\) be the monic greatest common divisor of \(V\), meaning the gcd of a polynomial basis of it. By Bézout, \(R/g\) divides \(P_R\), and the identities yield a polynomial \(T\) such that
\[
                 P_S=(S/g)T,\quad
                 \deg T\le7-\max_{0\ne S\in V}\deg(S/g).
\]
The polynomials \(S/g\) have no common real root, so (1) gives the undivided actual profile
\[
                              h R g=T
\tag{2}
\]
on every head-live row, including at any root of \(g\) or \(R\). The polynomial \(T\ne0\) since \(R,g\) have at most three distinct roots. We assume \(f_5\ge4\) below, so \(\dim V\ge3,\deg g\le1\).

## 2. A degree-four profile forces a proper zero diagonal

Suppose \(g=1,\ \deg T\le4\). This includes all \(f_5=5\) cases and the rank-four fifth with \(\gcd V=1,\max\deg V=3\). Multiply (2) into the actual terminal identity on the ten head labels, where the mask and terminal vanish. It gives
\[
                            RG+S_5T=0
\tag{3}
\]
as a polynomial identity, because its degree is at most nine.

There is a genuine grade-four clean contrast \(\Theta=T(\mathbf c)-hR(C)-T(t_m)m\), where \(t_m\) is the mask clock. Its scalar profile is \(T\) and its actual support is solely on unmasked head-zero rows. All such clocks (other than the literal terminal) are roots of \(G\) by the terminal identity. There are at least five literal off-core ordinary rows at distinct proper \(D\)-roots. Thus \(C\Theta\) has a first nonzero physical coordinate at a proper clean row \(a\), where \(T(a)\ne0\). The actual \((CA-AC-A^2)(C\Theta)\) is grade-seven pure, by \(xJ-Jx=J^2\), and vanishes there. Its first-current value is minus the actual diagonal squared times the nonzero input. Hence the actual diagonal is zero. The two genuine inputs \(C\Theta,C^2\Theta\) therefore have zero \(A\)-outputs at that row, and their respective grade-six and grade-seven errors vanish at that clean. We obtain
\[
                              J[xT](a)=J[x^2T](a)=0 .
\tag{4}
\]
All earlier proper clean labels with nonzero \(T\) are excluded by the physical firstness, not by an ordering assumption on their numerical values.

## 3. The factor cancellation earns a fixed profile

Write \(R=K L,\ T=K P\), where \(K=\gcd(R,T)\) is monic and \(L,P\) are coprime. Divide (3) by \(K\). Then \(P\mid G,\ L\mid S_5\) and \(G+S_0P=0\), with \(S_5=L S_0\). These are polynomial identities, so \(P\) is a nonzero multiple of a squarefree divisor of \(G\). Factor \(K=K_gK_n\), where \(K_g\) consists of exactly its factors at the seven distinct roots of \(G\), with their multiplicities, and \(K_n\) has no root there. Both are monic real polynomials; \(K_n\) may have nonreal roots. Put
\[
                       R'=R/K_n=K_gL,\qquad T'=T/K_n=K_gP.
\]
On every actual head row,
\[
                                 hR'=T'.
\tag{5}
\]
Indeed this follows from (2) when \(K_n\) is not zero there. At an actual real zero of \(K_n\), \(G\ne0\), so \(G+S_0P=0\) gives \(S_0\ne0\), and the actual terminal identity gives \(hL=P\) there. Thus (5) is restored at every canceled non-grid root without assuming it is absent from the physical clocks. The zeros of \(T\) and \(T'\) at roots of \(G\) coincide. In particular \(T'(a)\ne0\) and no earlier proper clean label has \(T'\ne0\).

The exact arithmetic in §5 gives the following two small integral facts for any proper \(D\)-root \(a\).
* If a nonzero polynomial \(Q\) of degree at most four has all its roots among the seven roots of \(G\), with multiplicity at most three, and at most two excess multiplicities, and \(Q(a)\ne0\), then \(J[xQ](a)\ne0\).
* If such a polynomial has degree at most three and multiplicities at most two, then for \(Q(a)\ne0\),
\[
        J[xQ](a)J[x^3Q](a)-J[x^2Q](a)^2\ne0.
\tag{6}
\]
The polynomial scales are immaterial.

If \(\deg K_n=0\), the first fact applies to \(T\) itself: \(P\) is squarefree, \(\deg K\le2\), so every multiplicity and its excess is within that bound. This contradicts (4).

If \(\deg K_n=1\), then \(K_n=x-\rho\) for a real \(\rho\) not a root of \(G\), and \(T'\) has degree at most three and multiplicities at most two. Equation (4) says \(J[x^2T'](a)=\rho J[xT'](a)\) and \(J[x^3T'](a)=\rho J[x^2T'](a)\), contradicting (6). No restriction on \(\rho\) by modular specialization is imposed.

It remains only that \(\deg K_n=2\).

## 4. The last quadratic factor is incompatible with the true fifth plane

In this last case \(\deg R\le2\) makes \(K_g=1\) and \(R'=L\) a nonzero constant. The fixed polynomial \(T'=P\) is squarefree of degree at most two. For every \(S\in V\), the true grade-five mark \(hR'S\) has scalar fit \(T'S\) on all heads by (5), of degree at most five. Clearing the actual mask gives a genuine \(E_5\) contrast \(\Theta_S\), supported only on unmasked head-zero rows with those scalar values. All \(C\Theta_S\) vanish strictly before the same first proper row \(a\) as in §2: at zero their input is zero, and at any earlier proper clean the polynomial \(T'\) vanishes. Since the diagonal at \(a\) was already refunded, the actual scalar advance of \(C\Theta_S\) is zero there, with no grade-seven error there. In particular
\[
                     \ell(S)=J[xT'S](a)=0\qquad(S\in V).
\]
Here \(\ell\) is a linear functional on \(\mathcal P_3\), nonzero by the first integral fact with \(Q=T'\).

If \(\dim V=4\), this is already impossible. If \(\dim V=3\), then \(V=\ker\ell\). For every \(P_2\in\mathcal P_2\) with \(\ell(xP_2)=0\), we therefore have \(xP_2\in V\). The genuine contrast \(\Theta_{xP_2}\) is itself zero at every origin row and every earlier proper row, without multiplying by \(C\). Its \(A\)-value at \(a\) is zero by the already known diagonal; its grade-six error vanishes there. Hence
\[
                  0=J[xT'P_2](a)=\ell(P_2).
\]
This would give inclusion of the kernel of \(P_2\mapsto\ell(xP_2)\) into that of \(P_2\mapsto\ell(P_2)\) on \(\mathcal P_2\). The two functionals are independent by (6) on the columns \(1,x\), so such inclusion is impossible.

This finishes every \(g=1,\deg T\le4,f_5\ge4\) case. For \(f_5=5\), \(V=\mathcal P_3\), \(g=1\), and (2) gives \(\deg T\le4\); it is excluded completely. If \(f_5=4,g=1\) and \(\deg T>4\), the degree bound forces \(V=\mathcal P_2,\deg T=5\). If \(f_5=4,\deg g=1\), then \(V=g\mathcal P_2\) by its dimension and (2) supplies the exact profile \(h R g=T,\deg T\le5\). The latter two cases are left open, as is \(f_5=3\).

## 5. Portable fixed integral certificates

For each of the split primes \(202751\) and \(202987\), the integer polynomial \(D=429x^6-1287x^5+1485x^4-825x^3+225x^2-27x+1\) has unit leading coefficient and six distinct roots, explicitly computed in the replay. The first integral test enumerates all submultisets of their union with zero of degree at most four, with multiplicity at most three and at most two excess multiplicities, and all choices of proper \(a\) not a root. There are 1224 assignments. The products of the nonzero primitive residues are 185690 and 175261 respectively.

The second integral test enumerates all degree-at-most-three submultisets with multiplicities at most two and all proper \(a\) not a root. There are 468 assignments. The determinant products are 56210 and 134016 respectively.

In a splitting field the actual roots are integral at a prime above each of these primes because of the unit-leading monic normalization, and reduce distinctly to the listed roots. The exact primitive denominators are units. Any actual zero integral or determinant for a monic polynomial of the specified fixed-root form would reduce to a zero in the checked list. These are fixed-root arithmetic tests, not specializations of free tableau parameters. They prove the two facts used above.

No unrestricted DIRK14 lower-bound change or native whole-tableau certificate is asserted.

## Replay

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
