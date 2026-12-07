# Full-eleven M4-double: the rank-one forward core forces \(f_4=2\)

**Scoped theorem.** In a real ordinary lower-triangular width-twenty order-fourteen tableau with original rank tuple
\[
                  (e_6,e_7,e_8,e_9,e_{10},e_{11})=(13,15,16,17,19,20),
\]
one reverse invariant direction, live numerical \(q\)-pools and one forward invariant direction, the true fourth pure rank must equal two. This excludes every \(f_4\ge3\) case for either visible or invisible reflected cubic. It does not assume a polynomial profile for \(d\) and it does not exclude the remaining \(f_4=2\) invisible-cubic cell.

## 1. Products in the saturated rank-one forward trace

Use the [one-core live profile dispatch](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-one-core-live-profile-dispatch/README.md). It proves \(C(2)\), \(F_3=U_f\), the bands \(F_6=U_f+h\mathcal P_4,\ F_7=U_f+h\mathcal P_5\), \(F_4\subset U_f+h\mathcal P_2\), \(bF_6\subset U_r\), the exact eight ordinary Lobatto pools, and precisely ten nonzero \([qh]\)-pool labels. All dimensions of \(\operatorname{Ann}U_r\) are exhausted by the eight ordinary, ten head, and one invariant directions, locally. In fact \(h=0\) at every label with zero \([qh]\)-pool: there the local trace is only its forward invariant part and, if the ordinary pool is nonzero, its scalar unit. The local ordinary pairing of \(h\) is zero, and \(h\perp U_f\), so both components vanish. Thus \(h\) is supported at exactly ten distinct numerical labels.

The single genuine \(F_3\) indicator \(m\) spans \(U_f\), is clock-local, and \(q m=0,\ b m\in U_r\) by third-grade hiding. Moreover \(U_r\) is invariant under multiplication by \(m\), so its one local relation is supported entirely inside or outside the mask. We prove \(h=0\) pointwise on the entire mask, including when \(d\in U_r\). If \(b m=0\), the mask-supported subspace orthogonal to \(U_r\) lies in \(U_f\) by the true local characterization; \(h\perp U_r,U_f\) makes it zero there. Otherwise \(b m=\gamma u,\ \gamma\ne0,\ u\) spans \(U_r\) and is supported within the mask. No actual mask coordinate can be outside the support of \(u\): its literal axis would belong to \(U_f\) by its zero \(b,q,u\) entries, independent of the mask containing at least the two nonzero \(u\)-entries. Since \(bh\in U_r\), \(h\) is constant on this entire mask; orthogonality to its indicator makes the constant zero.

Write the actual terminal scalar identity
\[
                 e_s=G(\mathbf c)+u_s+h S_5(C),\quad G=xD,\quad
                        D=L_7'/56,\quad \deg S_5\le5.
\tag{1}
\]
The pure and invariant terms are zero on the actual terminal and the origin. Multiplying (1) by \(C-I\) reduces every scalar degree-eight term into \(\mathcal P_7(\mathbf c)+U_f+h\mathcal P_6\), because \((x-1)G(x)\) has nonzero leading coefficient. The genuine unit gain \(E_8=E_7+CE_7\) therefore gives the actual representation of \(E_8\) by that space.

For \(f,g\in F_4\), their genuine product belongs to \(E_8\). Each of its local ordinary weighted sums is zero: \(bf\in U_r\) and \(g\perp U_r\), with \(U_r\) supported at a single clock. The local ordinary sums of every \(U_f\) and head polynomial term in the just-established \(E_8\) representation also vanish, using \(bh\in U_r\). Thus its scalar polynomial of degree at most seven vanishes on the eight nonzero ordinary pool labels and is zero. When \(f,g\) have their actual mask components removed, their product is zero on that mask, as is \(h\), hence its \(U_f\) component vanishes. In particular, if \(f=hR(C),\ g=hS(C)\) are true grade-four marks, the three actual products give polynomials of degree at most six satisfying on all head-live rows
\[
                           hR^2=P_{RR},\quad
                           hRS=P_{RS},\quad hS^2=P_{SS}.
\tag{2}
\]
This uses the true grade-eight products, not a guessed lower head grade.

## 2. Two independent grade-four marks give a low rational profile

Suppose \(f_4\ge3\). Then after clearing the one mask there are two independent genuine grade-four marks \(hR,hS\) with \(R,S\in\mathcal P_2\). Let \(L=\gcd(R,S)\) be monic, and write \(R=Lr,\ S=Ls\) with coprime \(r,s\). The degree of \(L\) is at most one, and \(j=\max(\deg r,\deg s)\ge1\). By (2), the polynomials \(sP_{RR}-rP_{RS}\) and \(sP_{RS}-rP_{SS}\), of degree at most eight, vanish at the ten distinct head labels. Thus they vanish identically. Coprimality yields one polynomial \(T\) with
\[
        P_{RR}=r^2T,\quad P_{RS}=rsT,\quad P_{SS}=s^2T,\quad \deg T\le6-2j .
\]
For example the first identity forces \(r\mid P_{RR}\); substitution into the second gives another factor \(r\), with the other identities following by cancellation of the nonzero polynomials. This argument also works if one is constant. At every actual head-live row at least one of \(r,s\) is nonzero. Equation (2) then gives the undivided identity
\[
                            h_i L(c_i)^2=T(c_i).
\tag{3}
\]
In particular \(T\ne0\), since \(L\) has at most one root among ten head labels. Combine (3) with the actual terminal identity (1) at those head-live rows (where the mask and terminal vanish):
\[
                            L^2G+S_5T=0 .
\tag{4}
\]
The degree is at most nine: if \(L\) is constant, \(\deg T\le4\), and if affine, \(j=1\) and again \(\deg T\le4\). Thus vanishing at ten labels proves the polynomial identity, including any actual root of \(L\).

## 3. A common first-clean primitive test

For any genuine \(f_v\in F_4\), cleared on the mask, with a polynomial fit \(P\) of degree at most four on **every actual head-live row**, form the true \(E_4\) vector
\[
                    \Theta=P(\mathbf c)-f_v-P(t_m)m
\tag{5}
\]
where \(t_m\) is the actual mask clock. It is supported only on unmasked head-zero rows, whose clocks are fixed Lobatto nodes by (1). At least five of the six proper \(D\)-roots have a literal off-core ordinary row with head zero, by local saturation; a nonzero \(P\in\mathcal P_4\) cannot vanish at all five. Thus \(C\Theta\) has a first nonzero physical row at a proper clean \(a\), with \(P(a)\ne0\). Its genuine grade-seven commutator \((CA-AC-A^2)(C\Theta)\) belongs to \(F_7\) by the scalar primitive identity \(xJ-Jx=J^2\) and vanishes at that actual clean. Lower triangularity forces its diagonal zero. Both \(C\Theta,C^2\Theta\) are zero strictly before this row, so their actual \(A\)-outputs there vanish. Their scalar primitive defects are in \(F_6,F_7\), respectively, and hence zero there. Consequently
\[
                              J[xP](a)=J[x^2P](a)=0 .
\tag{6}
\]
No raw clean-row sign is used.

Two exact elementary gates used with (6) are verified in the replay:
1. If \(P\) is a nonzero multiple of a monic polynomial whose simple roots are a subset of the seven roots of \(G=xD\), degree at most four, or whose roots are such a submultiset of degree at most three with at most double multiplicities, then (6) is impossible for any proper \(D\)-root \(a\) not a root of \(P\).
2. For any nonzero \(T_0\) proportional to a squarefree divisor of \(G\) of degree at most two, and any proper \(D\)-root \(a\) not a root of \(T_0\),
\[
 \det
 \begin{pmatrix}
 J[xT_0](a)&J[x^2T_0](a)\\
 J[x^2T_0](a)&J[x^3T_0](a)
 \end{pmatrix}\ne0 .
\tag{7}
\]

For clarity, at the split prime \(1361\) the six distinct roots of the integer polynomial \(D=429x^6-1287x^5+1485x^4-825x^3+225x^2-27x+1\) are \(228,425,610,752,937,1134\), with unit leading coefficient. The replay builds every polynomial directly from these roots and zero. Gate 1 has 558 cases, with no simultaneous primitive zeros (a first-residue fallback to the second is needed in one case); the product of selected nonzero residues is 151. Gate 2 has 132 cases and determinant product 873 modulo this prime. All denominators are units. In a splitting field every actual root is integral at a prime above 1361 by the monic unit-leading normalization and reduces distinctly; any actual simultaneous zero or zero determinant would reduce to one of these excluded cases. Unknown tableau coefficients are never specialized. Scaling the polynomials does not affect either gate.

## 4. Apply the gates to all factors of (4)

First suppose \(L=1\). Then (4) makes \(T\) a nonzero scalar multiple of a squarefree divisor of \(G\), and (3) is the actual polynomial fit \(h_i=T(c_i)\). If \(j=1\), the independent polynomials \(r,s\) span \(\mathcal P_1\); hence \(h\) is a true grade-four mark. Its degree-at-most-four fit \(T\) contradicts (6) by gate 1.

If \(j=2\), then \(\deg T\le2\). The two genuine grade-four contrasts with scalar models \(Tr,Ts\) are supplied by \(hr,hs\) in (5), of degrees at most four. Take the earliest actual proper unmasked head-zero row at which \(T(a)\ne0\), which exists because at least five proper clean labels are available. At least one of \(r(a),s(a)\) is nonzero. Both contrasts multiplied by \(C\) and \(C^2\) are zero strictly before this row; the same first-current argument on the nonzero one refunds its actual diagonal. Thus
\[
 J[xTr](a)=J[xTs](a)=J[x^2Tr](a)=J[x^2Ts](a)=0 .
\]
The two linear functionals on \(\mathcal P_2\), \(R_0\mapsto J[xTR_0](a)\), \(R_0\mapsto J[x^2TR_0](a)\), are independent by their two-by-two minor (7) on \(1,x\). Their common kernel has dimension one, impossible for independent \(r,s\).

Now \(L=x-\rho\) is affine. Then \(r,s\) span \(\mathcal P_1\), and \(v=hL,\ Cv=hCL\) are true grade-four marks. In particular \(Lv\in F_4\). By (4), write \(T=L^m T_0\) with \(m\ge0,\ T_0(\rho)\ne0\), and \(T_0\) a nonzero multiple of a squarefree divisor of \(G\).

* If \(m=0\), \(T\) itself divides \(G\) up to a scalar. The true mark \(Lv=hL^2\) has the everywhere head fit \(T\) by (3). Gate 1 applies to (5)–(6).
* If \(m=1\) and no head-live row occurs at \(\rho\), \(v\) has the everywhere head fit \(T_0\), also covered by gate 1. If a head-live row does occur at \(\rho\), cancel \(L\) in (4) to get \(LG+S_5T_0=0\); hence \(S_5(\rho)=0\). The actual terminal identity at that head row then forces \(G(\rho)=0\). Thus \(T=LT_0\) is again squarefree with roots in \(G\), and the mark \(Lv\) and its fit \(T\) use gate 1.
* If \(m\ge2\), \(v=hL\) has the everywhere fit \(P=L^{m-1}T_0\), even at a head-live pole (both sides vanish there). Its degree is at most three. If \(\rho\) is a root of \(G\), then \(m\le3\) by (4) and squarefreeness of \(G\), so gate 1 covers this possibly repeated-root fit. Otherwise \(m=2\) by (4), and \(\deg T_0\le2\). At the actual first proper clean \(a\) for (5), \(P(a)\ne0\) implies \(T_0(a)\ne0\). Equation (6) becomes the two relations
\[
 J[x^2T_0](a)=\rho J[xT_0](a),\qquad
 J[x^3T_0](a)=\rho J[x^2T_0](a).
\]
Their determinant is zero, contradicting gate 2. This covers an arbitrary real non-grid root \(\rho\), not its reduction modulo a prime.

Every possible factor allocation has contradicted the original tableau. Thus \(f_4<3\), so \(f_4=2\) by strict growth. No whole-tableau Lean certificate or unrestricted minimum stage update is asserted.

## Replay

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
