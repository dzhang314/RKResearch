# Fourteen live DIRK14 labels: exclude four literal masks off the first row by a grade-eight refund

**Scoped theorem.** In the original real order-fourteen width-twenty nonterminal \(C(2)\) window
\[
 b_s\ne0,\quad c_s\ne1,\qquad (e_6,e_7,e_{11})=(13,15,19),
\]
suppose there are exactly fourteen distinct dirty numerical labels of the true quadratic reflected defect \(d\), with live numerical pools, and exactly four literal joint-zero ghosts, none on the literal first row. Then the tableau does not exist. The literal-first-ghost option with four masks, and allocations with fewer literal masks, remain separate.

## 1. The actual four-axis refund

Use the general \(C(2)\) rank and mask arguments of the [fifteen-live census](../dirk14-width-twenty-nonterminal-c2-fifteen-live-census/README.md), §§1,4, and the [fourteen-live high-mask closure](../dirk14-fourteen-live-high-mask-complete/README.md), §1. These arguments pay \(f_6=6\), \(f_7=7\), directness of the seventh scalar/pure split, \(F_7=F_6+CF_6\), zero first-row pure values at the literal zero origin, and maximal clock-invariant rank at most four in \(F_6\). The count is \(k=4,\ m\le2\), where \(m\) denotes physical weighted cleans, and \(K\) is the rank-four coordinate space of the literal ghosts. All weighted cleans have zero \(F_6,F_7\) values. Their numerical labels are distinct; zero if present is literally first.

Every axis of \(K\) belongs to \(F_7\) by the scalar-profile argument of the high-mask proof (none is literally first here). If \(K\not\subset F_6\), projection outside \(K\) gives identical exterior traces of \(F_6,F_7\), of rank three and invariant under \(C\). The clock-local trace is zero on each weighted clean and is constrained at each dirty label by the single original \(d\)-row functional on that label. Summing its maximum dimensions over the dirty labels thus gives at most \((16-m)-14=2-m\). This contradicts rank three, proving \(K\subset F_6\).

The actual maximal invariant part of \(F_6\) is therefore \(K\). The one-exit compression of the census yields a head \(h\), cleared on \(K\), with
\[
             F_6=K+h\mathcal P_1(C),\qquad
             F_7=K+h\mathcal P_2(C).
\tag{1}
\]
Both exterior polynomial multiplier spaces in (1) have their full indicated ranks.

The genuine cubic and quartic gates give \(f_3\ge1,\ f_4\ge2,\ F_4\subset K\). To pay the affine cut it suffices to show \(\dim(F_5\cap K)\ge3\). If a weighted clean exists, \(\Gamma:F_5\to M_7/(d\mathcal P_5)\) is zero by the census. When \(\Gamma=0\), the kernel square gate gives \(F_5\subset K\) for \(m\le1\); for \(m=2\) any nonsilent fifth would require precisely the two clean labels to be Gauss roots of \(L_7\), with its actual \(d\)-quotient polynomial proportional to their complementary quintic. This quintic is nonzero at zero. That is impossible if the literal first row is dirty (the pure value there must equal the polynomial value at zero), or if it is a weighted clean (one clean label would be zero, not Gauss). These are all possibilities because the first row is not a ghost. Thus in the zero-\(\Gamma\) case \(F_5\subset K\) and \(f_5\ge3\).

For \(\Gamma\ne0\), necessarily \(m=0\), and its kernel is jointly silent, hence contained in \(K\). The kernel has codimension one. If \(f_5=3\), strict growth forces \(f_4=2\), and the outgoing two-detector cut forbids an invariant \(F_4\) at this unit gain. Noninvariance would instead give \(F_5=F_4+CF_4\subset K\), contrary to \(\Gamma\ne0\). Thus \(f_5\ge4\) and \(\dim(F_5\cap K)\ge3\). This argument also covers \(f_5=5\) for the sole purpose of earning this affine-cut dimension; no separate fifth-rank exclusion is needed below.

Delete only the four literal axes, retaining the physical principal lower triangular array \(T\). Pure advancement and (1) imply
\[
 Tp-Jp\in h\mathcal P_2\quad(\deg p\le6),\qquad
 Th,\ T(Ch)\in h\mathcal P_2,\qquad
 Jp(X)=\int_0^X p(x)\,dx.
\tag{2}
\]
Indeed the deleted scalar inputs and every needed head correction lie in genuine \(F_6\), whose images are in \(F_7\). The scalar affine law through degree five on a single cut is paid by the at-least-three-dimensional \(F_5\cap K\): choose one covector on \(K\) whose kernel is a three-dimensional subspace contained in \(F_5\cap K\). If the scalar mask omission belongs to this kernel, both the degree-five primitive and the omitted-vector correction lie in grade six, proving the affine law. Thus all of these array laws are genuine numerical grade consequences, not order claims for the principal array.

At every numerical label, the exterior values of \(E_7\) are spanned by the constant and \(h\). Three physical rows at the same label, or two with equal heads, would give a nonzero locally supported covector annihilating \(E_7\), i.e. an element of \(M_6=d\mathcal P_4\). At the other at least thirteen dirty labels the representing polynomial would vanish, making the covector zero. Hence every exterior clock has multiplicity at most two, with unequal heads on any repeated clock. The literal first zero row is retained, with head zero, and at least thirteen distinct nonzero exterior clocks exist.

Consequently the [generic four-mask repeat gate](../dirk14-four-mask-generic-fifth-repeat-gate/README.md) applies. Its necessary uninterrupted prefix is the literal origin, four distinct live proper heads (the fourth implicit), a live explicit fifth proper debut, an explicit unequal-head copy of that fifth clock, then the sixth distinct proper debut. Denote the occupied proper repeat by \(r\ne0\). Its normalized recurrence parameter is \(-2\).

## 2. The exact grade-eight exterior and its one remaining scalar line

There are sixteen exterior physical rows: fourteen distinct dirty labels, and exactly two physical additions to that minimum dirty count. Each addition consists either of a weighted clean or of a repeated dirty peer. Associate each addition with its own actual numerical label. These two exception labels \(\sigma,\tau\) are distinct: two cleans cannot share a clock; two dirty additions at one clock would create a triple; and a clean with a repeated dirty pair would also create a triple. A single clean may share a singleton dirty clock, and this possibility is included. The occupied repeat \(r\) is necessarily one of the two exception labels.

Let \(V\) be the hull of the fourteen dirty labels and \(\mu_\xi=1/V'(\xi)\). The true \(d\)-moments through degree eleven and \(d\odot h\)-moments through degree six give
\[
             [d]_\xi=\mu_\xi D(\xi),\qquad
             [dh]_\xi=\mu_\xi H(\xi),\qquad
             \deg D\le1,\quad\deg H\le6 .
\tag{3}
\]
Here brackets pool only actual dirty entries with the indicated numerical label. At every singleton dirty label \(D(\xi)\ne0\) and \(D(\xi)h_i=H(\xi)\). The polynomial \(D\) is nonzero because there are singleton dirties. Also \(H\ne0\): otherwise \(h\) would be supported on at most two repeated dirty labels, with every clean value zero, contradicting the rank-three \(h\mathcal P_2\) in (1).

The actual \(E_6\) vector \(u=H(\mathbf c)-D(C)h-k_0\), with \(k_0\in K\) correcting the omitted mask entries, is supported only on the two exceptions. Its local component at each exception is nonzero: if one vanished, multiply \(u\) by \(C-\xi I\) for the other exception \(\xi\). This would put the nonzero scalar polynomial \((X-\xi)H\) of degree at most seven in \(F_7\), since the resulting head multiplier has degree at most two and masks lie in \(F_7\). Its evaluations are not zero because there are fourteen distinct dirty labels. This contradicts directness of \(E_7\). In particular \(H\) is nonzero at each weighted clean label (also when the clean shares a singleton dirty label).

Reduce \(H/D\) to relatively prime \(H_0,D_0\). If \(\max(\deg H_0,5+\deg D_0)\le5\), then the nonzero scalar
\[
           (X-\sigma)(X-\tau)H_0
\]
would belong to \(F_7\) after evaluation, because off the two exceptions the reduced profile relation holds at singleton dirties, both sides vanish on the exceptional physical rows, and the corresponding head multiplier has degree at most two. Again directness contradicts this. Consequently \(\max(\deg H_0,5+\deg D_0)=6\); the original bounds in (3) then imply \(D,H\) are already coprime.

We now compute an actual exterior rank. Both \(\mathcal P_8(\mathbf c)\) and \(h\mathcal P_3(C)\) restrict from \(E_8\), the latter consisting of genuine \(F_8\) values. A relation \(p+hq=0\) on the exterior with \(\deg p\le8,\deg q\le3\) gives \(Dp+Hq=0\) as a polynomial of degree at most nine, because it has the at least twelve singleton dirty roots (even if a clean shares one of them). Coprimality gives
\[
                       p=HL,\qquad q=-DL,\qquad \deg L\le2.
\]
At a repeated dirty pair, the actual unequal heads force \(p(\xi)=q(\xi)=0\), hence \(L(\xi)=0\); at an individual extra clean its head is zero and \(H(\xi)\ne0\), so again \(L(\xi)=0\). These arguments also cover a clean sharing a dirty clock. Conversely \(L\) vanishing at both exception labels makes the relation hold at all exterior rows. Thus the relation space has exactly dimension one. The rank is \(9+4-1=12=e_8-4\), where \(e_8=16\) is the original rank progression of the cyclic ingress. Since \(K\subset E_8\), this is the entire genuine \(E_8\) exterior.

For any \(v\in F_8\), its exterior decomposition \(p+hq\) implies \(p(\mathbf c)\in F_8\) by subtracting the genuine grade-eight head vectors and correcting on \(K\). Necessarily
\[
            p(0)=0,\qquad \int_0^1 p(x)\varphi(x)\,dx=0
                                 \quad(\deg\varphi\le5).
\tag{4}
\]
The first condition uses the actual first zero row; the second spends only grade \(8+5=13\) in the true scalar/pure pairing and degree thirteen in ordinary quadrature. These polynomials form a two-dimensional space, namely \(X\) times the orthogonal complement of \(\mathcal P_5\) inside \(\mathcal P_7\) for \(x\,dx\).

One nonzero line of (4) is already a head multiple on the exterior: take \(S_*=(X-\sigma)(X-\tau)H\), which has the genuine relation with \(h(X-\sigma)(X-\tau)D\) just proved. This makes \(S_*(\mathbf c)\in F_8\) by correction on \(K\), and it vanishes at \(r\). There exists a polynomial \(S_0\) in (4) with \(S_0(r)\ne0\). Indeed the monic degree-six and degree-seven orthogonal polynomials \(P_6,P_7\) for \(x\,dx\) cannot share the real root \(r\): otherwise
\[
   0=\int_0^1 x P_7(x)\frac{P_6(x)}{x-r}\,dx
    =\int_0^1 x P_6(x)\frac{P_7(x)}{x-r}\,dx
    =\int_0^1 x P_6(x)^2\,dx>0.
\]
Here the first quotient has degree five, and the second monic quotient of degree six differs from \(P_6\) by degree at most five. Since \(r\ne0\), one of \(XP_6,XP_7\) supplies \(S_0\). The polynomials \(S_*,S_0\) span (4); absorbing \(S_*\) into the head space proves
\[
                  F_8|_{\rm ext}\subset h\mathcal P_3+\mathbb RS_0(\mathbf c),
                          \qquad S_0(r)\ne0 .
\tag{5}
\]
No individual ordinary weight or exceptional pooled \(D\)-value has been divided by, and no location of the proper clocks in the integration interval was assumed.

## 3. The genuine next-grade comparison excludes the sixth debut

The [complete zero-eight \(C(2)\) proof](../dirk14-width-twenty-nonterminal-zero-eight-c2-complete/README.md), §§2--3, proves an exact two-probe cross identity for precisely the physical prefix and parameter paid by the generic gate. Its subsequent proof needs only the two pure bands (2), the actual grade-eight containment (5) with scalar line nonzero at the occupied fifth repeat, and inclusion and advancement of every omitted axis in \(F_6,F_7\). All have been proved above, including in the possible clean/dirty repeat case.

Explicitly, normalize \(r=1\) as in that proof, and write \(U\) for the first-four proper hull, \(V_5=(X-1)U\) and \(W\) for the exact first-five head interpolant. With \(f=XV_5\) and \(M=(X-1)W\), the two actually compensated inputs \(f,\ M-(C-I)h\) and their clock multiples vanish throughout the prefix through both physical fifth peers. The actual degree-seven scalar primitives of the multiplied inputs belong, modulo head marks, to grade eight. The exact endpoint primitives at one are zero. Evaluating their grade-eight discrepancies on the two peers in (5) makes their cubic head multiplier vanish at one and forces the single scalar-line coefficient zero (their heads differ and \(S_0(r)\ne0\)). The four remainder multipliers \(R_f,R_M,Q_f,Q_M\) are therefore exactly those of the cited proof; this does not require assuming a third moment law for the grade-six array.

At the actual next distinct proper normalized clock \(z\), all earlier compensated inputs are zero, so the true common diagonal cancels in the comparison with their multiplied inputs. The two undivided identities are \(J^2p(z)=h_z(z R_p(z)-Q_p(z))\) for \(p=f,M\). The pinned exact identity
\[
       (J^2f)(XR_M-Q_M)-(J^2M)(XR_f-Q_f)
                   =X^3(X-1)^4 U(X)/336
\]
would vanish at \(z\), contrary to the distinctness of this sixth proper clock. Thus the entire stated four-mask nonorigin case is excluded.

## Replay

This is a mathematical rank transfer to existing exact arithmetic endpoints. The replay checks their pinned manifests; no duplicate arithmetic script is needed. For the polynomial cross itself run the complete zero-eight \(C(2)\) packet in either exact mode. This is not a new standalone Lean certificate or an unrestricted stage bound.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
