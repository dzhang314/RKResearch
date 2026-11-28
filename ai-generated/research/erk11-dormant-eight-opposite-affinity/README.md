# Eliminate the ordinary plateau weights, and exclude both opposite-affine zeros

**Scope.** Use the ordered-field, all-live seventeen-stage ordinary ERK11 equality chart with two half-clock carriers, both true seventh boundaries, unequal nonendpoint widths \(a,b\), \(d=1-b\), \(q=10,n=12\), and both full active plateau pairs. Dormant **physical 8** shares its clock \(s\) with active 9; physical 10 is at distinct interior nonendpoint \(z\). The actual derivative cross, geometric slopes and reciprocal ports, both temporal contents, both endpoint and plateau \(Q\) values, and the literal \(\eta\) are live. The two excluded equality branches are the **original** \(X_R(a)=0\) and \(X_L(d)=0\). Neither branch is inferred from the other by reflection. This does not exclude the whole regular chart or change an unrestricted stage interval.

## 1. A smaller actual ordinary law: remove the individual weights and third-pool interpolation

Write \(P,Q\) for the true first and second response profiles, \(C_{\rm pool}\) for the true third response profile, and \(\kappa\) for the conversion of response units \(F^\star=\kappa F\). Use \(P_R=P/\kappa\) in physical \(X\) when comparing right own-side quantities. The calibrated normalized cubics \(h_L,h_R\) and affine factors \(X_L,X_R\) satisfy
\[
 Q-P f_L=X_Lh_L,\qquad Q-P F_R=X_Rh_R,\qquad
 f_L=X^2(a-X)/a,\quad F_R=(1-X)^2(X-d)/(b\kappa).
\]
Let \(E=X_LX_R\), and let \(U\) be the affine interpolant of \(E/P\) at \(s,z\). With the usual \(\lambda\) defined by \(E-PU=\lambda(X-s)(X-z)\), the third pool gives the **polynomial identity**
\[
 Q^2-PC_{\rm pool}=\lambda\,h_Lh_R(X-s)(X-z).
\]
Indeed the common response \(F\) is grade three. On the ten active labels, the vanishing forward moments of \(F^3\) and \(CF^3\) are paid through grades 9 and 10; the Lagrange coefficient rule gives a third-pool polynomial of degree at most seven. It has the value \(Q^2/P\) at each of the eight active singletons, where the first pool is live. The polynomial \(Q(f_L+F_R)-P f_LF_R+h_Lh_R U\) has degree at most seven and agrees at those eight nodes by the displayed shape equations. This proves the identity without reverse ordinary order eleven. The signed necessary ordinary implications below use just this identity, not the actual coefficients of \(C_{\rm pool}\).

For \(x=a,d\) let \(f=f_a=-a^2/2\) or \(f_d=-b^2/(2\kappa)\) be the known response of one physical stage at that pair, and \(g\) the other distinct live response. Write \(B_x,\nu_x,\mu_x,\xi_x\) for the two-row ordinary weight and its first three powers of response, with \((\nu_x,\mu_x,\xi_x)=k_x(P(x),Q(x),C_{\rm pool}(x))\). Put
\[
 \begin{gathered}
   \Omega=X(X-1)(X-a)(X-d),\qquad
   V_x=\int\frac{\Omega(X)Q(X)}{X-x} -\frac{\rho Q(s)}{x-s},
   \qquad \rho=-b_8\Omega(s),\\
   H_x=h_L(x)h_R(x)(x-s)(x-z),\qquad
   A_x=Q(x)-f_xP(x),\qquad
   m_x=f_x V_x/[x(x-1)] .
 \end{gathered}
\]
The integral here is of a polynomial and is measured by the paid literal scalar weights with the actual dormant compensation. As in the original-left plateau-zero audit,
\(B_xQ(x)-k_xP(x)^2=V_x/\Omega'(x)\) and \(B_x\mu_x-\nu_x^2=k_x V_x/\Omega'(x)\).
The second identity is the actual live determinant \(b_fb_g(f-g)^2\), not a positivity argument. In particular \(V_x,m_x\ne0\). Also \(A_x=(\mu_x-f_x\nu_x)/k_x=b_g g(g-f_x)/k_x\ne0\).

Let \(x'\) be the other plateau label. The monic active hull and the true mixed scale give
\[
 k_x H_x=-\Gamma/(x-x'),\qquad
 \Gamma=(I_1-sI_0)Q(z)/(ab\kappa E(z)).
\]
Indeed the monic cubic normalization makes \(D_s(x)=-H_L(0)(-H_R(1))H_x\), and \(\gamma=H_L(0)(-H_R(1))\Gamma\), while \(D_{\rm live}'(x)=(x-x')D_s(x)\). The opposite cubic cannot vanish at either plateau because all ten active labels are distinct after counting each full pair as one label.

The true two states give
\[
 \mu_x^2-\nu_x\xi_x=-f_x g\, (B_x\mu_x-\nu_x^2).
\]
Substitute the measured pools and \(Q^2-PC_{\rm pool}=\lambda H\); since \(\Omega'(x)=x(x-1)(x-x')\), the result is
\[
                    \Gamma\lambda=m_x g .
\]
This also proves \(\lambda\ne0\). Eliminate the unknown \(g\) with
\(\mu_x-f_x\nu_x=g(\nu_x-f_x B_x)\), keeping it as a product equality. From the literal ordinary compensation,
\[
 \nu_x-f_xB_x
   =\frac{k_x}{\Gamma Q(x)}
          \big(\Gamma P(x) A_x+m_x H_x\big).
\]
Consequently the reduced ordinary law is
\[
 \boxed{\lambda N_x=T_x,\qquad
 N_x=\Gamma P(x) A_x+m_x H_x,\quad T_x=m_xQ(x) A_x .}
\]
It does not require computing or dividing by either individual ordinary pair weight. Both \(N_x,T_x\) are nonzero on a true candidate, but the displayed check itself never divides by them. In particular it permits \(X_R(a)=0\) or \(X_L(d)=0\): the opposite cubic is measured directly, not by dividing the quartic identity by an opposite affine read.

The two-width comparison
\[
 \boxed{N_aT_d-N_dT_a=0}
\]
eliminates \(\lambda\) without assuming a first-pool slope. For the individual laws, there is also a root-free numerator for \(\lambda\):
\[
 \lambda P(s)P(z)
   =\det(P,X_L)\det(P,X_R),\qquad
 \det(P,X_i)=P_1(X_i)_0-P_0(X_i)_1.
\]
To see this, homogenize \(E-PU=\lambda(X-s)(X-z)\) to degree two, and evaluate at the homogeneous constant and linear input \((P_1,-P_0)\). The \(PU\) term disappears and the two linear factors give exactly the right side. This is a polynomial-ring calculation and stays valid when \(P\) is constant. The resulting conditions are smaller scalar representations of the actual ordinary laws; no algebraic independence from those original two laws is claimed.

## 2. The two very small true width anchors

The opposite affine zero \(X_R(a)=0\) means exactly \(Q(a)=P_R(a)(1-a)^2(a-d)/b\); \(X_L(d)=0\) means \(Q(d)=P(d)d^2(a-d)/a\). These are actual opposite calibrated responses, since the corresponding opposite cubic is live at the plateau. In terms of the true derivative slopes and primitive quartic \(q_X\) they give, respectively,
\[
 \begin{split}
 b r_1 X_R(a)&=(a-d)r_1 Q(1)-(1-a)r_0Q(d),\\
 a\ell_1 X_L(d)&=(a-d)\ell_1 Q(0)-d\ell_0Q(a).
 \end{split}
\]
The replay starts with raw bidegrees \((42,35),(44,35)\) and removes only exact common factors of previously earned nonzero guards. The first sequence uses \(a,b,b,S-aH,r_0,r_1,\ell_1\) (some only contribute a proper divisor); the second uses \(a,a,b,S,S-aH,r_1,\ell_0,\ell_1\). The resulting anchor bidegrees are **\((6,8),(8,6)\)**. The common first-pool projectivity \(\Pi\) has bidegree \((98,84)\).

The two exact \(b\)-resultants achieve their degree bounds, 1288 and 1260. Their deterministic CRT uses 115 and 99 primes, respectively, with 6901 and 5941 modulus bits against 6889 and 5883 height bits. One modular multivariate resultant is independently compared for each anchor. Exact factor inventories, with multiplicity, are:
\[
 \begin{array}{ll}
 X_R(a)=0:&4^3,4^4,8^{52},12,12^7,18^2,44,48,620,\\
 X_L(d)=0:&4,4^4,4^6,8^{52},12^7,48,66,602.
 \end{array}
\]
An affine root is included by the original Sylvester determinant even if a leading coefficient drops at its exact \(a\).

## 3. Every nonregular factor is accounted for exactly

The following rows are first specialized in the exact coefficient field \(\mathbb Q[a]/F\). Remove only the named forbidden factors of the anchor, each linear in \(b\) after exact specialization. The full retained residue gcd is 1 in each row; its anchor retains the exact degree. The opposing \(\Pi\) degree drops shown in the last column are not used for integrality.

| Anchor | Field degree / multiplicity | Exact discarded | Original \(b\) degrees | Simple \((p,a,F'(a))\) | Retained residue \(b\) degrees |
|--|--|--|--|--|--|
| \(X_R(a)\) | 4 / 3 | none, true degree drop | 7,81 | \(29,8,1\) | 7,81 |
| \(X_R(a)\) | 4 / 4 | \(b\), once | 8,84 | \(19,16,14\) | 7,84 |
| \(X_R(a)\) | 8 / 52 | \(H\), twice | 8,84 | \(17,8,16\) | 6,84 |
| \(X_R(a)\) | 12 / 1 | \(S\), once | 8,84 | \(29,19,1\) | 7,84 |
| \(X_R(a)\) | 12 / 7 | \(z_D\), once | 8,84 | \(17,12,12\) | 7,80 |
| \(X_L(d)\) | 4 / 1 | none, true degree drop | 5,83 | \(29,21,18\) | 5,83 |
| \(X_L(d)\) | 4 / 4 | none, true degree drop | 5,81 | \(23,4,18\) | 5,81 |
| \(X_L(d)\) | 4 / 6 | \(b\), twice | 6,84 | \(17,16,14\) | 4,84 |
| \(X_L(d)\) | 8 / 52 | \(H\), twice | 6,84 | \(17,8,16\) | 4,84 |
| \(X_L(d)\) | 12 / 7 | \(z_D\), twice | 6,84 | \(17,12,12\) | 4,80 |

For the following factors, exact auxiliary \(b\)-resultant divisibility shows a genuine common affine root of the anchor with the stated nonzero guard. At the full place, the two complete residue gcds agree and are exactly \(b-b_0\), and the actual width anchor has unit derivative there.

| Anchor | Field degree / mult. | Forbidden guard | Auxiliary norm degree | \((p,a,b),\ (F'(a),A_b)\) | Auxiliary \(b\)-degree |
|--|--|--|--:|--|--:|
| \(X_R(a)\) | 18 / 2 | \(\ell_0\) | 142 | \((59,54,38),(16,6)\) | 9 |
| \(X_R(a)\) | 44 / 1 | \(\ell_0\) | 142 | \((23,5,18),(20,20)\) | 9 |
| \(X_R(a)\) | 48 / 1 | \(A_L\) | 166 | \((47,42,3),(25,10)\) | 9 |
| \(X_L(d)\) | 48 / 1 | \(G_L\) | 270 | \((37,24,15),(16,27)\) | 18 |
| \(X_L(d)\) | 66 / 1 | \(r_0\) | 120 | \((41,21,6),(4,9)\) | 6 |

The first anchor and \(\Pi\) preserve their \(b\)-degrees \(8,84\) or \(6,84\), respectively. Under the simple \(a\)-place all candidate \(b\)'s are integral by the unit anchor leading coefficient. The exact auxiliary root is integral too and in the same residue disk by the complete gcd. Since the anchor is simple there, that root is the unique one in the disk, including after algebraic extensions of the local field. Thus a candidate would make the actual guard vanish in characteristic zero. This is an exact same-root transfer, not a claim from finite-field vanishing alone.

## 4. The two remaining entire fields fail the ordinary weights themselves

| Anchor | Complete field | \((p,a,b)\) | \((F'(a),A_b)\) | Full \(b\) degrees | Old ordinary pair | Reduced \((\lambda N_a-T_a,\lambda N_d-T_d)\) | Eliminated \(N_aT_d-N_dT_a\) |
|--|--:|--|--|--|--|--|--:|
| \(X_R(a)=0\) | 620 | \((41,4,15)\) | \(17,6\) | \(8,84\) | \(25,30\) | **33,17** | 26 |
| \(X_L(d)=0\) | 602 | \((47,15,36)\) | \(2,40\) | \(6,84\) | \(20,43\) | **34,27** | 36 |

The whole anchor-\(\Pi\) gcd is \(b-15\) or \(b-36\), respectively. The replay checks the true physical shape and weight normalization at both complete ingress places, including the opposite calibrated response equality, every denominator actually used, and \(\rho=-b_8\Omega(s)\). It reconstructs the ordinary pooled weights \(B_a,B_d\) directly, checks the same reduced expressions from the two-state relation, and compares with the older third-pool marks. The first pair gives \((B_a,B_d,\lambda,\Gamma)=(22,12,19,30)\), the second \((25,4,30,34)\). All are residue values, not claimed to parametrize real tableaus. Since each width field is forced into its checked residue disk, each entire exact factor is excluded.

Both opposite affine reads must therefore be live in this remaining chart. The proof of the arithmetic field exits is characteristic zero once the actual hypotheses have been earned. The enclosing tableau reductions remain ordered-field and the both-opposite-live regular widths remain open.

## Replay and Lean scope

Run **python3 -B replay_erk11_dormant8_opposite_affinity.py** with python-flint 0.9.0 and bundled public FLINT. The source is standalone and cache-free (36.094 seconds in the checked run). Adjacent core Lean checks the exact two-state identity, root-free determinant for \(\lambda\), elimination of the third pool and of the common \(\lambda\), and the two degree ledgers on 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1. The substantive tableau and finite-place transfers are mathematical/exact-computational, not a fully formalized stage exclusion.
