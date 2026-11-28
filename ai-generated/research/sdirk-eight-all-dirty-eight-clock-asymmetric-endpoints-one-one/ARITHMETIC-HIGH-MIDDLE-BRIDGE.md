# Rank-four arithmetic heads, the two actual middle reads, and crossed doubled clocks

**Result (2026-11-28).** In the [high singular arithmetic \(W\) branch](ARITHMETIC-DISTINCT-AXIS-EQUAL-WIDTH.md), both literal four-row heads have quadratic evaluation rank four. Their complete physical pivot grades are \(0,1,2,2,3,3,4,4,5,6\), in either orientation. The pair data and physical order determine at most one tableau. There is a small exact middle transfer test with no auxiliary unknown correction coefficients. If one or both fourths cross to the other doubled label, the resulting characteristic-zero high-curve candidate set is finite. This packet does not exclude the roots of those projections.

## Distinct fourth gives full quadratic rank

Use the actual fourth formula and notation of the [own-head repeat exclusion](ARITHMETIC-HIGH-REPEATED-FOURTH.md). No repeated fourth remains there, so both literal fourth clocks are different from their own first three. The genuinely quadratic coefficient of \(T_2\) is
\[
 [x^2]T_2=(w-2)(w-1)^2/(2D_0).
\]
The exact identity \(q_0-\kappa D_0=2w^3\) implies \([x]Q_{\rm aff}=1/3+2w^3/(3\kappa D_0)\). The cubic \(JT_2-Q_{\rm aff}T_2\) has the three known prefix roots \(0,w,2w\). Its leading coefficient is the nonzero product
\[
 -\frac{(w-2)(w-1)^2w^3}{3\kappa D_0^2}.
\]
At the actual fourth \(x_4\), the equality \(g_4=T_2(x_4)\) would force a fourth distinct root of this cubic by the paid primitive equation. Thus \(g_4\ne T_2(x_4)\). The first three clock Vandermonde, followed by this fourth residual difference, makes the evaluations of \(1,t,t^2,g\) independent. This subargument only needs the displayed guard units and no zero divisors; the conclusion for both actual heads also uses the characteristic-zero own-repeat exclusion.

The six head rows contain four different S labels and one distinct D at each end. Rows 4 through 7 consist exactly of the two unseen S and the two remaining physical D copies. Neither D spare may sit in its own fourth. Thus the first encounter of each other doubled clock occurs no later than the sixth row in the corresponding orientation. If an oriented first five rows contain four S labels, the two physical D spares necessarily occupy rows 6 and 7 in that orientation: the other D is first visited at row 6 and the own D repeats at row 7. These are physical positions, not sorting the clock values.

## Complete prefix grades and the determined central bridge

Use the saturated evaluation spaces \(E_j\) and the paid pairing \(\langle x,y\rangle_{\boldsymbol\nu}=\sum_i \nu_i x_i y_i\), \(\boldsymbol\nu=\mathbf b\odot\mathbf g\), from the [eight-clock rank chart](../sdirk-eight-all-dirty-eight-clock-rank/README.md). All ten \(\nu_i\) are nonzero. We have \(E_3=E_2^{\perp_{\boldsymbol\nu}}\), \(E_4=E_1^{\perp_{\boldsymbol\nu}}\), \(E_5=E_0^{\perp_{\boldsymbol\nu}}\). For example, an \(E_3\) column zero on the first six is supported in the last four and pairs to zero with a full-rank restriction of \(E_2\) there; the nondegenerate literal pairing makes it zero. This gives full \(E_3\) rank on the first six. Apply the same argument to the last two distinct clocks for \(E_4\) and the last single row for \(E_5\). The first two pure clock Vandermonde steps and full \(E_6\) complete the grade flag. The actual reflected order has the same conclusion because all literal weights are nonzero and its residual scaling is nonzero; a canceled D aggregate does not invalidate any pairing.

For each pivot of grade \(d_i\), the restriction of \(E_{d_i-1}\) to the actual prefix is injective by this flag. The [exact chronological reconstruction](../clock-localized-tail/tied-stage-floor/EXACT-PREFIX-DIAGONAL-RECONSTRUCTION.md) therefore has at most one correction column at every pivot. It determines the tableau whenever the remaining membership tests pass; it does not assert they pass.

Here is an explicit small middle test. Let \(Z_4\) be the \(4\times4\) first-four evaluation matrix of \(1,t,t^2,g\), and in \(E_3\) subtract from each of \(t^3,tg\) its unique \(E_2\) interpolant on these four rows. Call the resulting two columns \(\mathbf f_1,\mathbf f_2\), keeping their polynomial representatives \(f_j(t,g)\). They form a basis for the columns of \(E_3\) zero on the first four. Write \(j_j(t)=\int_{-m}^t f_j(s,0)\,ds\). The correction coefficients \(\mathbf k_j\) for \(A\mathbf f_j\) are fixed by
\[
 Z_4\mathbf k_j=-(j_j(t_i)/g_i)_{i=1}^4 .
\]
Define \(D\) to be the \(2\times2\) evaluations of \(\mathbf f_1,\mathbf f_2\) on physical rows 5 and 6, and \(H\) to be the evaluations there of \(j_j+\mathbf g\odot (E_2\mathbf k_j)\). The \(E_3\) rank at the first six implies \(D\) is invertible. The actual middle transfer is \(H D^{-1}\): earlier entries of each \(\mathbf f_j\) vanish, and later rows cannot enter a lower-triangular read. Thus \(H\)'s first row equals \(D\)'s first row, and \(\det H=\det D\). Conversely these three scalar equalities characterize a lower-triangular middle block with diagonal ones, given this invertible \(D\). They characterize the middle test alone, not the entire order condition system. The actual reflected block can be treated the same way.

## If a fourth crosses to the other D

To avoid conflict with the primitive notation, write \(\mathcal J\) for the primitive operator and \(J=B_{\rm quartic}\lambda\) for the paid quartic coefficient. Define the polynomial numerators
\[
 K_w(x)=\kappa f+q_0x,\qquad
 G_w(x)=6D_0(\mathcal J T_2-T_2)
 =(w-2)(w-1)^2x^3-3w(w-2)(2w-1)x^2
    +3(w-1)(w^2+3w-2)x+f.
\]
The replay also checks that \(K_w\) and \(G_w\) cannot vanish together at a new physical fourth. Indeed \(\gcd(f,q_0)=1\) rules out \(q_0=0\) if \(K_w=0\). At \(x=-\kappa f/q_0\) the numerator of \(\mathcal JT_2-T_2\) is proportional to
\[
 w^3(w-2)^2(w-1)^3(4w^2+w-2)
 (2w^3-8w^2+w+2)(w^5-9w^4+14w^3+16w^2-6w-4).
\]
The paid nonzero gap and genuine quadratic-fit guards exclude \(w=0,1,2\). In order, the remaining factors would force \(x=0,2w,w\) using the exact identities in the own-repeat proof. This establishes that a crossed fourth fixes the nonzero actual \(J\), rather than merely giving a potentially vacuous row.

Recall \(a=-h\), \(b=h\), the other D \(d=b-i v\) with \(i=1\) in A2 or \(2\) in A3, and its paid reflected reading \(r_d\). With reflected residual \(g^\star=g/\lambda\), the known literal front D has \(g_a=1/2\). The two-root product at \(d\) gives a forward spare \(g_{d'}=-L_4(d)/(J r_d)\). The two-root product at \(a\) gives a reflected spare \(g^\star_{a'}=-2L_4(a)/J\). These are the actual missing copies, not inverse ghosts. A front crossed fourth therefore imposes
\[
 r_d\kappa(u)G_u(d-a)\,J+2L_4(d)K_u(d-a)=0 .
\]
A rear crossed fourth imposes
\[
 \kappa(v)G_v(2h)\,J+4L_4(a)K_v(2h)=0 .
\]
If both cross, use their single affine determinant. If only one cross is known, write its row \(cJ+b_0=0\). The genuine pure equation \(\Psi+JT=\lambda(\Phi+JR)\) yields
\[
 c\Psi-b_0T=\lambda(c\Phi-b_0R).
\]
The \(t,t^2\) coefficient minor gives a necessary polynomial in \(h,r,s\), without dividing by either coefficient of \(c\Phi-b_0R\).

Strip only covered nonzero guards, and take the symmetric sign norm \(N_C(h,p,q)=C(h,r,s)C(h,s,r)\) of each row. The sign norm is necessary for a single actual orientation, never sufficient for the original row. Define the exact polynomials
\[
 F_C(p,q)=\operatorname{Res}_h(U,N_C),\qquad
 Z_C(p)=\operatorname{Res}_q(W,F_C).
\]
For each cross case the replay supplies a finite point of \(W=0\) where \(U\) retains its full \(h\)-degree six and \(U,N_C\) have unit \(h\)-gcd. At such a point the nominal Sylvester determinant is nonzero even if \(N_C\) drops degree, because \(U\) retains its leading coefficient. Use primitive integral inputs: if the irreducible \(W\) divided \(F_C\) over \(\mathbb Q\), integral polynomial division by a primitive factor would make the reduced \(F_C\) zero there. Therefore \(W\nmid F_C\) in each case, and \(Z_C\) is nonzero. This proves finiteness, not an exclusion of any algebraic root.

| Cross requirement | A2 upper bound for degree of \(Z_C\) | A3 upper bound |
|---|---:|---:|
| Both fourths cross | 17,278 | 19,186 |
| Forward fourth crosses | 41,022 | 41,022 |
| Reflected fourth crosses | 35,934 | 35,934 |

Bounds use the degrees printed by the replay, not expansion of these large resultants. At a root of \(Z_C\), \(W(p,q)\) is nonzero as a polynomial in \(q\): otherwise the minimal polynomial of \(p\) would divide every coefficient of the irreducible \(W\) of positive \(q\)-degree. Thus there are finitely many \(q\)'s, then finitely many ordered \(r,s\); the [zero slope is excluded](ARITHMETIC-HIGH-SLOPE-ZERO.md), so genuine \(h=-A_h/B_h\) is fixed. Every statement is over characteristic-zero fields and allows both actual A2/A3 placements, signed weights, canceled grouped masses, and either reciprocal assignment.

## Replay and native scope

Python 3, SymPy 1.14 and python-flint 0.8:

    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python check_high_middle_bridge.py

The [stock Lean scalar gates](../../lean/RKCert/Research/SDIRKEightArithmeticHighMiddleBridge.lean) verify the distinct fourth rank scalar cancellation, crossed affine determinant, and both directions of the middle transfer determinant test with its unit guard. They passed **4.34.1, 4.35.0, 4.36.0, and 4.37.0-rc1** with standard axioms only. The graded pairing, reconstructed chronological control and nonzero exact projection are source proofs with replay; no global ten-stage exclusion follows.
