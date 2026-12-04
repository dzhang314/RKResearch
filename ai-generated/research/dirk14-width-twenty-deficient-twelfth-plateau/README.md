# An actual deficient eleventh-to-twelfth plateau is confined to three marked quadratic-free rank cells

**Statement.** In an original real, ordinary, lower triangular 20-stage Runge–Kutta tableau of order fourteen, suppose the genuine numerical space has a deficient plateau \(E_{11}=E_{12}\), with grade equal to tree order minus one. The only remaining possibility has \(C(2)\), \((e_6,e_7,e_{11},e_{12})=(12,14,19,19)\), and its sole double gain from grade seven to eleven is at 7→8, 8→9 or 9→10, not at 10→11. If the original terminal clock differs from one, original stage 19 necessarily has clock one, zero diagonal and nonzero ordinary weight. The surviving conditions do not prove existence or change the unrestricted real interval \(20\) to \(21\).

## 1. A causal section leaves all scalar reads and reflected defects exact

Put \(W=E_{11}=E_{12}\). The actual original \(A,C\) preserve \(W\), since they advance the grade by at most one. In particular \(W\) splits into the numerical clock fibres and contains \(\mathbf1\). At each clock retain its earliest successively independent coordinate evaluations on \(W\). Let \(P\) select these rows in their actual global chronology and \(S\) be the unique section with image \(W\). Every missing row of \(S\) reads earlier retained rows **of the same clock only**. Thus \(PS=I\), \(S\mathbf1=\mathbf1\), \(CS=SC'\), and
\[
  A'\coloneqq PAS,\qquad \mathbf b'\coloneqq S^{\mathsf T}\mathbf b
\]
give a lower triangular compact tableau; the intertwining is exactly \(AS=SA'\). Its abscissae are the literal retained ones. In particular there is no reordering by clock. The adjoint \(S^{\mathsf T}\) intertwines the transposes, so for the genuine reflected-clock defects
\[
  D_j=A^{\mathsf T}(Y^{j-1}\mathbf b)-Y^j\mathbf b/j,
       \qquad Y=I-C,
  \qquad D_j'=S^{\mathsf T}D_j .
\]
Both \(D_1'\) and \(D_2'\) vanish, since \(D_j\) kills \(E_{13-j}\). Every other displayed reflected annihilation descends too: the compact stage space through grade twelve is precisely \(P E_j\), and \(SPv=v\) on those original spaces. The actual stage vectors through grade thirteen are the restrictions \(P\boldsymbol\Phi_t(A)\): at a root every incoming \(A\) receives a vector of grade at most twelve, and restriction commutes with entrywise products. All elementary weights through grade twelve are preserved. Also every scalar moment, and every mixed scalar polynomial read on a rooted vector through grade twelve within the original grade-thirteen budget, is preserved, because \(C\) preserves \(W\).

This compact array need not have all elementary weights at grade thirteen. The one further paid pairing used below is \(F_6 E_7\) when \(E_7=E_6+C E_6\). It survives because the entrywise product of two members of \(E_6\) lies in \(W=E_{12}\), and multiplication by \(C\) preserves it. No assumption of multiplicativity of the section is made.

## 2. The compact terminal forces the only possible low rank tuple

Trim any trailing zero weights of the compact array, merely restricting to its initial segment. This keeps every available elementary weight and scalar pairing, and every exact adjoint relation: a trailing zero-weight row contributes nothing to any \(D_j'\); lower triangularity also makes the trailing coordinates of every such covector zero. There is a last live weight by the constant moment. Its last clock is one, and the last column is zero, by the literal terminal equations in \(D_1'=D_2'=0\).

On this prefix use the [saturated terminal-zero cubic obstruction](../dirk14-width-nineteen-full-eleven-forces-marked-c2/README.md#1-a-genuinely-saturated-terminal-zero-cubic-flag-is-impossible-at-any-size). The inputs of that argument are the actual first reversed zero row and clock, a nonzero first scalar weight, \(D_1'=D_2'=0\), the true \(D_j'\) annihilations, lower triangularity, clock and transpose advances of the terminal-zero annihilators, and the scalar moments through degree twelve. They all survived explicitly in §1 and the prefix. It follows that the terminal-zero annihilator of grade seven has dimension at least five. Its entire dimension is no greater than the original \(e_{11}-e_7\): deleting \(t\) rows after taking the compact array can lose at most \(t\) of its earlier rank \(e_7\). The [original real rank window](../dirk14-width-twenty-terminal-one-cubic-normalization/README.md) gives \(e_7\ge14\) and \(e_{11}\le19\) under this deficient-plateau assumption. Hence \(e_{11}=19,e_7=14\); the entire annihilator vanishes at the new terminal, so that actual coordinate vector belongs to the prefix \(E_7\).

For the original tableau there are only two ties at \(e_7=14\): \((f_6,f_7,\delta)=(5,6,0)\) with \(C(2)\), and \((6,7,1)\) without it, where \(e_7=f_7+8-\delta\). This follows from the paid strict pure growth, \(f_6\ge f_3+4\), the real scalar test, and the true zero first row under \(C(2)\). Both give \(F_7=F_6+C F_6\) by the outgoing Hermite test at their unit pure gain. Therefore \(E_7=E_6+C E_6\) in both cases, exactly as required for the preserved pairing in §1. That pairing now forces \(F_6\) to vanish at the compact live terminal, since its coordinate axis is in prefix \(E_7\) and its ordinary weight is nonzero. Then \(F_7\) also vanishes there. In the second case \(L_7(c)\in F_7\) for the shifted Legendre polynomial, while \(L_7(1)=1\). Projection respects this inclusion and yields a contradiction. Thus the **original** plateau has \(C(2)\), \(f_6=5\) and \(e_6=12\).

In fact no trailing row was trimmed here. The compact prefix still has order thirteen, and its scalar mixed tests through grade thirteen remain exact. It retains \(C(2)\); the first row is thus literally zero. The paid grade-six and strict-gain lemmas give \(f_6\ge5,f_7\ge6\) on that prefix. A degree-at-most-seven scalar polynomial coinciding with its pure \(F_7\) vanishes at zero; pairing against all degree-at-most-six polynomials then separates by the positive \(x\)-Gram, using exactly the surviving grade-thirteen scalar mixed budget. Hence its \(e_7\ge14\). Its terminal-zero annihilator still has dimension at least five, so it must have at least nineteen rows. The compact array already had exactly nineteen rows. Its physical last weight is consequently nonzero, and it itself has all the endpoint facts just paid.

In codimension one let \(\eta\ne0\) generate the original annihilator. It is a joint adjoint eigenvector of \(A^{\mathsf T}\) and \(C\), from invariance; its nonzero support lies at a single clock. The compact section eliminates exactly the latest physical stage \(r\) with \(\eta_r\ne0\), redistributing into earlier rows of that clock. If the original terminal clock differs from one, \(r\) must be the original terminal, since otherwise its clock and weight are unchanged at the compact terminal. The compact tableau then has the original leading 19-row matrix, so stage 19 originally had clock one and zero diagonal. Its weight did not change because it is at a different clock from \(r\). It is nonzero as proved above.

## 3. A missing pairing must come from a genuinely new local profile at two complementary grades

For the one-dimensional compact section and any physical vector \(v\),
\[
   SPv=v-\mathbf e_r\,\eta^{\mathsf T}v/\eta_r.
\]
If \(b_r=0\) or \(\eta\) also kills \(E_{13}\), the compact stage vectors through thirteen then give every original order condition. That contradicts the [real width-19 exclusion](../dirk14-width-nineteen-original-complete-audit/README.md). Hence \(b_r\ne0\), and some actual grade-thirteen rooted vector is not killed by \(\eta\). Unary roots cannot be such a vector because \(A\) preserves \(W\). For a nonunary root split its actual child contributions into two nonempty groups, with grades \(j\) and \(13-j\), \(1\le j\le6\); each corresponds to an entrywise product of the true child vectors, in the genuine space of its grade. For \(j=1,2\) its lower-grade factor is scalar by \(C(2)\), so is constant on the support of \(\eta\). For \(j=6\) the preserved \(E_6 E_7\) pairing is in \(W\). Therefore an actual lost product has \(j\in\{3,4,5\}\). Its two factors must grow the restriction ranks of \(E_j,E_{13-j}\) on the support of \(\eta\) at their respective grades. Otherwise replace either factor on that support by one grade lower and the product is killed by \(\eta\) at total grade twelve.

In particular the restriction of \(E_6\) on the support is more than one-dimensional. It is totally isotropic for the nonsingular diagonal form \(\sum_i\eta_i u_i v_i\), since \(E_6E_6\subset W\). Projection to either sign coordinates of an isotropic real space is injective. Thus the original covector has at least two positive and two negative entries at that same clock. This argument does not make any sign claim about the ordinary weights.

## 4. Three complementary high-grade jumps remain, not four

In the compact tableau, \(F_7=F_6+CF_6\), \(f_6=5,f_7=6\), and \(F_7\) is zero at both actual endpoints (first clock zero and last clock one). The incoming Hermite test at grade seven excludes invariance of \(F_7\) because its incoming pure gain is one; this uses only low true grades and scalar moments. Thus \(F_7+CF_7\) has dimension at least seven and is still zero at both endpoints. Its intersection with scalar polynomials of degree at most seven is zero: an overlap \(p\) has \(p=x(1-x)q,\ \deg q\le5\); the preserved scalar test against \(q\) gives \(\int_0^1x(1-x)q(x)^2\,dx=0\). The same test ensures scalar evaluation at degree seven is injective. Therefore \(E_7+CE_7\) has dimension at least fifteen and equals \(E_8\) whenever \(e_8=15\). This equality applies to the original low spaces as well by the injective projection on \(W\).

If \(e_8-e_7=1\), then \(E_8\) cannot be clock invariant: its annihilator \(M_5\) would be clock invariant with only one genuine outgoing dimension to \(M_6\), contradicting the [weighted two-detector argument](../dirk13-real-seventeen-forces-c2/README.md). Similarly \(e_9-e_8=1\) excludes clock invariance of \(E_9\) via \(M_4\to M_5\). These uses have the genuine compact adjoint/clock advances, exact primitive defects, and exact scalar moments from §1, and the relevant annihilators are terminal-zero by the earned grade-seven mark. At a subsequent ordinary unit gain the space is consequently generated by the previous space and its clock multiple. Such a gain cannot change the restriction on the support of \(\eta\).

The original four strict gains \(e_7=14\) to \(e_{11}=19\) spend one double. The clock-generated steps just proved leave these possible lower complementary grades for an actual lost product:

| Double gain | Possible \(j\) left by the tests |
|---|---|
| 7→8 | 4, 5 |
| 8→9 | 3, 4 |
| 9→10 | 3 |
| 10→11 | None |

The last plateau variant would therefore be a true smaller order-fourteen tableau, not just a test array, and is impossible. The other three lines are necessary alternatives only.

## Replay boundary

The two exact modes test the causal compact section, adjoint and scalar-read identities, the plateau cap, and the grade gain table independently. Their rational controls deliberately include a section that is not multiplicative. The exclusion itself uses the written projections and pinned mathematical lemmas; there is no new whole-tableau Lean theorem.
