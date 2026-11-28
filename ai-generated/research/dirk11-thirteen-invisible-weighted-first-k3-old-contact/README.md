# No intervening ghost can reuse an old proper clock in K3

The normalized characteristic-zero weighted-first DIRK11/13 K3 chart has **exactly three** intervening actual reverse \(h\)-only ghosts with pairwise distinct numbers \(r,s,\tau\), before the fifth proper weight \(a\) and after the fourth \(b=1\). Suppose either later ghost uses the number \(q\) of an **actual earlier proper weighted row**. Thus \(q\) is one of the distinct roots of the old proper \(S\), not \(a\), \(b\), or an endpoint. No ordering of the three old ordinary numbers is assumed. The proof below excludes that alias over every characteristic-zero field. It is scoped to actual K3 and does not close generic K3 or other chronologies; the unrestricted real DIRK11 interval remains 13–14.

## 1. Same-coordinate symmetric biquadratic with no formal inverse

Use the [actual K3 ingress and paid affine gate](../dirk11-thirteen-invisible-weighted-first-three-before-fifth/README.md). Write \(R=XS,\ T_4=(X-1)S,\ \delta=IR-I(XR),\ H_c=XJ_4(zX)\). With \(D=p+6,\ H=12L_*,\ \Pi=DP,\ b_*=\widehat B(1)\), put \(W_\gamma=b_*\Pi+Dp^3S=Db_*P_\gamma\). Let \(M_\gamma\) be its multiplication on \(T_4\), with determinant \(\Delta\). The true four sample ratios, \(D,b_*\), and \(\Delta\) are live. Keep the established common monic scale of \(P,G,V\).

In this quotient define \(A^0=\operatorname{adj}(M_\gamma)H_c\), \(D^0=\operatorname{adj}(M_\gamma)\delta\), as cubic remainder columns. The exact fit says
$$
\Gamma=\frac{Db_*}{\Delta}(D^0-\varepsilon A^0).
$$
The contact gives \(\Gamma(q)=\Gamma(r)=0\). The two observations have the same \(\varepsilon\). Therefore \(A^0(q)D^0(r)-D^0(q)A^0(r)=0\). At the actual pure sample \(q\), \(A^0(q)=\Delta H_c(q)/W_\gamma(q)\ne0\); \(H_c(q)\) is live by the Jacobi ordinary pencil and coprimality. The first-ghost contact exclusions give \(r\ne q\).

For \(0\le i<j\le3\), write \(w_{ij}\) for the signed complementary-minor action on the raw two-column wedge \(H_c\wedge\delta\), with the common factor \(b_*\) removed. This factor is removed polynomially: multiplication by \(S\) modulo \((X-1)S\) has columns all equal to the coefficient column of \(S\), since \(X^jS=S\). If a minor uses two entries from the \(\Pi\)-matrix in each column and \(u,v\) are the two \(S\)-entries, the identity is
$$
(ba+tu)(bd+tv)-(bc+tu)(be+tv)
=b\{b(ad-ce)+t[(a-c)v+u(d-e)]\}.
$$
Here \(b=b_*,t=Dp^3\). This is a division-free edit of the fixed minor, not a specialization that silently skips \(b_*=0\). The complementary-minor identity gives
$$
\Delta b_* w_{ij}=[A^0]_i[D^0]_j-[D^0]_i[A^0]_j .
$$

Define the symmetric biquadratic
$$
\Psi(q,X)=w_{01}+w_{02}(q+X)+w_{03}(q^2+qX+X^2)+w_{12}qX
+w_{13}qX(q+X)+w_{23}q^2X^2.
$$
Then in exact polynomial arithmetic
$$
\Delta b_*(X-q)\Psi(q,X)=A^0(q)D^0(X)-D^0(q)A^0(X).
$$
At actual data this makes \(\Psi(q,X)=A^0(q)\Gamma(X)/(Db_*^2(X-q))\), so it is a live multiple of the genuine quadratic \(\Gamma/(X-q)\) and \(\Psi(q,r)=0\). The circuit requires no division by \(r-q\) before taking the exact polynomial, and uses no formal inverse of \(M_\gamma\).

## 2. Full monic projection and actual guard logic

Take the homogeneous \((3,2)\) resultant \(R_c=\operatorname{Res}_{3,2}(F^\#,\Psi(q,\cdot))\) for \(F^\#=10(2p+3)H^2F\), followed by the full monic old \(q\)-cubic, \(p\)-cubic, and \(a\)-quartic norms. The \(q\) variable remains the actual contacted old row label throughout; the resultant and checker do not change \(q\) between any two conditions. The monic quotient algebra retains all formal multiple roots, zero leaders, and extra formal contact fibres. The only variable inverse in the projection is the ordinary monic quartic leader. The exact reduced degrees are **3492/5148**. The locally normalized base arithmetic represents every entry in \(\mathbb Q[z,z^{-1},J_4(z)^{-1}]\) and cancels exact powers of \(z\) and \(J_4\) separately throughout. It avoids relying on a large padded calculation; no specialization or other variable denominator is introduced. The exact arithmetic takes its squarefree positive primitive numerator and removes only the [proved impossible ordinary factors](../dirk11-thirteen-invisible-weighted-first-k3-a-contact/README.md#2-a-complete-exact-ordinary-clock-projection).

The resulting degree-1230 positive primitive support has exactly irreducibles **D30,D60,D1140**, saved as ascending integer coefficients in **physical.txt**. D30 and D60 are the same primitive clock factors as in the fifth-alias proof. Here their new relative-resultant kernels are checked independently.

At D30, in the full ordinary algebra \(pD\) is a unit and no old sample is 1 (full ordinary \(H_z(1)\) checked nonzero). At \(H=0\), the [cleared formal anchor](../dirk11-thirteen-invisible-weighted-first-k3-a-contact/README.md#3-the-two-exceptional-fields-are-exactly-occupied-by-forbidden-guards) gives \(S=(X+t)Q,\ t=s_2-p,\ Q=X^2+pX+p^2/D\). Since \(S(1)\ne0\), \(1+t\ne0\) and \(b_*=-p^3(1+t)\ne0\) at that guard coordinate. But \(W_\gamma=Dp^3t(1-X)Q\) has rank at most one in the quartic algebra. Its original complementary minors vanish; the deflated minors vanish as well because \(b_*\) is live on the \(H\)-zero coordinates. Hence \(R_c=0\) on the full old label cover above this guard.

At D60 we need a different argument because the minor common factor was removed. Over the exact splitting field take all three distinct old numbers \(q,q',q''\) and fourth 1. In their evaluation basis, the complementary-minor wedge evaluated at \(q,1\) picks the product of the two other \(W_\gamma\) values. These are \(b_*\Pi(q')\) and \(b_*\Pi(q'')\). The exact deflated evaluation is therefore
$$
(1-q)\Psi(q,1)=b_*\Pi(q')\Pi(q'')\bigl(H_c(q)\delta(1)-\delta(q)H_c(1)\bigr).
$$
To see it even when the diagonal matrix is singular, first prove the complementary action on a diagonal matrix of four independent entries (it is the complementary two-entry product). This is a polynomial identity, so specialize the entries to the actual \(W_\gamma\) values. Removing their common \(b_*\) factor is the previously displayed polynomial minor expansion: with \(b_*\) an indeterminate the two other entries are both multiples of it, so the deflated evaluation still has the displayed factor. Thus it also holds at \(b_*=0\), without assuming the \(\Pi\) samples are units on this guard. Since \(q\ne1\) in the complete ordinary field, that guard gives \(\Psi(q,1)=0\) for every old label. Also \(F^\#(1)=0\) there, from its cleared \(C^\#(B^\#+H(X-1))-10(2p+3)(X-1)(B^\#)^2\) expression. Thus \(R_c=0\) on all those old-label fibres.

The new norm of \(R_c\) in \(q\), acting in the full 12-dimensional \(a,p\) algebra, has ranks 10 and 11 respectively at \(103,z+100\) and \(107,z+85\). The monic derivative norms are live, and the exact ordinary gcd with \(\operatorname{Nm}_p(H)\) or \(\operatorname{Nm}_p(b_*)\) has degrees 2 and 1, respectively. By the exact guard-occupancy argument these guard coordinates fill all possible exact kernel dimensions. No actual live-guard coordinate is missed.

## 3. D1140 keeps the same actual old label through both placements

At the good place \(109,z+27\) of the irreducible D1140 field, perform [exact transposed multiplication cofactor recovery](../dirk11-thirteen-invisible-weighted-first-k3-a-contact/README.md#4-the-regular-degree-612-field) four times, with first-row selections of sizes 3, 2, 2, 2:

1. The \(q,p\)-norm of the relative resultant is a filter on the full ordinary quartic for \(a\).
2. After recovering \(a\), the \(q\)-norm is a filter on the full old-driver cubic for \(p\).
3. After recovering \(p\), the relative resultant is a filter on the **full old proper cubic** \(S\) for the actual contacted \(q\).
4. With that exact \(q\) fixed, multiplication by \(\Psi(q,\cdot)\) in the genuine full monic first-ghost cubic recovers \(r\).

Each normalized evaluation kernel forces the first/zeroth cofactor ratio, since the zeroth cofactor is nonzero at the good place. Thus all four variables are uniquely recovered in the whole exact field under any actual evaluation. The residues are \((a,p,q,r)=(13,60,81,48)\). No independent re-selection of the old \(q\) occurs in the next two residuals. The actual inverse operands for the primitive reads and the quadratic leader are also checked at this place. This descent does not presume cofactor uniqueness in formal fibres before checking it.

The other root of the genuine quadratic \(\Psi(q,\cdot)\) is \(q'=-[\Psi(q,\cdot)]_1/[\Psi(q,\cdot)]_2-r\), with residue 99. If the second ghost aliases the old number its value is \(s=q\); if the third aliases it then \(s=q'\). The **original actual grade-seven affine read** has residues **92** at \(s=q\) and **55** at \(s=q'\), both nonzero. The independently deflated true second marker has residues 60 and 60. Only the actual second marker is used and neither diagonal is asserted for the third ghost. These nonzero exact witnesses exclude both placements on the entire degree-1140 field. Together with the exact D30/D60 guard occupancy this excludes every old proper reuse in actual K3. The [independent cheaper double-old proof](../dirk11-thirteen-invisible-weighted-first-k3-double-old-contact/README.md) remains a separate cross-check.

After the separately proved fourth, fifth, original-origin and reverse-terminal exclusions, the three **intervening** K3 ghosts must all have ordinary-foreign numbers. This says nothing about the two earlier-forward Radau ghost numbers reusing a numerical ordinary value, or about any generic bound improvement.

## 4. Exact ordinary-label ledger for the intervening ghosts

The following closes all **seven** ordinary labels for the three intervening reverse ghosts \(r,s,\tau\), not for the two remaining \(h\)-only ghosts before \(a\) in forward chronology. All entries are characteristic-zero under actual normalized K3. The first ghost \(r\) is the literal row immediately after \(b\); later ghosts use the true hull rather than its first-ghost diagonal.

| Literal ordinary label | Actual first ghost \(r\) | Actual second or third intervening ghost |
|---|---|---|
| Reverse terminal \(X=0\) | [Fixed first contacts](../dirk11-thirteen-invisible-weighted-first-fixed-contacts/README.md) | [Reverse-terminal K3 packet](../dirk11-thirteen-invisible-weighted-first-k3-terminal-contact/README.md) |
| Original forward origin \(o=1/z\) | [Fixed first contacts](../dirk11-thirteen-invisible-weighted-first-fixed-contacts/README.md) | [Origin K3 packet](../dirk11-thirteen-invisible-weighted-first-k3-origin-contact/README.md), using the paid \(1/9\) tap |
| Fourth proper \(b=1\) | The actual first-ghost read has \(r\ne1\) by the live \(C(1)\) calibration in the [fixed first-contact proof](../dirk11-thirteen-invisible-weighted-first-fixed-contacts/README.md) | [Fourth-number K3 packet](../dirk11-thirteen-invisible-weighted-first-k3-fourth-contact/README.md) |
| Fifth proper \(a\) | [Fixed first contacts](../dirk11-thirteen-invisible-weighted-first-fixed-contacts/README.md) | [Fifth-number K3 packet](../dirk11-thirteen-invisible-weighted-first-k3-a-contact/README.md), using the literal fifth zero diagonal |
| Three actual old proper roots of \(S\) | [First old-contact packet](../dirk11-thirteen-invisible-weighted-first-old-contact/README.md) | The full \(q\)-cubic proof above, keeping the same actual old \(q\) through both placements |

The five distinct **actual ghost** numbers come from the existing K3 ingress. The ledger does not itself rule out a Radau ghost sharing an ordinary number; it also does not close generic K3.

## Replay

With SymPy and python-flint:

    python3 project.py
    python3 project.py --prime 1009 --sample 2
    python3 check-guards.py physical.txt --factor 30
    python3 check-guards.py physical.txt --factor 60
    python3 check-regular.py physical.txt

The complete exact projection uses normalized local arithmetic and no persistent intermediate polynomials. **--output** regenerates the approximately 1 MiB positive primitive coefficient file. The small exact arithmetic sample checks the entire complementary-minor identity versus the full adjugate. **DIRK11WeightedFirstK3OldContact.lean** certifies the symmetric divided wedge, repeated-column minor and cleared affine two-placement identity over commutative rings. The actual chronology and characteristic-zero field argument are separate.
