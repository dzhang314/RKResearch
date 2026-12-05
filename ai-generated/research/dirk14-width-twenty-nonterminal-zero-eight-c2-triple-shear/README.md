# The \(C(2)\) eight-zero-pool triple reduces to the exact-pair chart

**Scoped reduction.** Consider the original real width-20 ordinary order-fourteen lower triangular tableau in the nonterminal rank window \(b_s\ne0,\ c_s\ne1,\ (e_6,e_7,e_{11})=(13,15,19)\). Suppose \(C(2)\) holds and the true second reflected adjoint defect \(d\) has exactly eight numerical support labels, all with zero signed pools.

Then either the physical dirty support consists of exactly two rows at every label, or the tableau admits a genuine same-clock causal shear preserving every order condition through order fourteen, both terminal marks, and this rank window, which turns it into that exact-pair chart. In the latter case the actual fifth pure space before the shear has four dimensions, with three literal ghost axes and a moving head. The transformed exact-pair tableau is in the fifth-rank-four moving alternative of the [exact-pair reduction](../dirk14-width-twenty-nonterminal-zero-eight-c2-exact-pairs/README.md). This is not a closure of the remaining exact-pair chart or a new unrestricted stage bound.

## 1. The only other dirty multiplicity is one actual triple

Use the true forward pure spaces \(F_j\), ordinary spaces \(E_j\), and reflected annihilators \(M_j=\operatorname{Ann} E_{13-j}\), all in forward physical coordinates. The [cyclic ingress](../dirk14-width-twenty-nonterminal-rank-thirteen-cyclic-ingress/README.md) pays \(D_1=0,\ M_j=d\mathcal P_{j-2}(C)\) for \(2\le j\le6\), and \(f_6=6\). As \(C(2)\) makes the first original row zero at clock zero, the grade-seven scalar loss \(L_7(\mathbf c)\in F_7\) is impossible. Hence \(f_7=7\). By the [eight-label restriction](../dirk14-width-twenty-nonterminal-zero-pool-rank-seven/README.md#4-the-related-eight-label-restriction-when-f_77), for the actual local defect span and label map
\[
 W=\operatorname{span}\{d|_{c=\xi}\},\qquad
 \tau_\xi(f)=\langle d|_{c=\xi},f\rangle ,
\]
we have \(M_7\cap W=d\mathcal P_5(C)\), and the actual pure space
\[
 L=F_6\cap W^\perp=F_7\cap W^\perp
\]
is clock-invariant of rank four. Moreover \(\tau(F_6)=\mu\mathcal P_1\), where \(\mu_\xi=1/V'(\xi)\ne0\) at all eight distinct labels, with \(V\) their monic hull.

Every dirty label contains at least two physical dirty rows, since its signed defect entries are nonzero but sum to zero. Write \(K\) for the span of literal joint-zero axes (\(b_i=d_i=0\)), \(k=\dim K\), \(m\) for the count of weighted clean rows (\(d_i=0,b_i\ne0\)), and \(K_0\) for \(K\) with the literal first axis omitted if that row is joint-zero. The genuine \(F_3\) is nonzero and jointly silent by the ingress, so \(k\ge1\). The at-most-three-clean quartic gate thus applies since \(k+m\le4\); it gives \(F_4\subset K_0\), \(k_0\ge f_4\ge2\).

If \(k=2\), then \(F_4=K_0=K\) is invariant of rank two. The inherited degree-four two-detector outgoing bound would give \(f_5\ge4\), whereas the at-most-two-clean fifth bound gives \(f_5\le k+1=3\). Hence \(k\ge3\). In particular there are at most seventeen physical dirty rows. At sixteen dirty rows all eight blocks are pairs, already covered by the cited exact-pair chart. The sole other option has seventeen dirties (seven pairs and one triple), three literal joint ghosts, and no weighted clean: \(k=3,m=0\). We now consider just this option.

The proof that \(K_0\subset L\) in §1 of the exact-pair reduction did not use pair multiplicity, so it applies here too. Explicitly each such axis belongs to \(E_7=\operatorname{Ann}(d\mathcal P_4)\); its scalar degree-at-most-seven part is orthogonal to all polynomials through degree six by the genuine ordinary pairing and joint-zero weights. That part is a multiple of \(L_7\); evaluation at the literal first zero row forces the multiple to be zero. The axis is in \(F_7\cap W^\perp=L\).

## 2. A true grade-five vector in the invariant local core is jointly silent

Take \(f\in F_5\cap L\). It has equal entries on both actual dirty peers of every pair, since its local \(d f\)-pool is zero and the two nonzero \(d\)-weights are opposite. On the actual triple, write its three nonzero \(d\)-entries as \(d_1,d_2,d_3\), with \(d_1+d_2+d_3=0\). The total \(d\)-pairing with \(f^{\odot2}\) is zero: this is a genuine grade-at-most-ten product and \(d\) annihilates \(E_{11}\). All seven pairs make zero contribution individually, and non-dirty coordinates have \(d=0\). Thus both
\[
                       \sum_{\text{triple}}d_i f_i=0,\qquad
                       \sum_{\text{triple}}d_i f_i^2=0
\]
hold on the actual triple, not just globally.

Put \(x=f_1-f_3,\ y=f_2-f_3\). The two equalities become \(d_1x+d_2y=0\) and \(d_1x^2+d_2y^2=0\). Substituting the first into the second gives \(-d_1d_3x^2/d_2=0\), so \(x=y=0\). All divisions are by original nonzero dirty entries. In particular the triple values too are constant. Therefore \(d\odot f\in W\), while the true grade product also puts \(d\odot f\in M_7\). The inherited intersection and ordinary pairing give
\[
                  d\odot f=dP_5(C),\qquad b\odot f=dQ_3(C)
\]
for \(\deg P_5\le5,\ \deg Q_3\le3\). There is no weighted clean row. On dirties eliminate \(f\) using their nonzero \(d\)-entries, and on the joint-zero rows both sides vanish, to obtain \(b\odot P_5(C)=d\odot Q_3(C)\) on all physical coordinates. Pair with \(P_5(\mathbf c)\); ordinary degree-ten quadrature and signed moments through eleven give
\[
                           \int_0^1 P_5(x)^2\,dx=0.
\]
Real positivity forces \(P_5=0\). It follows from both pointwise identities that \(b\odot f=d\odot f=0\) (the \(b\)-product is zero on dirties since \(f\) is zero there, and on joint-zero rows by definition). Also \(f\) is zero at the literal first row. Thus \(F_5\cap L\subset K_0\).

Because \(CF_5\subset F_6\), the image \(\tau(F_5)\) is contained in the constant-multiplier line \(\mathbb R\mu\): a slope would have a quadratic clock multiple on eight labels, not in \(\mu\mathcal P_1\). If this image were zero, then \(F_5\subset L\), and the last paragraph would give \(F_5\subset K_0\). Genuine grade growth gives \(f_5\ge3\), so \(F_5=K_0=K\) of rank three and \(f_4=2\). This is impossible by the two-debut literal-mask rank test: take the first two distinct nonzero clocks \(a,t\) outside \(K\) and mask scalar polynomials \(X(X-a)(X-t)q\), \(\deg q\le1\), to \(K\) alone. They agree with the scalar inputs throughout those physical witnesses' prefix. Their primitive evaluations at \(a,t\) have rank two (simultaneous kernel primitives of degree at most five would have double roots at \(0,a,t\)), and the genuine grade-five errors vanish off \(K\). But the same outputs of the actual \(A|_K\) kill the rank-two \(F_4\subset K\) since \(AF_4\subset F_5=K\), so have rank at most one. The needed proper exterior clocks exist by positive ordinary square tests, since all weights on \(K\) are zero. This proves that a genuine \(w\in F_5\) may be chosen with \(\tau(w)=\mu\).

## 3. The rank-four invariant core consists of the three ghosts and one local triple vector

The actual signed product \(d\odot w\in M_7\) has nonzero pooled values \(\mu_\xi\) at every dirty label. In particular it annihilates \(F_6\supset L\). Since \(L\) is invariant, each same-clock restriction of any \(f\in L\) is again in \(L\). At a pair its two dirty values agree, and the pairing with \(d\odot w\) at just that clock is that common value times \(\mu_\xi\). Therefore all \(L\)-vectors vanish at every physical dirty pair coordinate. On the triple their values must satisfy the two homogeneous linear equations given by its local \(d\) and \(d\odot w\); these rows are independent since a constant \(w\) there would give \(\mu_\xi=0\). The local dimension is at most one. There are no weighted clean rows. Hence \(\dim L\le\dim K_0+1\); as \(\dim L=4\) and \(k=3\), this proves \(K_0=K\) and that the literal first zero row is dirty. Subtracting the genuine mask vectors from a fourth member of \(L\) leaves a nonzero pure vector \(u\) supported only on the actual triple. Thus
\[
                  L=K+\mathbb R u .
\]
The conclusion holds even if a ghost shares the triple clock; its individual axis already belongs to \(L\).

The \(\tau\)-image of \(F_5\) is one-dimensional, and its kernel is inside \(K\) by §2. This gives \(f_5\le4\). If \(f_5=3\), then \(f_4=2\), and the true grade-four flag is noninvariant because its next gain is one (the inherited invariant two-detector test requires two new directions otherwise). The single clock gain gives \(F_5=F_4+CF_4\subset K\), contrary to \(\tau(F_5)\ne0\). Hence \(f_5=4\), its kernel equals the whole literal \(K\), and
\[
                    F_5=K+\mathbb R w .
\]
We may clear the three ghost values of \(w\) by subtracting a member of \(K\).

## 4. Two actual b-zero same-clock peers can be sheared into one dirty peer

Let \(\sigma\) be the triple clock. Since \(u\in F_6\), the actual \(b\odot u\in M_6=d\mathcal P_4(C)\). This vector is supported only on the triple; the seven other distinct dirty labels force the degree-at-most-four polynomial to be zero. Thus \(b\odot u=0\) pointwise. Its nonzero local pure vector \(u\) has support on at least two triple coordinates since it satisfies the local \(d\)-annihilation with all three \(d_i\ne0\). At least two actual ordinary weights on the triple are therefore zero.

If just two of the triple rows have zero ordinary weight, these are exactly the support of \(u\). If all three ordinary weights are zero, the triple must be at clock zero. Indeed scalar exactness through degree thirteen requires at least seven distinct nonzero ordinary weighted labels (otherwise \(X\) times the square of the hull of their at most six labels has strictly positive integral). The original first dirty row at zero already uses one of the eight dirty labels, and no other weights occur outside dirties. If \(\sigma\ne0\), a wholly b-zero triple would leave at most six nonzero contributing labels, impossible. Thus \(\sigma=0\) and the literal first zero row is one of the triple. Its pure \(u\)-value is zero, so again \(u\) is supported on exactly two b-zero triple coordinates.

Write \(i<j\) for those two actual support rows in original forward physical order, and \(k'\) for the remaining triple row. The local identities \(d_i u_i+d_j u_j=0\) and \(d_i w_i u_i+d_j w_j u_j=0\), with both products nonzero, imply \(w_i=w_j\). They share the clock \(\sigma\), vanish on \(K\), and see identical \(w\)-values. Since \(E_5=\mathcal P_5(\mathbf c)+K+\mathbb R w\), they have identical entries on every original rooted stage vector through grade five. The actual \(d_i+d_j=-d_{k'}\ne0\).

Apply the [order-fourteen causal same-clock shear](../dirk14-degree-six-causal-same-clock-shear/README.md) with the later b-zero row \(j\) and
\[
 \lambda=\frac{d_i}{d_i+d_j},\qquad
 S=I+\lambda\mathbf e_j(\mathbf e_i-\mathbf e_j)^{\mathsf T},\qquad
 A'=SAS^{-1},\quad b'=S^{-\mathsf T}b=b.
\]
Its guard \(1-\lambda=d_j/(d_i+d_j)\ne0\) holds. The cited theorem guarantees lower triangularity, unchanged clocks and ordinary weights, exact order through fourteen, \(D_1'=0\), and true rooted covariance through grade eleven. In particular all three original ranks in the window are preserved. \(C(2)\) remains true (the scalar clock vectors are fixed under \(S\)). The last original \(b_s,c_s\) are unchanged, regardless of interposed rows. The reflected quadratic defect becomes \(d'=S^{-\mathsf T}d\); its entries at \(i,j\) are
\[
                         d_i'=0,\qquad d_j'=d_i+d_j=-d_{k'}\ne0 .
\]
All other original \(d\)-entries are unchanged. Therefore this is an actual order-fourteen tableau with the same rank window, now with four literal ghosts and two dirty rows at each of the eight zero-pooled labels. The genuine fifth rank is still four, hence by the exact-pair reduction its fifth space is the moving alternative. No coordinate projection has been asserted to preserve tree products, and no physical stage was deleted. This completes the promised reduction.

## Replay

The replay pins the exact inherited statements, checks the local three-row quadratic identity and guarded shear arithmetic by two exact routes, and checks the physical rank census. Its proof of order preservation uses the cited genuine rooted shear theorem, not numerical fitting or a new native Lean certificate.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
