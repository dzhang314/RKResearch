# Two nonzero values at the sole defect clock force fourth pure rank four

**Theorem.** In a real original ordinary lower triangular width-twenty order-fourteen Runge–Kutta tableau with \((e_6,e_7,e_{11})=(13,14,20)\), if the nonzero quadratic defect \(g=Ac-c^{\odot2}/2\) is supported on one numerical clock and has exactly two distinct nonzero values there, then \(f_4\ne3\), hence \(f_4=4\). If it has just one nonzero value there, the genuine exterior trace of \(F_4\) cannot be supported on only the one clock of its first exterior proper row. No assumptions on individual real weights, diagonal entries, or moving coupling, and no whole-width claim.

## 1. Genuine first exterior row and the actual cubic pure space

Let \(a=c_1=a_{11}\ne0\) be the sole original nonzero-defect clock, by the [original full-eleven ingress](../dirk14-width-twenty-unmarked-full-eleven-quadratic-support-three/README.md). Since all ordinary weights on the defect support are zero and \(b_s\ne0\), a first actual exterior row exists. Before it, all actual clocks are \(a\), each defect value is \(d_0=a^2/2\) by row sums, and every grade-\(j\) rooted stage vector has value \(a^j\) on those earlier rows by induction. At the first exterior row \(z\) (denote its clock by the same symbol), \(z=a\) would still make \(g=d_0\ne0\). If \(z=0\), its exact \(Ac=0\) gives zero total strict tap to the \(a\)-rows, then its diagonal is zero by row sum. All positive-grade weights would vanish at that row, contradicting \(L_7(0)\ne0\) for the genuine pure \(L_7(c)\in F_7\). Thus \(z\ne0,a\).

Put \(h=Ag\), genuine in \(F_3\), and \(\delta_3=Ac^{\odot2}-c^{\odot3}/3\), also in \(F_3\). At \(z\) the aggregate strict tap to the \(a\)-rows is \(z^2/[2(z-a)]\) by row sum and \(Ac=z^2/2\). Thus \(h_z=d_0 z^2/[2(z-a)]\ne0\). The actual cap \(f_3=2\) now gives \(F_3=\operatorname{span}(g,h)\). On the first exterior row the exact two-clock identities give \((\delta_3)_z=z^2(z-3a)/6\), while the first physical row has \(h=a d_0\) and \(\delta_3=2a^3/3\). These fix the actual coefficients
\[
 \delta_3=\lambda g+\mu h,\qquad
                      \mu=\frac{(z-3a)(z-a)}{3a^2},\quad
                      \lambda=a(4/3-\mu).
 \tag{1}
\]
There is no generic assertion \(\mu\ne0\) yet.

## 2. A second distinct proper exterior witness admits exact two-node primitives

Suppose there are two nonzero defect values and \(f_4=3\). Then \(F_4=\operatorname{span}(g,g^2,h)\), since the first two are independent at the two genuine values and \(h_z\ne0\) on the exterior. The true \(Ch\in F_4\) makes \(h\) exterior-supported just at \(z\): the exterior restriction of \(F_4\) is the line of \(h\), and its clock multiple must be \(z h\) there from the first actual nonzero row. Also \((C-z)h\) is in \(\operatorname{span}(g,g^2)\), forcing \(h\) to be constant within each genuine mask at \(a\).

Up to the first new exterior clock after \(z\), the original physical data use three groups: the two defect-value classes at \(a\) and the exterior \(z\) class. The \(h\)-value is constant on that exterior prefix. If \(\mu\ne0\), use (1): the actual \(\delta_3\) at each such exterior row is constant, since the literal input satisfies \(c^2=(a+z)c-az\) on all its preceding and current coordinates. If \(\mu=0\), \(z=3a\) by (1). Then the genuine \(\delta_4=Ac^{\odot3}-c^{\odot4}/4\in F_4\) has a constant value \(z^2(z^2-2az-2a^2)/4=z^2a^2/4\ne0\) there by the similar identity for \(c^3\). Its exterior component is a fixed multiple of \(h\), giving the same constancy. Thus \(A1,Ac,Ag\) have values constant within each of these three classes through that prefix. The three profile columns \(1,c,g\) are independent (two different \(g\) values at \(a\), and \(z\ne a\)), so the aggregate taps are constant within each class. Hence all actual rooted stage vectors are class-constant throughout that strict prefix, not merely their weights on some low grade.

The next distinct exterior clock cannot be zero. At such an origin \(Ac,Ac^2,Ag\) would all be zero, the last two by exterior support \(z\) of \(h,\delta_3\). The actual strict taps into the two mask classes and the exterior \(z\)-class would then all vanish by the independence of \(c,c^2,g\) there (\(a,z\ne0\) distinct and the two different \(g\) values). Its row sum makes its diagonal zero, and the literal classwise constancy then kills every positive-grade weight, again impossible for \(L_7(0)\). A next distinct exterior clock exists by exact real scalar moments and all ordinary weights exterior. Let \(y\ne0,z\) be that actual first new exterior label.

The scalar polynomial \(P(x)=(x-a)(x-z)\) gives zero numerical input on the entire strict prefix of \(y\). The true grade-four pure commutator \(K_A P(c)\), \(K_A=CA-AC-A^2\), is zero at \(y\) by exterior support \(z\). There its entry is \(-a_{ii}^2 P(y)\). Thus either the diagonal vanishes or \(P(y)=0\), and both genuine \(AP(c)\) and \(A(CP(c))\) have zero numerical entry there. Their pure errors are in \(F_3,F_4\) and vanish at \(y\) as well. The actual identities \(JP(y)=J[xP](y)=0\) give
\[
                         a+z=y,\qquad az=y^2/6 .
 \tag{2}
\]
Indeed evaluate the two primitives of the monic quadratic at nonzero \(y\) and eliminate its constant. In particular \(P(y)=y^2/6\ne0\), so the actual \(y\) diagonal is zero. Its two numerical aggregate taps to \(a,z\) are both \(y/2\), by the exact \(A1=y\), \(Ac=y^2/2\) and (2). Both original mask classes must already appear: \(Ag(y)=0\) while the aggregate \(a\)-tap is nonzero, and a single nonzero defect value cannot cancel it.

## 3. The actual \(A h\) equation is incompatible with those two nodes

Let \(d_1\ne d_0\) be the other actual nonzero defect value. At any mask row before \(y\), the only clocks in its input are \(a,z\). The actual \(\delta_3\) is \(a^3/6+a g+z(g-d_0)\) by the same two-clock identity. Now \(\mu\ne0\): the ratio \(r=z/a=3\) would violate \(r^2-4r+1=0\) from (2). Equation (1) therefore says that on both mask classes \(h\) is an affine function of \(g\), with intercept
\[
                            B=-\frac{d_0(z-a/3)}{\mu} .
\]
This follows from \(h(a,d_0)=a d_0\), \(\lambda=a(4/3-\mu)\), and the slope \((a+z-\lambda)/\mu\). Since the actual \(a\)-taps have zero aggregate defect moment and total \(y/2\), their aggregate \(h\)-input is \(B y/2\). The \(z\)-taps contribute \(h_z y/2\), with the actual prefix value \(h_z\) already calibrated in §1. But \(Ah\in F_4\) is pure and vanishes at exterior \(y\ne z\). Thus \(B+h_z=0\), equivalently
\[
                    r^3-3r^2-6r+2=0,\qquad r=z/a .
\]
Its remainder modulo the actual Gaussian quadratic \(r^2-4r+1\) is \(1-3r\); the value \(r=1/3\) cannot satisfy that quadratic. This contradiction excludes \(f_4=3\). Since \(f_3=2\), \(f_6=6\) and the intervening true pure gains are strict, the only other possibility is \(f_4=4\).

## 4. The one-value supported-exterior alternative

With just one nonzero mask value, suppose all exterior values of \(F_4\) are supported at \(z\). The first-exterior establishment of \(h_z\ne0\) and (1) still applies. Up to the next distinct exterior clock \(y\), the actual two classes at \(a,z\) have all aggregate taps fixed by \(A1,Ac\), which are constant within each class. This gives literal classwise constancy of all rooted weights. An intermediate origin is excluded by the exact \(Ac=Ac^2=0\) there and the independence of \(c,c^2\) on \(a,z\), as above, using the stated support of \(F_3,F_4\). The same \(P=(x-a)(x-z)\) refunds the \(y\) pivot and gives equations (2), with exact aggregate \(a\)-tap \(y/2\ne0\). But its entire \(g\)-weighted contribution is the single nonzero defect value times this tap, contradicting \(Ag=0\) at \(y\). Thus some grade-four pure value must occur at another exterior numerical clock in the one-value case. This latter necessary condition is not a proof that the one-value case is impossible.

## Replay

The shared verifier is reused. Independent symbolic and rational coefficient modes check the actual two-clock scalar formulas and the final quadratic–cubic incompatibility. The mathematical proof is the original physical prefix and true grade argument above.
