# The zero-marker six-quiet core cannot have both physical7 and physical9 clean

**Theorem.** Retain the real strict nineteen-stage ordinary ERK12 aligned, full-spread, two-escape multiclock core with \(Bv=0\) and \(\lambda=\mu=0\), and the [six-quiet core inventory](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image/README.md). If the actual terminal-marker multiplier \(N_1\) is zero, then the two literal positions 7 and 9 cannot both be clean. This excludes one original physical chronology only: the zero-marker alternatives with a raw 7 or raw 9, the shared-marker alternative, and the nonzero complementary-coefficient branches are not addressed. The unrestricted real ERK12 interval remains **19–20**. The proof is exact original-coordinate arithmetic, not native Lean.

## 1. Recover actual early taps, without shortening the tableau

The earlier inventory gives \(d=d_2e_2\), \(v=Ad\), five nonzero \(v\)-sites with distinct clocks, six quiet raw sites in all, and \(w=A((C-c_3I)v)\). The remaining physical positions are called clean; both \(d,v\) vanish there. Recall
\[
 F_5=\mathbb R d+vP_2^{\rm space}(C)+\mathbb R w,\qquad
 F_6=\mathbb R d+vP_3^{\rm space}(C)+wP_1^{\rm space}(C).
\]
The true uniform fit on nonzero \(v\)-sites is cubic. Put \(t=c_3\ne0\) and work with the actual normalized coordinate arrays \(X=c/t,\ V=v/v_3,\ W=w/(t^2v_3)\), where \(v_3\ne0\); use \(N=A/t\) only as a notation for normalized taps. Write \(S=X_6\notin\{0,1,2\}\). From the original first-five and sixth-row calculations the read triples \((X,V,W)\) on physical3–6 are
\[
 (1,1,0),\quad(2,-4,0),\quad(2,0,-4/3),\quad
 (S,S^2(2-S),S^2(S-1)(3S-7)/3).
\]
Here the last \(W\)-value uses \(N_{64}=S^2(S-1)(7-3S)/12\) from the genuine sixth-row equations and \(W=N((X-1)V)\).

At every receiver \(i\ge3\), the tap to physical2 is \(N_{i2}=V_i/(2X_2)\). From the actual quadratic, cubic and quartic scalar primitives and \(Av=(tI-C)v\), the four normalized linear equations for taps to physical3 and later have inputs and right sides
\[
 \begin{array}{c|c}
 X & (x^2-v)/2\\
 X^2 &(x^3-v)/3\\
 X^3 &[x^4+(x-2)v]/4\\
 V &(1-x)v .
 \end{array}
\]
Here \(x=X_i,\ v=V_i\) are the receiver values, and uppercase powers in a column are entrywise. For the first two primitives these formulas follow by subtracting the known stage-2 contribution and the calibrated pure coefficients. For the quartic, after absorbing stage 2 the affine \(V\)-multiplier is \((x-2)/4\), fixed by the literal reads at 3 and 4. These are the lower identities of the [genuine core](../erk12-nineteen-aligned-five-seven-two-escape-core-cubic/README.md), not constraints on a restricted tableau. The tap to physical1 is determined from the actual row sum once all later taps are fixed.

The input matrix on physical3–6 has determinant \(-8S(S-1)(S-2)\ne0\). The next genuine scalar primitive \(A c^4\) has fifth-grade pure part \(a d+vP_2(c)+\kappa w\). Using the real reads at 3,4,5,6 fixes its normalized \(W\)-coefficient at \(-1/5\) and \(V\)-multiplier at \((x^2+x-3)/5\) after the stage-2 contribution. Thus the fifth input, its right side, and its residual after solving the preceding four equations are
\[
 G=X^4+(X-1)V/5,\qquad \frac{x^5+v(x^2+x-3)}5,\qquad
              -\frac{(x-S)(x-2)(v+x^3-2x^2)}5 .
\]
Every formula is an identity on actual row data. The last equality is verified by the exact four-input inverse. At physical7, if clean, \(v=0\) and \(x\) is \(0,2,\) or \(S\). The first two choices reproduce literal1 or literal5, respectively, including the first tap by the row sum, which is impossible by the real nineteen-stage floor. Hence clean7 means
\[
               X_7=S,\quad V_7=0,\quad
               W_7=-S^3(3S^2-15S+20)/12\ne0 .
\]
In this case adding physical7 and input \(G\) gives determinant \(-8S^3(S-2)^3(S-1)/5\ne0\) on physical3–7. The genuine five equations recover each actual row up to 8 from its clock and \(V\)-value. If clean8 has one of the previous clean labels \(0,2,S\), the unique solution restores that earlier padded row; such a repeat is impossible.

A third distinct nonzero clean clock cannot occur at 8 either. For \(H(X)=X(X-2)(X-S)\) and any \(q\) of degree at most two, choose \(V R_2(X)\) cancelling \(H(X)q(X)\) on the three earlier distinct \(V\)-sites, and a multiple of \(d\) cancelling at literal2. This is a genuine grade-five input zero on every predecessor of 8 and hence with zero advances at the three clean positions 5,7,8. Its scalar advance is the primitive of \(Hq\). The three evaluations of this primitive at \(2,S,X_8\) have rank three: a kernel polynomial would have the four distinct roots \(0,2,S,X_8\) and derivative roots at \(0,2,S\), seven zeros with multiplicity for degree at most six. But the grade-six pure correction on clean sites is confined to \(\langle W,XW\rangle\) of rank at most two. Contradiction. Therefore physical8 is the fourth nonzero \(V\)-site. Denote its clock and fitted value by \(r,V_8\); \(r\ne1,2,S\), but \(r=0\) is **not** excluded merely from this census.

## 2. Three genuine grade-six identities and the clean-nine census

For the five-input system on physical3–7, let \(I_f(z,v)\) denote the value of advancing an input \(f\) using just those five taps reconstructed for \((X,V)=(z,v)\). This is a convenient interpolation on the five actual donor reads. The true \(W\)-row value on such a recovered row is \(W_0(z,v)=I_{(X-1)V}(z,v)\). The three genuine inputs and their scalar advances used here are
\[
 f\in\{X^5,\ X^2V,\ W\},\qquad
 s_f(z)\in\{z^6/6,\ 0,\ 0\}.
\]
For the first input its known stage-2 term is absorbed into the pure \(V\)-coefficient; the latter two inputs have zero read at stage 2. Thus on clean sites the normalized actual advance of \(f\) is \(s_f(z)+W L_f(z)\) with \(L_f\) affine, and \(L_f\) is fixed by its original reads at 5 and 7, where \(W_5,W_7\ne0\) and the clocks are distinct.

For any additional donor at \((r,v)\), the extra contribution per unit tap to the \(f\)-equation is its actual \(f\)-read minus its five-input interpolation on physical3–7, corrected by subtracting \(L_f(z)\) times the corresponding difference for \((X-1)V\). For donor8 in particular, its genuine \(W_8=W_0(r,V_8)\) is affine in \(V_8\). Write the three corrections as a column \(A(r)+V_8 B(r)\). The degrees in \(r\) of these two columns are at most five and two, respectively. At clean9 with clock \(z\), let \(D(z)\) denote the three base differences \(I_f(z,0)-s_f(z)-W_0(z,0)L_f(z)\). Its actual three equations are
\[
                 D(z)+\tau A(r)+\zeta B(r)=0,\qquad
                  \tau=N_{9,8},\quad \zeta=\tau V_8 .
\]
The formulas use the actual affine \(L_f\); hence they give original, not fitted proxy, grade-six constraints.

Assume the terminal marker multiplier is zero. Then every nonterminal clean clock is an original root of \(F=XD_5\). The clean labels of 5 and 7 are distinct interior fixed roots, so \(t=c_5/2\) and \(S=2c_7/c_5\) are fixed by their values. At clean9:
* If \(z=0,2,S\), the base reproduces the earlier padded row and \(D(z)=0\). The three cross-minors of \(A,B\) are divisible by \(r(r-1)(r-2)(r-S)\): at the three nonzero old donor clocks the true donor status makes the extra contribution zero, and \(A(0)=0\). After division they have degree at most three. At all sixty fixed repeated fixtures the three reduced cubics retain their degrees and have constant gcd at split 653. Thus \(A,B\) have rank two away from the four old factors. At \(r=0\), at least one \(B(0)\ne0\) and \(V_8\ne0\), again forcing \(\tau=0\). The other three old factors are forbidden by the distinct raw \(V\)-clocks. Therefore 9 would have no new tap and really be the padded duplicate of the earlier row. Repeated clean9 is impossible.
* Otherwise \(z=2c_9/c_5\) for a third distinct interior fixed root \(c_9\). The determinant of the three columns \(D,A,B\) vanishes. Its deflation by the same four old factors has degree at most three. The exact checks give a retained cubic leader, simple roots, avoidance of those old factors, and rank two of \(A,B\) at every remaining residue root. The possibility \(r=0\) from the removed factor is handled separately: \(D,B(0)\) are independent at a good place, so \(D+\zeta B(0)=0\) is impossible. Thus a real \(r\) is a root of the deflated cubic. The unique solution for \((\tau,\zeta)\) follows from an earned nonzero minor; \(D\ne0\) forces \(\tau\ne0\) in an actual solution, and the residue check finds \(\tau,\zeta\) units at all cubic candidates. Hence these finitely many data determine the actual \(V_8=\zeta/\tau\), its row and \(W_8\), and the actual row at clean9 including \(W_9\).

This is an original prefix recovery; the cubic roots are candidates only. The two unknown amplitudes are not assumed integral before the fixed minors have been checked.

## 3. Neither a clean nor a raw literal10 survives

For any prospective next row use the same original five-input reconstruction and allow two additional taps to donors 8 and 9. For a clean10 at clock \(y\), the three genuine grade-six equations use the same fixed affine \(L_f\) and base \(D(y)\), with two residual columns computed from the recovered actual donors. The column for raw donor 8 may be multiplied by the earned nonzero \(\tau\): it is then \(\tau A_y(r)+\zeta B_y(r)\), without a new division. If \(y\) equals a previous clean label \(0,2,S,z\), the two columns have rank two at every fixture. The earlier padded row already solves the same equations and hence is forced, contrary to the nineteen-stage floor. If \(y\) is another fixed clean label, the determinant of the two columns with \(D(y)\) is nonzero in every residue fixture. Thus 10 cannot be clean.

At raw10, there must be nonzero \(V_{10}\), since literal2 was already the unique \(d\)-site. The normalized cubic fit \(\mathcal V(X)\) is determined by the four earlier actual \(V\)-sites \(X=1,2,S,r\) with their known values. The terminal marker \(F(c)-e_{19}=a d+vM_3(c)\) determines the scaled cubic \(\mathcal M(X)=v_3M_3(tX)\) by interpolation at those same four distinct clocks, with prescribed values \(F(tX)/\mathcal V(X)\). Therefore the exact candidate polynomial for \(y=X_{10}\) is
\[
                   \frac{F(tX)-\mathcal V(X)\mathcal M(X)}
                            {(X-1)(X-2)(X-S)(X-r)} .
\]
Its degree is at most two. All denominators, its quadratic leader and simple roots, and its coprimality with the four old factors and with \(\mathcal V\) hold at all recovered residue prefixes. This gives just two candidate raw10 clocks per cubic-prefix branch; each comes with its actual value \(V_{10}=\mathcal V(y)\ne0\).

For the actual grade-six equation of each \(f\) at this raw receiver, calibrate the still-needed pure \(V\)-multiplier \(P_{3,f}\) on four earlier raw rows from the same original data:
\[
 P_{3,f}(x_i)=
       [I_f(x_i,V_i)-s_f(x_i)-W_i L_f(x_i)]/V_i
                  \qquad (i=3,4,6,8).
\]
The same interpolation gives the true multiplier because \(F_6=\mathbb R d+vP_3^{\rm space}+wP_1^{\rm space}\). Those four earlier advances use no donor beyond the old five, by strictness; recovering them with the invertible five-input matrix restores their actual causal taps. At raw10, the base difference for the three equations is \(I_f(y,\mathcal V(y))-s_f(y)-W_0(y,\mathcal V(y))L_f(y)-\mathcal V(y)P_{3,f}(y)\), plus the same two linear donor corrections. In every candidate block its three-by-three determinant with the two donor columns is nonzero. No actual two taps can satisfy the three true grade-six equations. This excludes raw10 as well as clean10.

## Exact coverage

The root split at 653 is simple with unit leading coefficient, so any of the five characteristic-zero fixed labels reduces to one of \(66,178,327,476,588\) at an extension of a place of the splitting field, and different fixed labels remain different. The twenty ordered possible \(c_5,c_7\) give sixty repeated-clean9 checks and sixty distinct new-clean9 triples. The cubic at 8 retains full degree, hence any actual algebraic root is integral before reduction; its reconstructed values then have nonzero checked unit denominators. Exactly three roots per cubic are tested in an extension, 180 in all. For each, four repeated and two new clean10 clocks give 720 and 360 checks, respectively. The raw10 quadratic again has a unit leader at each field prefix, so its prospective original root is integral at an extension. The residue field \(\mathbb F_{653^{12}}\) contains the roots in both steps (cubic factor degrees one, two, or three and then at most a relative quadratic). All 360 raw candidates are excluded. The result uses no numerical root isolation or evidence counted across different characteristic-zero branches.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
