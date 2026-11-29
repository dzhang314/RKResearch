# One further physical stage rules out the regular four-terminal real order-eleven chart

This theorem uses **no pointwise-alignment assumption**, no high-stage ansatz, and no hypothesis that the extra stage is a clone. Work over a characteristic-zero field for the rank claim. Let \(A\) be a strict \(n\)-stage tableau, \(n\ge4,\ p\ge3\), with three actual rows \(q_1,q_2,q_3\) reading the usual positive shifts \(\ell_1,\ell_2,\ell_3\) on every ordinary rooted profile through size \(p\). Assume (i) the first \(n-1\) stages have full physical rank through \(p-1\) and (ii) all \(n\) stages have full physical rank through \(p\). Assume also that the last four physical stages have distinct clocks and **all four** \(q_1\) masses there are nonzero; the final \(q_2\) and \(q_3\) masses must also be nonzero. Suppose one arbitrary newly appended strict stage permits *both* \(\ell_1,\ell_2\) to be read through \(p+1\).

**Then the first \(n-2\) physical stages have rank at most \(n-4\) through \(p-2\).** Already with just distinct final clocks \(u,v\) and live last \(q_2,q_3\) masses, the penultimate-to-final tap vanishes. If the penultimate \(q_1\) mass is live, \(u=1\).

In particular take \(n=14,p=8\) over \(\mathbb R\). If the joint physical/model rank on the first twelve through six is at least eleven, these assumptions are inconsistent with ordinary seventeen-stage order eleven. Indeed a nonzero nominal alias then exists through six. It is \(XP,\ \deg P\le4\), by the true origin. The [unconditional positive-shift prefix necessity](../erk11-fourteen-dense-second-beta/POSITIVE-SHIFTS.md) requires the actual \(\ell_1,\ldots,\ell_5\) there, as well as the three-on-fourteen/two-on-fifteen reads; integrating against \(X(1-X)\) would make \(P\) orthogonal to every quartic, including itself. The joint-rank premise is separate. This excludes the [genuinely nine-site nonaligned triple](../erk11-nine-site-rooted/README.md) from receiving an arbitrary fifteenth row for the two next shifts: for that actual prefix physical first-eleven rank already equals eleven, contradicting the rank conclusion itself. The earlier positive weighted results remain valid.

## The endpoint and the necessary global twisted alignment

Let \(Y=I-C,\ q_4=q_3Y/4\), so \(q_4\) pays through \(p-1\). The actual unary and root-leaf recurrences make \(q_{m+1}-q_m A\) and \(q_mY-(m+1)q_{m+1}\) null through \(p-1\) for \(m=1,2,3\). There is a unique such \(\theta\) with \(\theta(v)=1\): a null row's last coordinate determines it by the first-\((n-1)\) rank assumption, and \(q_2(v)\ne0\) provides a nonzero example. Hence
\[
 q_m A=q_{m+1}-q_{m+1}(v)\theta,\qquad
 q_mY-(m+1)q_{m+1}=d_m\theta,\quad d_m=(1-v)q_m(v)-(m+1)q_{m+1}(v).
\]
We took \(d_3=0\) by definition. The two existing rows are unique through \(p\) by full \(n\)-rank. Their defects at size \(p+1\) must be proportional if a single new stage repairs them: a linear combination of the new readouts cancels its last coefficient and, by uniqueness, equals the same combination of old readouts. At least one new coefficient is nonzero, since some size-\(p\) column \(\Phi_t\) has \(\theta\Phi_t\ne0\) and a unary over it has nonzero old defect. On that *same* child the two-dimensional unary defect is \(-p\theta\Phi_t\,(q_2(v),q_3(v))\); its extra root-leaf defect is \(-\theta\Phi_t\,(d_1,d_2)\). Thus \(q_2(v)d_2=q_3(v)d_1\). With both terminal masses live this says \(d_m=\kappa q_{m+1}(v)\) for \(m=1,2\): the three rows are *twisted* rather than initially pointwise aligned.

Write \(a=a_{v,u}\), \(x=q_1(v),y=q_2(v),z=q_3(v), h=(v-u)\theta(u)\). The rank-one relation is \((1-v)(y^2-xz)=yz\). At the penultimate coordinate the two adjoints and leaf identities yield
\[
       (1-u)a x=(3a-h)y,\qquad (1-u)a y=(4a-h)z .
\]
For example subtract \(\theta(u)\) times the final-coordinate leaf equation from the penultimate one, then use the earlier and later adjoints there; only the last physical stage can tap \(u\). Cross-multiplication gives \(a(u-v)yz=0\), formally checked in [TerminalExtension.lean](TerminalExtension.lean). Thus \(a=0\), then \(\theta(u)=0\). The adjoints give \(q_2(u)=q_3(u)=q_4(u)=0\); the first leaf relation now gives \(u=1\) if \(q_1(u)\ne0\). This last two-slot statement did not divide by a possibly zero \(1-u\), nor require \(q_1(v)\ne0\).

## Two nulls on the shorter prefix, now without initial alignment

Under the four-slot assumptions let \(V=1-v\ne0\). Terminal twisted alignment implies \(Vq_1(v)=(2+\kappa)q_2(v)\), \(Vq_2(v)=(3+\kappa)q_3(v)\), so \(\kappa=-2,-3\) are impossible on this branch. Take normalized clock \(z_j=(1-c_j)/V\), null ratio \(R_j=q_1(v)\theta_j/q_1(j)\), and normalized tap \(T_{ij}=q_1(i)a_{ij}/(q_1(j)V)\) only on the live four terminal slots. Let \(f_m(z_j,R_j)=\{q_m(j)/q_m(v)\}/\{q_1(j)/q_1(v)\}\). Here \(f_1=1\),
\[
 f_2=((2+\kappa)z-\kappa R)/2,\quad
 f_3=((3+\kappa)zf_2-\kappa R)/3,\quad f_4=zf_3 .
\]
The last choice is ordinary \(q_4=q_3Y/4\); **no \(\kappa+4\) divisor** occurs. At the endpoint and last slot the pairs \((z,R)\) are \((0,0),(1,1)\). At the antepenultimate \(t\) write \(w=z_t\), and at the fourth-last \(s\) write \(X=z_s\). Then \(0,1,w,X\) are all distinct. The three adjoints become
\[
    \sum_{i>j} T_{ij} f_m(z_i,R_i)=(z_j f_m(z_j,R_j)-R_j)/(m+1),\qquad m=1,2,3.
\]
In particular the \(m=2,3\) equations at \(t\) give
\[
 D R_t=w^2(\kappa+2)B,\qquad
 T_{vt}=-w^2(\kappa+2)(w-1)/D,\quad
 B=(\kappa+3)w-4,\quad D=\kappa(\kappa+3)w^2-2\kappa w-2 .
\]
The first equality is undivided. If \(D=0\) it forces \(B=0\); substituting \(w=4/(\kappa+3)\) gives \(D=6(\kappa-1)/(\kappa+3)\), hence \(w=1\), excluded. Thus \(T_{vt}\ne0\).

Put \(\Lambda=\theta(C-vI), r_4=q_4-q_4(v)\theta\). On the first \(n-2\), all three rows \(\Lambda,\theta A,D_4=r_4Y-5r_4A\) are null through \(p-2\). The support follows from the dead penultimate tap, endpoint, and \(\theta(u)=0,\theta(v)=1\). Nullity uses the old \(\theta\) on a tree and its leaf or unary graft, and the two equal \(\ell_5\) payouts from \(r_4\). Suppose the null space has dimension at most one.

**Regular \(\Lambda\ne0\).** Then \(\theta A=\beta\Lambda\), \(D_4\) is a multiple of \(\Lambda\); \(T_{vt}\ne0\) forces \(R_t\ne0,\ B\ne0\). Writing \(q_5=q_4Y/5\) merely as an auxiliary row, expansion of \(D_4\) gives \(q_4A=q_5-q_5(v)\theta+\eta\Lambda\). These add two moment equations,
\[
     \sum T_{ij}R_i=\beta(1-z_j)R_j,\qquad
     \sum T_{ij}f_4(z_i,R_i)=(z_j f_4(z_j,R_j)-R_j)/5+\nu(1-z_j)R_j .
\]
Evaluation at \(t\) gives \(\beta=1/B,\ \nu=(\kappa w-w+1)/(5B)\). Now at \(s\) use the \(m=2,3,4\) equations and the \(R\)-equation. Their only active future normalized taps are \(T_{ts},T_{vs}\): the penultimate contributions vanish. Subtract the \(m=2\) equation from the other three to eliminate \(T_{vs}\). In each resulting equation the right side is affine in \(R_s\). The three-column compatibility determinant (tap coefficient, right-side linear coefficient, right-side constant) is exactly
\[
 -\frac{wX^2(\kappa+2)^2(\kappa+3)(X-w)^2(w-1)(X-1)}
             {30 B D}\ne0 .
\]
There is no division by \(R_s\) or any expression in its clock \(X\).

**Singular \(\Lambda=0\).** No global last-clock uniqueness was assumed. Here \(\theta\) is supported on slots with the final clock, \(R_s=R_t=0,\ w=4/(\kappa+3)\). The nonzero \(t\)-component makes \(\theta A\) span the supposed sole null; thus the fourth equation instead is
\[
       \sum T_{ij}f_4(z_i,0)=(z_j f_4(z_j,0)-R_j)/5+\mu\sum T_{ij}R_i
\]
when the written zero argument is applicable; at the final future use its actual \(R_v=1,\ f_4(1,1)=1\). At \(t\) this gives \(\mu=(5\kappa-1)/(5(\kappa+3))\). The \(m=2,3,4\) equations at \(s\), in the two unknowns \(T_{ts},T_{vs}\), now have compatibility determinant
\[
          -\,\frac{X^2(\kappa+2)^2((\kappa+3)X-4)^2}{45(\kappa+3)^2}\ne0 .
\]
This covers the branch \(B=0\) in particular. Both alternatives contradict null dimension at most one.

## Scope and checks

[verify.py](verify.py) derives the normalized \(f_m\), the antepenultimate reduction, both rank-one determinant obstructions and the singular denominator substitution symbolically. \`python3 -B verify.py\`, \`lean TerminalExtension.lean\`, and \`sha256sum -c manifest.sha256\` replay the packet. The native division-free two-slot lemma was checked on stock Lean 4.34.1, 4.35.0, 4.36.0, and 4.37.0-rc1; the actual rooted rank bridge and four-slot determinants are mathematical/SymPy, not presented as native tableau endpoints.

This is a conditional regular-chart obstruction, **not an unconditional seventeen-stage lower bound**. Repeated terminal labels, dead terminal masses, failure of either full-rank hypothesis, or smaller joint rank may matter. A repeat need not mean a duplicate physical derivative. In particular two equal terminal clocks with different incoming rows constitute a genuinely separate architecture that the proof does not close.
