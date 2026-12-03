# Original real DIRK14 M6 (2,2): finite inverse poles from four paid heads

**Exact scope.** Original real ordinary width-19 lower triangular order-14 RK, full \(E_{11}\), actual M6 double gain, \(k=z=2\), twelve head labels, unique proper formal clean \(a\) unheaded, and true escaping fourth. This is the proper nonformal unheaded shared \(\theta\) chart of the [original five inverse heads](../dirk14-m6-two-two-live-bw-twelve-head-nonformal-shared-five-inverse-heads/README.md). Only the first **four** genuine nonzero weighted inverse heads are used here. Their true fixed reflected-polynomial ratios supply a finite locus of at most 60 \((x,t)\) pairs for each fixed reflected proper \(1-a\), with at most one \(t\) per guarded \(x\). This is separate from the finite forward return and does not assume such a forward return, the fifth-head cubic, or a sixth inverse-grade read.

## 1. The actual reflected head equations and the absolute inverse pole

Let \(t=1-c_{17}\ne0\) be the actual inverse clock of the literal first inverse head (by the [literal tail](../dirk14-m6-two-two-live-bw-twelve-head-nonformal-shared-inverse-tail/README.md)). Normalize the first four distinct nonzero weighted inverse clocks by \(t\) to \(1,x,y,u\). From the actual fourth law,
\[
 q=X^2-4X+1,\quad d_*=5X^2-14X+5,\quad
 y=-\frac{x(x+1)}{q(x)},\quad
 u=-\frac{x(x-2)(x+1)(2x-1)}{(x-1)^2 q(x)} .
\]
Write \(S_6(X)=2X^6-10X^5+21X^4-30X^3+21X^2-10X+2\). The measured actual \(v\) ratios at these inverse head rows (relative to the first) are
\[
\begin{aligned}
 R_x&=x^3(x-2)/(1-2x),\\
 R_y&=x^3(x-2)(x+1)^2 d_*(x)/q(x)^4,\\
 R_u&=\frac{x^3(x-2)^3(x+1)^2(2x-1)^2 d_*(x) S_6(x)}
                      {(x-1)^{10} q(x)^4}.
\end{aligned}
\]
Indeed on an exterior head the genuine compensated \(R/\beta\) is a fixed nonzero multiple of actual \(v\), so its ratios are the measured ones. The two earlier tail mates give \(R_x\); the genuinely zero diagonals give \(R_y=I p_3(y)/I p_3(1)\) and \(R_u=I p_4(u)/[(\phi(u)-y) I p_3(1)]\) with the actual primitive and affine fit of the fourth-head proof. The exact expressions above are replayed from those quotients. The latter denominator is paid: \(\phi(u)-y=-3x(x+1)(x^2-3x+1)/(5(x-2)(2x-1)q(x))\ne0\), by the distinct real fourth clock and excluded golden fibre, while \(I p_3(1)\ne0\). The actual fourth head has nonzero \(R_u\), so in particular \(S_6(x)\ne0\). All divisions concern actual nonzero taps or fixed guarded clock factors.

Set \(\bar a=1-a\), another of the six fixed proper roots by \(D(1-X)=D(X)\), and \(F(T)=D(T)/(T-\bar a)\). The original \(f(1-T)=-F(T)\), so their ratios agree. Let \(\Theta'=1-\theta\) and \(s=\Theta'/t\) for the true **absolute** inverse pole. By the original [grade-nine law](../dirk14-m6-two-two-live-bw-escaping-twelve-head-headless-grade-nine-exit/README.md), exterior real heads have \(v=-f(c)/(g'(c-\theta))\); consequently
\[
      H_z=\frac{F(t z)}{R_z F(t)}=\frac{z-s}{1-s},
                       \qquad z=x,y,u .
 \tag{1}
\]
The actual \(F(t)\), \(R_z\) are nonzero, and \(s\ne1\) because the first exterior head differs from the pivot clock. Thus the right side is an affine function of \(z\) taking value 1 at \(z=1\). In particular, from \(H_x\) the true absolute inverse pole is recovered without a free scale:
\[
                  \Theta'=t\,\frac{x-H_x}{1-H_x}.
 \tag{2}
\]
The denominator \(1-H_x\ne0\) else \(x=1\), an actual distinct-head violation.

## 2. Two cleared equations and exact finite reduction

Use the actual common affine slope in (1). For each \(z=y,u\) the following holds on the original head data:
\[
 (x-1)F(tz)/R_z-(z-1) F(tx)/R_x+(z-x) F(t)=0 .
 \tag{3}
\]
Writing \(F(T)=\sum_{i=0}^5 F_i T^i\), the coefficient of \(F_i t^i\) is the rational function \((X-1) z^i/R_z-(z-1)X^i/R_x+z-X\). Clear the following factors, then perform the indicated exact coefficientwise divisions:
\[
\begin{array}{c|l|l}
z &\text{multiply by}& \text{divide by}\\
\hline
y & X^3(X+1)^2 q d_* & (X-1)^3(2X-1)\\
u & X^3(X-2)^3(X-1)(X+1)^2(2X-1)^2 q d_* S_6 &
       (X^4-4X^3+7X^2-9X+3)(3X^4-9X^3+7X^2-4X+1).
\end{array}
\]
All factors used to clear denominators are actual nonzero controls from the previous step. The divided quartics are nonzero by the genuine fourth-clock distinctness: their vanishing in the displayed \(u\) would give \(u=x\) or \(u=1\) (the simple nonzero \(x,(x-1)^2q\) factors are already guarded). The other divided factors are earlier physical guards. Each resulting coefficient is an exact integer polynomial and the two \(X\)-degrees are 7 and 15. The declared \(5,5\) Sylvester resultant in \(t\) has degree at most 110 in \(X\), including all possible degree-drop evaluations.

In the original degree-six field \(\mathbb Q[\bar a]/D(\bar a)\), the exact resultant has degree 105 and exact factorization
\[
           X^{20}(X-1)^2(X+1)^{13}q(X)^5\, S_{\bar a}(X).
\]
All displayed factors correspond to physically excluded \(x=0,1,-1,q(x)=0\). The exact residual is degree 60 in \(X\). The independent replays reconstruct all its field coefficients and compare their SHA. At the two complete split places 1237 and 1361 its full degree and derivative gcd one hold at all six fixed \(\bar a\) reductions. Therefore it is degree 60 and square-free over every real embedding of the original field. This argument uses square-free splitting, checked unit coefficient denominators, and nonzero discriminant reduction on the fixed coefficient field; it says nothing about reduction or feasibility of unknown physical clocks.

An actual common \(t\) requires a root \(x\) of this residual. If two distinct finite \(t\)'s were common roots at a guarded \(x\), two independent evaluation functionals kill the image of the declared Sylvester map, so its rank is at most eight and its determinant has a zero of multiplicity at least two there. That contradicts the simple residual root. This works even if a specialized leading degree changes; in fact the first cleared equation has top \(t^5\) coefficient \(-10F_5 X^4(X+1)^3\), nonzero under the original guards. Thus (2) reduces each allowed pair to one absolute inverse pole. We have not asserted it equals any forward pole.

## 3. Replay

The standard characteristic-zero backend uses FLINT integer multivariate resultant followed by exact field reduction. The independent direct backend builds the guarded rational coefficients, computes the exact declared Euclidean resultants over \(\mathbb Q(\bar a)\) at the 111 integer values of \(X\) spanning its proven degree bound, and reconstructs the exact field polynomial by Newton interpolation. Both check the exact discarded factor and the complete split-prime square-freeness. No inverse scalar degree beyond the already paid fourth-head computation is used here.

~~~sh
bash replay.sh             # python-flint available
bash replay.sh direct      # pure stdlib rational field
sha256sum -c SHA256SUMS
~~~
