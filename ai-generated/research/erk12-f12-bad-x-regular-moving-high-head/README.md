# A genuine real moving earlier-contact old bank satisfying the order-twelve cubic shape equations

The [previous 19-stage order-eleven construction](../erk12-f12-bad-x-penultimate-nineteen-eleven/) does not satisfy these higher equations on its fixed old bank. Moving the original old stages instead gives an actual 12-row strict old bank for which the five cubic-shape equations below hold. Both contact donors, the earlier correction, and both later corrections are nonzero; the regular solution is not on the stationary or zero-donor boundary. This is a construction of the old bank, **not** a complete order-twelve tableau or an improved stage bound.

Fix the original opening parameter \(\theta=17/5\). The validated six evaluation clocks in physical order are approximately
\[
 (0,\ 0.659354310312,\ 0.025617648725,\ 0.880444211327,\
 0.157132200873,\ 0.420898144811).
\]
Their order is the physical chronology, not increasing clock value. The fourth value is the proposed shared old/raw clock \(x\). Both that stage and the last old stage \(h\) differ from integral evaluation of the final polynomial decoder.

## The original equations at the solution

Use the old degree-five decoder and the two lower primitives \(L_x,L_y\), and the independently occurring upper primitive \(L_h\), of the [earlier-contact construction](../erk12-f12-bad-x-relaxed-nineteen-ten/). Its [free ninth clock](../erk12-f9-free-sigma-quadratic-projection/) is retained. Write \(a=\rho,\ u=\rho\sigma\) for the first two nonorigin clocks, \(T=1-X\), and
\[
 \begin{aligned}
   R_4&\coloneqq (X-a)(X-u)(X-x)(X-y),&
   K_5&\coloneqq X R_4,& U_5&\coloneqq(X-h)R_4,\\
   \langle F,G\rangle&\coloneqq\int_0^1 X(1-X)F(X)G(X)\,dX,&
   (\mathcal DF)(X)&\coloneqq
     \frac{\int_X^1(1-s)F(s)\,ds}{1-X}.
 \end{aligned}\tag{1}
\]
The quotient is a polynomial. Let \(J_5\) be the monic orthogonal quintic for this inner product, and put \(B_4\coloneqq U_5-J_5\). The cubic \(V\), monic in \(X\), is fixed by the three linear equations
\[
 \langle B_4,V\rangle=\langle TB_4,V\rangle
   =\langle L_h/X,V\rangle=0 .\tag{2}
\]
The degree-three coefficient pivot is verified nonzero. For each choice of the five clocks, the normalized derivative source \(P_*\) is determined in the true two-dimensional old source plane by its two primitive targets at \(1,\sigma\). Its target at \(x/\rho\) is the first equation in the five-variable solve. Its target at \(y/\rho\) fixes the actual normalized strictly earlier tap. The final two taps have one degree of freedom after matching the \(B_4\) coefficient at \(h\). Use it to enforce \(\langle L_y/X,V\rangle=0\); the relevant pivot is \(\langle R_4,V\rangle\ne0\). With \(r_x(F)\coloneqq \langle U_5/(X-x),F\rangle\), the remaining four equations are
\[
 \begin{gathered}
 \langle L_y/X,(X-h)V\rangle=\langle B_4,\mathcal DV\rangle
       =\langle L_y/X,\mathcal DV\rangle=0,\\
 (\mathcal DV)(x) r_x(V)-V(x)r_x(\mathcal DV)=0 .
 \end{gathered}\tag{3}
\]
Using the original linear relation
\(P_*(x/\rho)L_x+P_*(y/\rho)L_y=XB_4\), both actual lower primitives divided by \(X\) therefore annihilate \(V,TV,\mathcal DV\). The admissible change of the last two taps adds a multiple of \(R_4\) to \(L_y/X\), and does not change its two equations in (3): \(\langle R_4,(X-h)V\rangle=0\) follows from (2); \(\langle R_4,\mathcal DV\rangle=0\) follows by exchanging integrals, since \(L_h=(JK_5-XU_5/6)/K_5(h)\), where \(JF(X)=\int_0^X F(s)\,ds\).

The five original rational equations are evaluated in **gate.py**. In the sup-norm box about **center.json** of radius \(10^{-100}\), **bound.py** proves the Newton map with fixed midpoint inverse has center displacement less than \(6.13\cdot10^{-144}\), derivative norm less than \(1.27\cdot10^{-82}\), and invertible preconditioner. Every denominator stays away from zero. The contraction theorem gives an actual real zero. The original signed values obey \(1.15<P_*(x/\rho)<1.16\) and \(-0.31<P_*(y/\rho)<-0.30\). The normalized earlier tap is about \(-0.02469977\); the two physical \(h\)-taps are about \(-0.05378099,-0.20550850\).

## How to find it without dividing by a small donor value

The search can reconstruct the opening covector from the marked integral equations. Work in physical coordinates in the three-dimensional space \(S\,\mathcal P_2\), where \(S\coloneqq X(X-a)(X-u)\). Let \(\xi(P)\coloneqq P(x)\), and let \(A_y\) be the cardinal of \(y\) at \(a,u,x,y\), divided by \(y\). Define
\[
 \begin{aligned}
 G(P)&\coloneqq\langle JP/X,(X-h)V\rangle,&
 H(P)&\coloneqq\langle JP/X,\mathcal DV\rangle,\\
 g&\coloneqq\langle A_y,(X-h)V\rangle,&
 d&\coloneqq\langle A_y,\mathcal DV\rangle .
 \end{aligned}\tag{4}
\]
On a literal lower source \(P\), the primitive divided by \(X\) agrees with \(JP/X-\tau P(x)A_y\) at the four nodes \(a,u,x,y\), where \(\tau\) is the physical earlier tap. Their difference is \(R_4\) times a polynomial of degree at most one. Both integrals in (4) annihilate that difference: for the first one use \(\langle U_5,V\rangle=\langle U_5,XV\rangle=0\); for the second use \(\langle R_4,\mathcal DV\rangle=\langle U_5,\mathcal DV\rangle=0\). Thus the two full marked equations on the literal plane are exactly
\[
                       G=\tau g\,\xi,\qquad H=\tau d\,\xi
                  \quad\text{on that plane}.\tag{5}
\]
In the chart where \(g\ne0\) and \(M\coloneqq gH-dG\) is independent of \(\xi\), its direction must be the original physical opening covector. The remaining rank test is \(\det(G,H,\xi)=0\). Conversely, if that determinant vanishes and the opening covector is proportional to \(M\), then \(G\in\mathrm{span}(M,\xi)\), and (5) holds for a unique \(\tau\). All operations here take place on the three true source coordinates; the two nonzero tests are verified in **projection.py**.

Independently, the physical \(P_*(X/\rho)\) is the unique polynomial \(P\in S\,\mathcal P_2\) satisfying \(JP(t)=-tJ_5(t)\) for \(t=a,u,x\). Indeed a homogeneous solution has \(JP\) vanishing doubly at \(0,a,u\) and also at \(x\), impossible in degree at most six unless it is zero. Modulo \(R_4\), \(JP/X-B_4\) is then its fourth target error \(JP(y)+yJ_5(y)\) times \(A_y\). Applying (4) shows \(M(P)=0\) and (5) recovers the fourth target without division by \(P(x)\) or \(P(y)\). In particular this derivation does not accept a false limit merely because a donor is becoming small. The root above was rechecked with the original five equations rather than just the projective search coordinates.

## Back to the actual twelve strictly explicit rows

**physical.py** evaluates the original eight-row opening coefficients exactly in the rationals at \(\theta=17/5\). For every tree through size five, it confirms the original degree-four decoder is exact. At size six the original derivative errors vanish at \(0,1\), are annihilated by the original opening functional, and span a space of rank three. The free-ninth projection removes its single correction polynomial and leaves exactly the two-dimensional space used in the construction. The added \(x,y\) stages integrate the ninth decoder on the true low profiles; the extra earlier tap annihilates inputs through size five. Their two corrections insert the two genuine donor evaluations, so the next decoder is exact through size six. Both later taps vanish on every input through size five. Thus the \(h\) stage is exact through size six and inserting its contrast preserves decoder accuracy there. These identities are algebraic, not conclusions drawn from small interval residuals.

The replay also reconstructs every original coefficient in the certified box and checks disjointness of all twelve padded rows, original abscissae, the six literal stage evaluations, every entry of all six integral discrepancies, and all 85 original rooted profiles through size seven by two independent enumerations. The low response has a nonzero two-by-two minor at size six, and the later upper response is already nonzero on an original size-seven profile with no immediate child of size six. No raw recurrence, nineteen-stage tableau, or full order-twelve condition is claimed in this packet.

## Exact replay

Use Python 3 and python-flint, with RK_RESEARCH_DIR pointing to the containing canonical research directory for the original pinned opening JSON. No optimizer, random seed, or floating-point search is needed.

    set -euo pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B bound.py | cmp - bounds.log
    python3 -B projection.py | cmp - projection.log
    python3 -B physical.py | cmp - physical.log
