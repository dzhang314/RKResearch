# Six actual real fourteen-stage third-Beta prefixes through eight

There are six real-algebraic choices of this strictly explicit fourteen-stage tableau whose output is exact for $\ell_3(q)=\int_0^1(1-x)^3q(x)\,dx/3!$ on **every one of the 200 rooted trees through size eight**. Its genuine tap is the preceding fourth-Beta output through seven on thirteen stages; the lower taps follow. This is a positive prefix checkpoint for a possible 17-stage ordinary-order-eleven construction, not ordinary order eleven or an improved general stage count.

## Moving two interior sites and forcing the endpoint

Use the [released-row-twelve construction](../erk11-seventeen-released-twelfth/README.md), now letting $t,u$ both move. Write $H,G$ for the two exact old functions there, $f=G/H$, $b=\ell_4(XH)$ and $c=\ell_4(G)$. Its fourth-Beta compatibility says that the first divided difference is $[t,u]f=c/b$. The grade-five-invisible old directions and the nonlinear interstage tap are retained, not dropped. In the next scalar solve the flat trees are those whose children have size at most five. Exact row reduction shows that the nominal polynomials of their old-prefix-zero combinations through size eight are exactly the span of $H,XH,X^2H,G,XG$. The old flat numerical rank through seven is eleven.

For a third point $v$ distinct from $t,u$, the equations on $H,XH,X^2H$ give third-Beta physical scalar masses $w_i$ with
\[
     w_i H(x_i)=\frac{\ell_3(X^2H)}{\prod_{j\ne i}(x_i-x_j)}
     \qquad(x_i=t,u,v).
\]
The last two flat tests require $[t,u,v]f=A$ and $[t,u,v](Xf)=B$ for $A=\ell_3(G)/\ell_3(X^2H)$ and $B=\ell_3(XG)/\ell_3(X^2H)$. Since $[t,u,v](Xf)=[t,u]f+v[t,u,v]f$, the replay's exact $A=B-c/b\ne0$ forces $v=1$. This identity also follows by multiplying the third Beta density by $(1-X)/4$ to obtain the fourth.

Put $F=f-(c/b)X$ and $C=F(1)$. The remaining two scalar conditions are
\[
     F(t)=F(u),\qquad u=1-\frac{C-F(t)}{A(1-t)} .
\]
The latter is a quotient of cubics after cancellation. Compose it into the former, discard its exact common denominator, masked-evaluation, coincidence and endpoint factors, and normalize over the eight-dimensional Stepanov seed field. This gives the monic **degree-six** polynomial stored literally in [the fixture](literal.json). Its six distinct real roots lie respectively in
\[
 (360,363)/1000,\ (364,366)/1000,\ (626,629)/1000,\
 (707,710)/1000,\ (853,856)/1000,\ (894,897)/1000.
\]
Each interval has opposite endpoint signs by exact ordered radical arithmetic. Every inverse invoked in the construction is checked modulo the whole sextic. No irreducibility or guessed numerical coincidence is needed. The six chronological ordered pairs are the reversals of three distinct pairs, numerically near $(.362054,.854819)$, $(.365204,.708439)$ and $(.627389,.895450)$.

## Literal physical completion

Recover stages twelve and thirteen and $r_4$ by the earlier constant thirteen-column solve, now over the sextic quotient. The flat equations of the third-Beta solve reconstruct all eleven old weights $r_{3,j}$ as well as the three displayed new masses. In particular $r_{3,14}$ is a unit in this quotient. Set the full new row by
\[
 A_{14,j}=\frac{r_{4,j}-\sum_{i=1}^{13}r_{3,i}A_{ij}}{r_{3,14}}\qquad(1\le j\le13).
\]
This makes $r_3 A=r_4$ literal. The companion also proves the independent coefficient identity $r_3(I-C)=4(r_4,0)$ where $C=\mathrm{diag}(c_i)$: the two previously known high masses have exactly these ratios, and the old flat-rank eleven follows by adjoining one leaf to each eligible flat column. The new stage is a true derivative read through size six: apply the defining row to children through size five, using $r_4$ exactness and the scalar flat third-Beta equations for their unary grafts. The endpoint then pays every flat rooted tree by construction. Unary roots pass by $r_3 A=r_4$. Through eight the only remaining nonflat type is a root with one leaf and one six-vertex child, where $r_3 C A=r_4-4r_4 A$ gives the genuine required signed integral. The exact rooted replay independently checks the outcome rather than relying only on these arguments.

Run from this directory:

    python3 -B exact14.py
    python3 -B verify_literal.py
    sha256sum -c manifest.sha256

The constructor takes an optional path to `ai-generated/research` as first argument, and `--emit` as a second to regenerate the literal. By default it compares its reconstruction to the artifact. The second checker reads the literal, proves the six sign brackets, enumerates trees by leaf grafting, and checks all 200 *unnormalized* rooted outputs with separate quotient arithmetic. The mathematical coefficient field is real algebraic at each chosen root. The implementation is exact standard-library Python; this packet is not a Lean theorem.
