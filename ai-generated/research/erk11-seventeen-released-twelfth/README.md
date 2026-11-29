# Releasing row twelve: three actual real 13-stage fourth-Beta prefixes for the 17/11 problem

Start with just the first eleven literal stages of [Stepanov's order-ten seed](../erk10-stepanov-native-upper/README.md). The [ancestry floor](../erk11-seventeen-fixed-ancestry/README.md) shows that retaining row twelve as well would make order eleven at width 17 impossible. Here a different twelfth row admits an extension to **13 strictly explicit physical rows whose actual output is exact for the fourth Beta functional on all 85 trees through size seven**. There are three certified real algebraic choices of row thirteen in the construction below. On unary grafts the genuine rows $wA$ and $wA^2$ are then exact for the fifth and sixth Beta functionals through six and five, supported on the first twelve and eleven stages, respectively. This is a positive intermediate prefix, not an order-eleven tableau or a new general stage bound.

Use $\ell_k(q)=\int_0^1(1-x)^kq(x)\,dx/k!$ and normalize derivative columns to nominal $X^{|s|-1}$. The first eleven actual raw profiles through size five have rank nine, unchanged on adjoining all five power-model columns. Solve for one genuine degree-four decoder $\Pi_5$ using zero free coordinates. The literal annihilator through size five has dimension two, with basis $h_1,h_2$ obtained from the same echelon form.

Take $t=1/2$ and add the twelfth incoming row $J_t\Pi_5$, $J_xq=\int_0^xq$. It has ideal point derivative through size six, and because the solitary old alias $P(t)$ in the linked ancestry theorem is nonzero, these twelve rows now decode every derivative through size six. Direct exact elimination gives a fifth-Beta row through size six whose twelfth weight is $1/103950$.

For a prospective thirteenth site $u$, take the genuinely strict row
\[
 A_{13,[1,11]}=J_u\Pi_5 - a\,\operatorname{ev}_t\Pi_5
       + (\lambda_1 h_1+\lambda_2 h_2)/w_u,
 \qquad A_{13,12}=a,\qquad \mu=w_u a .
\]
Keep all eleven old weights free and call the two new weights $w_t,w_u$. On every flat rooted column through seven with children of size at most five, the last two derivatives are just the corresponding scalar point values. The only other trees at these sizes are unary roots above a size-six child $s$. Their nominal correction columns from a natural row $J_x\Pi_5$ are the coefficients of $6J_x(\Pi_5 v_s)$ in powers of $x$; the high tap supplies $6(t^5-\operatorname{ev}_t\Pi_5 v_s)$ and the two row perturbations supply $6h_i v_s$. Thus the complete physical conditions are a constant linear system in the eleven old weights and two $\lambda_i$, plus the two one-variable evaluation columns and one high-tap column. This is an ordinary nonlinear-rooted computation, not a quadrature-only surrogate.

The nuisance columns have exact rank thirteen. Reducing the full 85-row system against them leaves just four equations. Write $H=X(1-14X+56X^2-84X^3+42X^4)$ and let $G$ and $c$ be the third polynomial/target returned by the exact row reduction in `next.py`. These are elements of the authenticated eight-dimensional real seed field, not reconstructed decimals. The four equations are
\[
\begin{split}
w_t H(t)+w_u H(u)&=0,\\
w_t tH(t)+w_u uH(u)&=b_2=-1/332640,\\
w_t G(t)+w_u G(u)&=c,\\
\mu H(t)&=1/1663200 .
\end{split}
\]
The first two give $w_tH(t)=b_2/(t-u)=-w_uH(u)$. Consequently the scalar equation is
\[
  H(t)G(u)-[G(t)+(c/b_2)H(t)(u-t)]H(u)=0.
\]
At $t=1/2$ it has degree six. Divide its exact gcd of degree two with $H(u)$ and its coincidence factor $u-t$; the resulting monic cubic has signs $(-,+),(+,-),(-,+)$ at the rational interval endpoints $(370,371)/1000$, $(675,676)/1000$ and $(880,881)/1000$. This proves three separate real roots on the positive embedding of the seed, not merely small residuals. The required denominators are units in the cubic quotient by exact extended Euclidean division, even without an irreducibility premise. All stage entries and output weights are recovered there. The final replay checks the elementary derivative recursion on the literal 13 rows and compares all 85 actual outputs to $(n-1)!/(n+4)!$. Specialize at any one of the isolated real roots.

Run from this directory (the optional positional argument is the repository's `ai-generated/research` directory):

    python3 -B real13.py
    sha256sum -c manifest.sha256

The calculation uses only Python's standard library together with the adjacent [exact seed-field arithmetic](../erk11-seventeen-fixed-ancestry/exact.py). It is exact math with a full literal-rooted replay, not an end-to-end Lean theorem or a conclusion that a 17-stage continuation exists.

The [literal coefficients](literal.json) give each entry as a degree-at-most-two residue in the common cubic, with exact eight-term base-field coordinates. An independent checker reads only that literal for tableau, field and branch data, builds trees by leaf grafting, and checks every *unnormalized* rooted fourth-Beta output directly:

    python3 -B verify_literal.py

To reproduce the file from the donor, run `python3 -B real13.py . --emit` with the research-directory path in place of the dot. Without `--emit` the constructor compares the existing literal byte-for-byte.
