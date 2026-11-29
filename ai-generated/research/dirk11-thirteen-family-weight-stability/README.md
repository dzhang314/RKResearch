# Weight signs and scalar order twelve in the moving DIRK11 family

These are properties of the [moving 13-stage family](../dirk11-thirteen-free-dirty-clock/), whose ordinary nonlinear order is exactly eleven. They are mathematical with exact arithmetic replays, not new Lean theorems.

## Scalar tuning

Fix an ordered branch over its clock field \(L\). Write \(z_{\rm step}\) for the stability-function argument, \(C_1=[z_{\rm step}^{12}]R_1\), and \(M\ne0\) for the slope of the [affine rooted coefficient](../dirk11-thirteen-free-clock-identifiability/). Set
\[
 F(T)=T-y+\frac{y^2}{3(T-y)},\qquad
 W=F(1)+\frac{4(1/12!-C_1)}{M}.
\]
The exact stability formula gives scalar linear order at least twelve precisely when
\[
 (T-y)^2-W(T-y)+y^2/3=0
\]
at an admissible parameter. Its discriminant is \(W^2-4y^2/3\).
At the split place 457 the values \((y,M,C_1,W,\Delta)\) are
\((338,386,239,267,5)\). The discriminant is a nonsquare unit there, so it cannot be a square in \(L\): a square root of a unit would be integral with nonzero square residue. Thus the two tuning parameters are quadratic and conjugate over \(L\); they avoid \(0,y\) because those are in \(L\). By the literal [coefficient-field recovery](../dirk11-thirteen-free-clock-identifiability/#coefficient-field-degree), each tuned ordered tableau has degree \(2\cdot4320=8640\) over \(\mathbb Q\).

At the 331 place the tuning polynomial has two simple, admissible residues,
247 and 300. Constructing each full matrix by the rank-two update gives
\(12![z_{\rm step}^{12}]R_T-1=0\) and
\(13![z_{\rm step}^{13}]R_T-1=210\pmod{331}\).
The two simple Hensel lifts are the two characteristic-zero roots, so this nonzero next coefficient proves exact scalar linear order twelve for both. Their nonlinear order remains eleven by the unchanged bush. The real embeddings at which the tuning roots are real are not determined here.

## Exact weight signs

In the reversed ordinate \(U=1-c\), the seven weighted nodes are
\(0,1\) and the five roots of \(J_5(U)-\mu J_4(U)\), with
\(\mu=J_5(z)/J_4(z)\) for the base field generator \(z\).
The [Jacobi recurrence and interlacing](../dirk11-thirteen-k3-clock-field/)
give one proper root in each interval between consecutive zeros of \(J_4\), and one in each exterior interval relative to that polynomial. The ratio \(J_5/J_4\) is strictly increasing on each interval: in the monic recurrence the proper rational part is a negative sum of positive-residue simple fractions, as follows from the spectral resolvent of the four-by-four symmetric Jacobi matrix. The ratio at 0 and 1 is \(-1,1\). Thus the proper nodes lie in \((0,1)\) if \(|\mu|<1\); there is exactly one outside node otherwise, above 1 for \(\mu>1\), below 0 for \(\mu<-1\).

For a proper node \(U_i\), the exact degree-ten rule applied to
\(U(1-U)\prod_{j\ne i,\ j\ {\rm proper}}(U-U_j)^2\)
shows its weight has the sign of \(U_i(1-U_i)\). The two endpoint cardinal integrals are
\[
 b_0=\frac{1/42+\mu/30}{1+\mu},\qquad
 b_1=\frac{1/42-\mu/30}{1-\mu}.
\]
Indeed the integrals of \((1-U)J_4\) and \((1-U)J_5\) are \(1/30,-1/42\); reflection gives the opposite endpoint. The equalities \(\mu=\pm1,\pm5/7\) are impossible by the degree-360 minimal polynomial of \(z\). In particular all seven weights are positive for \(|\mu|<5/7\), and the endpoints are positive when \(|\mu|>1\).

The [rational interval replay](exact.txt) refines the ten distinct real roots from the clock-field proof and checks the signs by interval Horner evaluation. Roots with lower ends \(450402,478832,489324,554660,926779\) divided by \(10^6\) have all seven weights positive; the other five have \(|\mu|>1\) and precisely one negative proper weight. There are twelve ordered real embeddings over each of these ten roots. Thus 60 branches have seven positive weights, and the other 60 have one negative weight, independently of the moving parameter.

No member is algebraically stable, even on the positive-weight branches. In the [algebraic-stability matrix](https://doi.org/10.1137/0716004),
\(\operatorname{diag}(\mathbf b)A+A^{\mathsf T}\operatorname{diag}(\mathbf b)-\mathbf b\mathbf b^{\mathsf T}\),
the zero-weight Radau \(x\) stage has zero diagonal, but its cross-entry with the weighted stage \(a\) is \(b_a A_{a,x}\ne0\). That two-by-two principal determinant is negative. These taps are fixed across the family.

## Replay

From this directory, using Python's standard library:
~~~sh
python3 -B audit.py ../dirk11-thirteen-k3-unramified-9049/d360.json \
  ../dirk11-thirteen-f331-k3/tableau.json \
  ../dirk11-thirteen-k3-algebraic-tower/literals/p457-e256.json
~~~
