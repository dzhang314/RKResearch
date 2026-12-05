# Sharp DIRK depth with joint algebraic stability and L-stability

Over the reals, the minimum number of sequential dependency layers for DIRK with both algebraic stability and L-stability is **1, 2, 2, 3** at orders 1–4. At order four, a real algebraic four-stage tableau has two independent first-layer solves followed by two singleton layers. The witnesses below have exactly the indicated order; rational attainment at orders three and four is not asserted. Depth counts vertices in a longest strict dependency path.

## Lower bounds

The [algebraically stable DIRK depth proof](../dirk-algebraically-stable-depth/README.md) requires two layers for order three and three layers for order four. It also proves that zero-weight stages may be deleted from an algebraically stable method without affecting positive-weight stages. If an order-two algebraically stable tableau has just one layer, the surviving matrix is diagonal. The order-two identity \(M\mathbf1=0\), with \(M=\operatorname{diag}(\mathbf b)A+A^{\mathsf T}\operatorname{diag}(\mathbf b)-\mathbf b\mathbf b^{\mathsf T}\), then gives \(a_{ii}=1/2\) at every positive-weight stage. The stability function is implicit midpoint's, with stiff limit \(-1\), so it is not L-stable.

## A construction that controls both conditions

For real parameters \(r_i\) and positive weights summing to one with \(\sum_i b_i r_i=0\), set
\begin{equation}
 a_{ii}\coloneqq b_i(1+r_i^2)/2,\qquad
 a_{ij}\coloneqq b_j(1+r_i r_j)\quad(j<i),\qquad y_i\coloneqq b_i r_i.
\end{equation}
Then \(M=\mathbf y\mathbf y^{\mathsf T}\) and \(M\mathbf1=0\), giving algebraic stability and the order-two condition. There are no scalar poles in the closed left half-plane since all diagonals are positive. For \(\mathbf u=(I-zA)^{-1}\mathbf1\), expansion of \(|1+z\mathbf b^{\mathsf T}\!\mathbf u|^2\) yields \(1+2\operatorname{Re}(z)\sum_i b_i|u_i|^2-|z|^2\mathbf u^*M\mathbf u\), so the tableau is A-stable.

The following planar formula lets us prescribe the stiff limit. With \(\mathbf x=A^{-1}\mathbf1\), set
\begin{equation}
 \mathbf v_i\coloneqq(1,r_i)^{\mathsf T},\qquad
 \mathbf E_i\coloneqq (1,0)^{\mathsf T}-\sum_{j\le i} b_j x_j\mathbf v_j,\qquad
 H_i\coloneqq I-\frac{2\mathbf v_i\mathbf v_i^{\mathsf T}}{\mathbf v_i^{\mathsf T}\!\mathbf v_i}.
\end{equation}
The triangular solve gives \(b_i x_i=2\mathbf v_i^{\mathsf T}\!\mathbf E_{i-1}/(\mathbf v_i^{\mathsf T}\!\mathbf v_i)\), hence \(\mathbf E_i=H_i\mathbf E_{i-1}\). The stiff limit \(1-\mathbf b^{\mathsf T}\!\mathbf x\) is the first component of \(\mathbf E_s\). If \(r_1r_2=-1\), the first two stages are independent and \(H_2H_1=-I\). We can therefore use the same condition both to remove a dependency and to fix the direction after the first pair.

Let \(C=\operatorname{diag}(\mathbf c)\), where \(\mathbf c=A\mathbf1\). The order-three conditions follow by imposing \(\mathbf b^{\mathsf T}\!\mathbf c^{\odot2}=1/3\): the other follows from \(\mathbf b^{\mathsf T}\!A=\mathbf b^{\mathsf T}(I-C)\). For order four, impose in addition \(\mathbf y^{\mathsf T}\!\mathbf c=0\) and \(\mathbf b^{\mathsf T}\!\mathbf c^{\odot3}=1/4\). Then \(M\mathbf c=0\) gives \(\mathbf b^{\mathsf T}\!CA\mathbf c=1/8\). The same row identity gives \(\mathbf b^{\mathsf T}\!A\mathbf c^{\odot2}=1/12\) and \(\mathbf b^{\mathsf T}\!A^2\mathbf c=1/24\). These are all the additional conditions at order four.

## Witnesses

Orders one and two are attained by implicit Euler and, respectively, the rational two-stage tableau with rows \((1/3,0),(1/2,1/4)\) and weights \((3/5,2/5)\), checked in the linked depth proof.

For order three take
\[
 (r_i)=(1/4,-4,1),\qquad (b_i)=((16-20d)/17,(1+3d)/17,d).
\]
The first pair gives \(-I\); the last reflector sends \((-1,0)^{\mathsf T}\) to \((0,1)^{\mathsf T}\). The remaining moment condition is \(45d^3-24d^2+12d-4=0\), with a root in \((0,1/2)\). Here \(a_{32}=-3b_2\ne0\), so the depth is two. The replay also bounds the strictly nonzero order-four tall-tree residual.

For order four take
\begin{equation}
 u\coloneqq\frac{t+1}{1-t},\qquad (r_i)\coloneqq(1/3,-3,t,u),\qquad
 s_0\coloneqq1-a-d,\qquad m\coloneqq-at-du,\qquad
 (b_i)\coloneqq(3(m+3s_0)/10,\ s_0-3(m+3s_0)/10,\ a,\ d).
\end{equation}
The first pair gives \(-I\). The last two reflector normals differ by \(45^\circ\) modulo sign, since \((1,u)^{\mathsf T}\) is proportional to \((1-t,1+t)^{\mathsf T}\). Their product is a quarter-turn, giving zero stiff limit. The weights automatically satisfy the two sum equations.

Define the exact tableau by the unique solution of the three remaining order equations for \((t,a,d)\) in the closed box of radius \(10^{-9}\) about \((2.432614512275,0.440137379646,0.232286772742)\). The rational interval replay verifies that the iteration \(\mathbf x\mapsto\mathbf x-J_0^{-1}\mathbf F(\mathbf x)\), with \(J_0\) the center Jacobian, has center displacement less than one hundredth of the radius and an induced infinity norm of its derivative less than \(1/100\) on the box. Thus it maps the box into itself and has a unique fixed point, an actual zero because \(J_0\) is invertible. The isolated zero of the rational polynomial system after clearing the nonvanishing denominator has real algebraic coordinates. The replay proves every weight positive, \(a_{21}=0\), \(a_{32}a_{43}\ne0\), and a nonzero order-five tall-tree residual. These certify exactly three layers and exact order four.

Run `node replay.js`. All bounds and sign decisions use exact rational interval arithmetic. The displayed decimal tableau is illustrative, not the certified witness. This packet is a proof and exact replay, not a Lean formalization.
