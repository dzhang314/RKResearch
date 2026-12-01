# True live-H, zero-mass profile, and D0 guards in the vertical one-pair fold

Use the original degree-six disjoint ten-old/ten-new fold under real ordinary order fourteen, with one physical late pair at a single repeated label $y$ and otherwise unique late sites. There are nine distinct numerical late labels and all ten individual late weights are live. Assume the [old exact pivot, $e_2\ne0$ and co-prime kernel guards](../dirk14-degree-six-live-d1-disjoint-complete-cap/README.md), and that true $G=D_1$ is nonzero and purely vertical on the pair. In this leaf assume **nonzero numerical pooled $H=D_2$**. We prove the actual grade/clock guards used by the rest of this architecture: $D_0=0$, all singleton $H/w$ live, and either live effective pair height for nonzero pair mass or two different actual $H/w$ heights for zero pair mass. No chronological claim after the immediate pair is made here.

## Literal grade and relation recovery

Write $\bar v$ for numerical sums of a weighted vector. The original [one-repeat rank proof](../dirk14-degree-six-one-repeat-pooled-d1-cap/README.md) gives $\dim W_8\le5$ and $\overline{D_0}=0$. Its proof is independent of the pooling of $D_1$. Thus $D_0$ is a scalar multiple of $G$ because the one physical vertical direction is the only pooling kernel. Since $H\in W_{11}$, the numerical cardinal form is $\bar H=Q_2/(B L')$ with $0\ne Q_2\in P_2$, where $L$ is the nine-site late hull. In particular at least seven numerical heights have nonzero pooled $H$. The four padded columns $H,XH,X^2H,X^3H$ are therefore independent numerically, and the separate actual vertical $G$ fills the fifth dimension:
\[
 W_8=\mathbb RG+H P_3.
\]
For $8\le m\le12$, use the actual clock inclusions to compare against $W_8$. If an element of $W_m$ has an $H$ coefficient of degree greater than $11-m$, pad until the first degree-four coefficient appears in $W_8$. It cannot be represented there by degree at most three at seven live numerical $H$ sites. Hence $W_m=\mathbb RG+H P_{11-m}$ for $8\le m\le11$, and $W_{12}=\mathbb RG$. The asserted lower spans come from the actual $G,H$ and their clock pads. This reasoning never divides by a pooled scalar weight.

In actual normalized reverse coordinates write $g=G/w$, $h=H/w$. Consequently the true $\mathcal A g$ and other low outputs have the required forms: $\mathcal A g\in\mathbb R g+\mathbb Rh$, $\mathcal A(X^j h)\in\mathbb R g+hP_{j+1}$ for $j=0,1,2$, and the scalar surpluses through degree five lie in the correct span, with $D_0,D_1$ vertical, $D_2=H$. Also $D_6,N^\top(X^3H)\in W_7=(BP_1)^\perp$ by the genuine shifted grades. These statements concern the actual physical outputs.

On the ten physical new rows consider true relations $p+hq+u g=0$ with $p\in P_6$, $q\in P_3$, $u\in\mathbb R$. The dimension is at least two, and projection to $p$ is injective: off the pair there are at least six different actual singleton sites with $h$ live, enough to kill a polynomial $q$ of degree three, then $g\ne0$ kills $u$. In the weighted $BP_2$ tests the mark numerator degree is at most $2+3+2=7$ and $G$ pools to zero. Applying the actual action and testing $BP_1$ also kills all lower marked ratios (numerator degree at most six) and the two true upper residuals just named. The degree-thirteen scalar rule gives exactly $\int BpP_2=\int BJpP_1=0$. Since that old kernel has dimension two, the actual projection is **all** of $\langle p_1,p_2\rangle$.

If any singleton had $h=0$, both marks would be zero there and both $p_1,p_2$ would vanish at its real clock. The assumed coprimality forbids this. At the pair, weighted pooling of the same true relations gives $\bar w_y p(y)+\bar H_y q(y)=0$. If $\bar w_y\ne0$, the same coprimality forces $\bar H_y\ne0$ and hence its effective height is live.

## The zero-mass pair must have different actual h profiles

The ten original columns $P_5+h P_2+\mathbb Rg$ are independent. Indeed a relation among these same columns is included in the preceding full relation space. Its nonzero $p$ would be a multiple of the unique monic degree-five $p_1$, since the other basis vector has degree six. The additional **input** weighted $BX^3$ test kills the marked numerator in degree at most $2+2+3=7$ and uses original scalar degree $5+5+3=13$. This contradicts $e_2=\int BX^3p_1\ne0$. Projection injectivity already excludes a nonzero relation with $p=0$.

Now if the actual pair mass is zero, its two weights are opposite and its true weighted $G$ values cancel. Its two normalized $g$ heights are therefore the **same**, not different. If the two actual $h$ heights were equal as well, the two rows of the original ten-column input matrix $P_5+hP_2+\mathbb Rg$ would be identical. This contradicts its proven rank ten. Thus the zero-mass physical pair necessarily has different actual $h$ profiles and nonzero pooled $H$ there. That conclusion is not merely a nonvanishing cardinal weight statement.

## True D0 is zero and the pair cannot be immediate

At an earliest exterior row before any pair copy has appeared, $D_0=D_1=0$ on that coordinate. Its self equals its clock by the scalar constant read, and the pure first power would then force clock zero. Its actual $h$ would also be zero, contradicting the singleton result. Thus the first actual row is at the pair, necessarily at a nonzero clock because the true first power gives zero $g$ at a first zero clock.

If $D_0=\eta G$ with $\eta\ne0$, then $G\in W_{13}$, and the true $\mathcal A g$ is proportional to $g$ by $W_{12}=\mathbb RG$. A first exterior row between the pair copies could not tap the only earlier nonzero $g$ value. Its sole scalar self would again have to have clock zero and $h=0$. Hence a nonzero $D_0$ would require the pair to be immediate at the start.

For any immediate pair, including $\eta=0$, both rows see only the numerical label $y$. Their true first moment gives
\[
                        (1-\eta y)g_i=y^2/2 .
\]
The coefficient cannot vanish because $y\ne0$. Both $g_i$ are equal, and both true $h_i=y^2(y+\eta g_i)-y^3/3$ are equal as well by the actual scalar quadratic read. If the pair total is live, the equal nonzero $g_i$ cannot have weighted sum zero. If pair total is zero, their equal $h_i$ contradict the proven original ten-column rank. Thus no immediate pair and no nonzero $D_0$ survives.

These are conditional consequences on the specified diffuse-$H$ branch. They do not require $\bar w_y\ne0$, and do not constrain $H$ purely vertical, more than one repeat, zero individual weights, or a different order architecture. Remaining return chronology with zero pair mass is a separate leaf.

## Replay

With Python:

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -

The finite checks record the true shifted degrees, actual relation/rank sizes and the immediate-row polynomial identity. The universal rank and causal arguments are written above.
