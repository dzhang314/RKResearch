# Why the low and top reads imply order twelve

This argument is over any commutative ring inverting 12!. All powers of a vector below are componentwise. The notation $Jf$ and $J^*f$ means the respective polynomial integrals from 0 to $X$ and from $X$ to 1; in the small degrees used here, all denominators are units.

## Old data and the cross block

Write $A_{\mathrm o}$ for the old nine-row matrix and $D$ for its decoder into polynomials of degree at most five. For a rooted tree $t$ of size $n$, put $\alpha_t=n/t!$ when $n\le12$. For every tree of size at most six the old decoder satisfies

$$
 D\mathbf{\Phi}_t(A_{\mathrm o})=\alpha_t X^{n-1}.
$$

At the old origin, evaluation after $D$ is the first coordinate and its stage row is zero. The three integrated whole-copy rows, with their actual evaluations, are those of the [Boole old bank](../dirk12-eighteen-factorial-boole/README.md). These are exact rational identities over the factorial localization: the original builder checks the actual 85 rooted-tree vectors through size seven and the literal copy/evaluation rows. The size-seven residual polynomials span, and in particular belong to, the band

$$
 \mathcal B=X(X-1/3)(X-1/2)(X-2/3)\,P_{\le2}.
$$

The high-to-high forward block is $L$, with transpose $K$ in reverse order; pairings can be taken with both indices in either order. For a polynomial $f$ write $\operatorname{ev}f$ for its evaluations at the high clocks. The old-to-high cross block is

$$
 E=(\operatorname{ev}J-L\operatorname{ev})D .
$$

Only the old origin and the high rows are scored. The scalar quadrature at their clocks has degree at least eleven.

The first three forward high rows are the copies. For each of them, the displayed cross block and the old decoder evaluation identities express the difference from its matching old row as a linear combination of differences of the first three copy coordinates (only the current and earlier copies occur). The one-vertex weight vectors agree there. Induction on tree size then makes each pair of copy coordinates agree on every Butcher weight vector, even when a row includes its own diagonal. Redirecting the three columns to the old rows and adding their output weights therefore preserves all rooted conditions. The target columns are earlier physical rows, so the folded tableau remains lower triangular.

## A tree only has one potentially large child

For each $t$, let $\mathbf r_t$ be the high Butcher weight vector minus the nominal vector $\alpha_t\operatorname{ev}X^{n-1}$, and let

$$
 f_t=D\mathbf{\Phi}_t(A_{\mathrm o})-\alpha_t X^{n-1}.
$$

All $f_t$ have $f_t(0)=0$ and degree at most $n-1$. For sizes up to six, $f_t=0$. For size seven, $f_t\in\mathcal B$.

For any small child, induction and the cross-block formula give its exact integrated high read $\operatorname{ev}(X^n/t!)$. Thus $\mathbf r_t=0$ for sizes through seven. For a general parent of size at most twelve, at most one child can have size at least seven. All other children contribute a scalar multiple of a monomial, with total degree equal to the sum of their sizes. If the unique large child is $t$, the parent residual is therefore a scalar multiple of

$$
 X^k\odot\bigl(\operatorname{ev}J f_t-L\operatorname{ev}f_t+L\mathbf r_t\bigr),
$$

where $k$ is that sum. This follows directly from the exact cross-block formula; it does not presume that $f_t$ has degree at most five.

Expand along the unique large-child path. In the output, each residual term reduces to a pairing

$$
 \langle\mathbf v,\operatorname{ev}J f_t\rangle
   -\langle K\mathbf v,\operatorname{ev}f_t\rangle.
$$

Here $7\le n=|t|\le11$. The observer $\mathbf v$ is obtained from the high weight vector $\mathbf w$ by a word in $K$ and multiplication by powers of $X$. Count one for each $K$ and the exponent for each multiplication. The word cost $d$ satisfies $d+n\le11$: each larger child step consumes its parent vertex and the vertices of its small siblings, and the current integrated read still consumes a vertex.

## Every such observer pairing vanishes

Set $Y=1-X$ and $\mathbf W_j=\mathbf w\odot\mathbf y^{\odot j}$. The literal low equations are

$$
\begin{aligned}
 K\mathbf W_0&=\mathbf W_1,& K\mathbf W_1&=\mathbf W_2/2,\\
 K\mathbf W_2&=\mathbf W_3/3+\mathbf G,&
 K\mathbf W_3&=\mathbf W_4/4+(3/2)Y\mathbf G,\\
 K\mathbf G&=Y\mathbf G/2.
\end{aligned}
$$

The moments of $\mathbf G$ against $X^1,\ldots,X^8$ vanish. The two top reads are, for all $f\in\mathcal B$,

$$
 \langle K\mathbf W_4-\mathbf W_5/5,\operatorname{ev}f\rangle=0,
 \qquad
 \langle K(X\mathbf G),\operatorname{ev}f\rangle=0.
$$

A word of cost $d\le4$ has the form $\mathbf w\,p(X)+q(X)\mathbf G$ with $\deg p\le d$ and $\deg q\le d-3$ (the latter term is zero when $d<3$). Induct on the word: multiplication raises the allowed polynomial degree, and $K$ replaces $Y^j$ by $Y^{j+1}/(j+1)$, with the specified defect for $j=2,3$. Any preexisting $\mathbf G$ term to which $K$ is applied has cost at most three, hence a constant coefficient, so $K\mathbf G=Y\mathbf G/2$ is sufficient.

For the nominal term $\mathbf w p$, integration by parts gives

$$
 I(pJf_t)=I((J^*p)f_t).
$$

This is an identity of polynomial integrals. Both products have degree at most $d+n\le11$ and vanish at zero, so scalar quadrature pays the equality on the high sites alone. The difference between $K(\mathbf w p)$ and $\mathbf w J^*p$ pairs to zero with $f_t$: for the contributions in $Y^2,Y^3$, the paired polynomial against $\mathbf G$ has zero constant and degree at most eight. For $Y^4$ only $n=7$ is possible, and the first top read applies.

For $q\mathbf G$, the first pairing has polynomial $qJ f_t$ of degree at most $d-3+n\le8$ with zero constant, so it vanishes. The second pairing uses $K\mathbf G=Y\mathbf G/2$ for the constant part, again with degree at most eight and zero constant. For the linear part only $d=4,n=7$ is possible, and the second top read applies. This proves all high residual contributions vanish.

Finally the nominal output integrates $\alpha_t X^{n-1}$, giving $1/t!$. The actual origin weight is already its nominal contribution. Thus the raw and folded tableaux have order at least twelve. For the lifts, their actual next-order bush defects reduce to the verified nonzero defects in the respective prime fields, so the order is exactly twelve.
