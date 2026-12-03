# Real DIRK14: no literal raw12 formal repeat after the zero-diagonal, zero-y-tap fifth

**Scope.** Original real ordinary lower triangular 19-stage RK of order 14, full \(E_{11}\), true \(M_6(2,2)\), live numerical \(q,bw\), twelve actual heads, escaping fourth, the unique proper formal \(a\) headed, and genuine shared proper headed \(d,e\) carrier \(\theta\ne0,1,a\) with four distinct amplitudes. The weighted retained inverse carrier is raw16; the [consecutive-fifth theorem](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-consecutive-fifth/README.md) gives raw13 the new exterior fifth. Assume additionally the literal \(A_{13,13}=A_{15,13}=0\) in original forward numbering. Then the next physical raw12 cannot repeat the actual formal clock already seen at one of raws \(17,15,14,13\). This is not an exclusion of a new sixth, any later repeat, any other fifth diagonal, or a width bound.

## 1. Literal fourth and fifth input data

Keep the actual inverse labels \(1,x,y,u,v\) from the [fifth equations](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-consecutive-fifth-equations/README.md). Only earlier inverse pivot18 is compensated. The normalized fourth diagonal is \(\delta\ne0\) and \(\omega=\delta/(u-y-\delta)\) is guarded, as is \(1+\omega\). The only first-five carrier is actual x at raw16, with its genuine \(U_x\ne0\). Use \(p_3,p_4,p_5,L=Ip_3,\alpha=\phi-y,\mu\) as in that packet. The true third commutator at the zero-diagonal, zero-y-tap fifth gives \(v=u+\omega(u-y)\), \(S_4(v)=(u-y)S_3(v)\). Therefore
\[
 H=u-y-\alpha(v)\ne0,\qquad S=S_3(v)=\mu v p_4(v)/H,\qquad
 N=\omega p_4(u)-L(u)\ne0 .
\]
The actual fourth commutator at \(v\), with \(v-u-\delta=\delta\omega\), yields \((1+\omega)NS+u(u-x)(v-1)(v-y)(S-L(v))=0\). In particular the true normalized exterior ratios, in the order \(1,y,u,v\), are
\[
 B_1=-L(1),\quad B_y=-L(y),\quad B_u=N,\quad
 B_v=-\frac{(1+\omega) N S}{u(u-x)(v-1)(v-y)} .
\]
These \(B_s=\ell R_s/\beta_s\) are all nonzero, including at the first formal row. None is an individual ordinary-weight sign. Equivalently we have the necessary prior equation
\[
 {\cal F}=\frac{(1+\omega)\mu N(v-x)}{u(u-x)}
              +\mu(v-1)(v-x)(v-y)-H\,L(v)/v^2=0 .
 \tag{1}
\]
It does not use the raw12 hypothesis.

## 2. One true sixth primitive and a second degree-four matching functional

Let \(A=(1-a)/(1-c_{17})\) be the repeated formal normalized label. It is one of \(1,y,u,v\), not \(x\); do not confuse this scalar with the RK matrix. By the [retained-root trace theorem](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-retained-root-tail/README.md) the actual two \(A\)-rows are weighted, off the carrier, and have unequal \(R/\beta\). Choose a functional \(\Lambda\) supported on these physical rows with \(\Lambda\beta=1,\ \Lambda R=0\). It kills clock-polynomial multiples of \(R\) and the localized \(U\). For \(p_6=(X-v)p_5\), the actual scalar inputs are zero on the whole prefix including the repeated row. The [true degree-six band](../dirk14-m6-two-two-live-bw-twelve-head-headed-five-exterior-reads/README.md) therefore gives
\[
                             Ip_6(A)=0 .
 \tag{2}
\]
There is no assumed degree-seven extension of this scalar test.

Let \(r_1,r_2,r_3\) denote the other three earlier **exterior** clocks, distinct from \(A\) and nonzero. For any polynomial \(Q_2\) of degree at most two, the actual anchored input \(\beta X(X-A)Q_2(X)\) matches \(R(X-A)Q_1(X)+cU\) on this entire prefix whenever the three values
\[
                     \frac{r_i Q_2(r_i)}{R_{r_i}/\beta_{r_i}}
\]
are evaluations of an affine \(Q_1\). The \(U\) correction is freely chosen at the single earlier actual carrier \(x\) because its \(U_x\ne0\); that row does **not** enter the three exterior interpolation values. At the two true formal raws both inputs vanish, and at the literal terminal both vanish because its \(R,U\) are zero. There is no interposed pure carrier or zero-head unit before this immediate raw12, so the equality is literal everywhere it is used.

The matching condition is the kernel of one nonzero linear functional on \(\mathcal P_2\): its Lagrange coefficient at \(r_i\) is \(r_i/[(R_{r_i}/\beta_{r_i})\prod_{j\ne i}(r_i-r_j)]\). Advancing the matched input by the actual \(T\), using \(T(R\mathcal P_2+\mathbb R U)\subset R\mathcal P_3+\mathbb R U\), makes its \(\Lambda\) read zero. The genuine degree-four scalar error then says \(I[X(X-A)Q_2](A)=0\). Thus this primitive functional is proportional to the matching functional (by containment of their kernels). Evaluate their three Lagrange-coordinate ratios and cancel the common \(-A^3\) and \(\ell^{-1}\). For each \(i\) define
\[
       C_i=\frac{B_{r_i}}{r_i}
            \left(\frac{A^2}{20}
                -\frac{(r_j+r_k)A}{12}
                +\frac{r_j r_k}{6}\right),
              \qquad \{i,j,k\}=\{1,2,3\}.
\]
We obtain the two additional necessary equations
\[
                             C_1-C_2=C_1-C_3=0 .
 \tag{3}
\]
These are actual matching equations, not two evaluations of the single primitive in (2). The calculation divides only by nonzero original clocks/ratios and uses no positivity of a repeated weight.

## 3. Exact projection for all four placements

Substitute the true rational \(u=(y+(1+\omega)(\phi(0)-y))/(1-(1+\omega)(\phi'+\mu/\omega))\) and \(v=u+\omega(u-y)\). The slope and every denominator used above are guarded. The exact numerator of (1) after removing \(\omega^2 x^2(x+1)\) has bidegree \((14,8)\). For each polynomial numerator of (2), (3), strip factors only by iterated gcd with the product of the following known nonzero numerators: the basic \(x,x-1,x+1,x-2,2x-1,\omega,\omega+1,q_2,d_*\); all pairwise gaps of \(0,1,x,y,u,v\); and \(N,B_v,H\) and the genuine fourth-clock slope. Here \(d_*=5x^2-14x+5\ne0\) because the actual third is exterior. Removing any multiplicity of these factors is safe at the original candidate, not merely after reduction.

The three padded \(\omega\)-resultants of the stripped numerators against the polynomial of (1) then have the following exact degrees. The column of gcd exponents is in the order \(x,x+1,x-2,2x-1,x^2-x+1,q_2,x^2-3x+1\).
\[
\begin{array}{c|c|c}
 A&\text{degrees of the three norms}&\text{common gcd exponents}\\ \hline
 1&(158,191,379)&(2,11,9,9,6,26,2)\\
 y&(134,175,363)&(0,0,9,9,6,12,2)\\
 u&(205,120,393)&(0,0,8,8,7,18,2)\\
 v&(246,134,219)&(0,0,9,9,7,20,4)
\end{array}
\]
A common finite \(\omega\) forces all these norms to vanish even at specialized degree drops. By the actual guards and real \(x^2-x+1>0\), only \(x^2-3x+1\) can remain. In the original characteristic-zero quotient by that quadratic, the four actual \(\omega\)-polynomials (1)–(3) have joint gcd 1 in **each** placement. This excludes the possible formal repeat, including all leading-degree drops. No unrestricted claim is made.

## Replay

The exact standard mode builds expanded primitive coefficients and uses FLINT for the padded resultants. The exact independent direct mode constructs rooted scalar primitives by polynomial multiplication/integration, builds the matching values by integrating the three anchored quadratic tests directly, and uses the Python integer-ring signed-subresultant backend. No actual real coefficient is reduced modulo a prime.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
env -u PYTHONPATH bash replay.sh direct | diff -u replay.txt -
~~~
