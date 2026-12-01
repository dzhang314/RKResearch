# The actual five-functional old gate for a degree-seven 11+9 fold

This is a necessary rank condition for a proposed real ordinary order-fourteen fold with eleven old rows and nine new ones. It uses a degree-seven old decoder and two genuine top-coefficient corrections. It is **not** an existence result for the old or new rows, an upper bound, or a claim that the five-functional rank condition alone suffices.

## Literal hypotheses and a true size-seven residual

Let $D$ send old vectors to polynomials of degree at most seven in the physical clock $c$. It reproduces $1,c,\ldots,c^7$ and is exact on the original old rooted stage profiles through size six. Put $f_s(v)=[c^s]D(v_{\rm old})$ for $s=6,7$. There are **six distinct literal old evaluation copies**, at which $D(v_{\rm old})(c_i)=v_i$ for every old vector and the actual $A_o$ row reads
\[
                 (A_o v)_i=J_cD(v)(c_i)+\delta_{i6} f_6(v)+\delta_{i7} f_7(v).
\]
The old physical origin is a literal zero row, so both its true corrections vanish by applying this identity to $c^6$ and $c^7$. Only five copies may carry old output weight; retain the sixth in the old decoder but at zero output weight. The nine real new numerical clocks are distinct and disjoint from the six copies, with all nine individual output weights nonzero.

Write $Z(v)=v_{\rm new}-D(v_{\rm old})(c_{\rm new})$ and prescribe the actual new rows by
\[
                 (A v)_{\rm new}=J_c D(v_{\rm old})+N Z(v)+k_6 f_6(v)+k_7 f_7(v),
\]
where $N$ is lower triangular in the new physical order. Let $Z_m$ be the span of actual residuals through rooted size $m$ and $W_m=Z_m^\perp$. In reflected coordinates $X=1-c$, let $B_6$ be the monic degree-six hull of *all six* old copies. Assume the actual $Z_7$ is the two-dimensional space
\[
                          E=B_6 P_1
\]
evaluated at the nine new sites. One route to this exact equality is an original old deviation rank five through size seven, with the three-dimensional through-size-six deviation space exactly the kernel of $D$. The quotient then has dimension two; its polynomial image vanishes at all six literal evaluation copies, so it is $B_6P_1$. This old rank and the actual rows are separate requirements.

All six old evaluation copies and the nine new sites are scalar on all actual stage profiles through size seven: every child has size at most six, which is paid by the decoder and has both top coefficients zero. Therefore for an actual size-seven vector with $Z(v)=e\in E$,
\[
                           f_7(v)=[X^7]e .
\]
The ordinary scalar contribution has degree at most six, and reflection reverses the sign of the old degree-seven coefficient; subtracting the decoder reverses it back.

## The corrected unary remainder

Let $I_s\in P_5$ interpolate $\delta_{is}$ at the six old sites in reflected $X$, for $s=6,7$. Let
\[
            R=I_7-\tfrac18 B_6 X^2,\qquad
            \gamma_6=k_6-I_6,\qquad \gamma'_7=k_7-R
\]
at the new sites. The difference of the true old-decoder primitive and the decoder applied to an old $A_o$ output is a polynomial of degree at most eight. After adding $I_6 f_6+I_7 f_7$, it vanishes at all six literal old evaluation copies. Its degree-eight coefficient is $f_7/8$, since the reflected scalar primitive is $\int_X^1 D(v)(t)\,dt$ and the reflected decoder's leading coefficient is $-f_7$. It follows exactly that
\[
        Z(A v)-N Z(v)\ \in\ E+\gamma_6 f_6(v)+\gamma'_7 f_7(v).
\]
Applying this to the genuine $c^6$ bush, where $Z=0,f_6=1,f_7=0$, gives the true $\gamma_6\in Z_8$. Applying it to the true size-seven residuals gives
\[
              Ne+\gamma'_7[X^7]e\in Z_8\qquad(e\in E).
\]
This is an auxiliary rank-one adjustment of the action on $E$, not a new claim of lower triangularity. There is **no** assumption that $\gamma'_7\in Z_8$ on its own or that a larger polynomial bank lies in $Z_8$.

## Both true degree-fourteen slack terms cancel

Assume actual ordinary order fourteen. Write $w$ for the true nine new weights, $b$ for all fourteen measured scalar weights (the unweighted old copy is not counted), and
\[
D_j=N^\top(wX^j)-w X^{j+1}/(j+1),\quad
\Delta_{j,s}=\sum_{\rm all} b_i X_i^j\delta^*_{is},\quad
\tau=\sum_{\rm all}b_i X_i^{14}-1/15 .
\]
The true extended correction $\delta^*_{is}$ is the prescribed old $\delta_{is}$ or new $k_{is}$. The ordinary signed rule exactly integrates degrees through thirteen. Its degree-fourteen excess is the fixed $\tau=-\int\Omega$ for the monic fourteen-site scalar hull $\Omega$; no independent highest mass is assumed.

For a true child $v$ of size at most $13-j$, the original padded unary rooted test compares the output $\sum bX^j Av$ with $\sum bX^{j+1}v/(j+1)$. The scalar polynomial pieces cancel by integration by parts, with degree at most $j+8$. At $j=6$ only the degree-fourteen leading term can differ. Its coefficient in that **combined** scalar polynomial is $(1/8+1/7) f_7(v)$: both reflected leading terms carry the same sign from $[X^7]D(v)=-f_7(v)$. The actual tests with $c^6,c^7$ therefore imply
\[
 \Delta_{j,6}=0\ (0\le j\le6),\qquad
 \Delta_{j,7}=0\ (0\le j\le5).
\]
With these identities the same true tests on size-seven \(v\) yield
\[
   D_j^\top e=0\ (j\le5),\qquad
   D_6^\top e=-(\Delta_{6,7}+15\tau/56)[X^7]e\quad(e\in E).
\]

Let a real $p\in P_6$ have its actual weighted new vector $w p$ in $W_8$. Since $E\subset Z_8$ and $e$ vanishes at all old copies, original scalar degree $6+7$ gives $\int pe=0$. Also $\gamma_6\in Z_8$ and the true $\Delta_{j,6}=0$ give $\int I_6 p=0$ (degree at most eleven).

For the other two tests, write $\ell=[X^6]p$ and $t=[X^7]e$. Pair $wp$ with $Ne+\gamma'_7t\in Z_8$. The actual $N$ term by the scalar primitive and the displayed $D_j$ satisfies
\[
 \langle wp,Ne\rangle
 =\int (Jp)e+\ell t(\tau/7-\Delta_{6,7}-15\tau/56)
 =\int(Jp)e-\ell t(\Delta_{6,7}+\tau/8).
\]
The old contribution drops out by $e=0$, and $\tau \ell t/7$ is the genuine scalar leading term of $(Jp)e$. For the marker term, $R$ equals the old $\delta_{i7}$ on every old output site because $B_6$ vanishes there; its degree-eight coefficient is $-1/8$. Thus
\[
 \langle wp,\gamma'_7\rangle
       =\ell\Delta_{6,7}-\sum_{\rm all} b\,p R
       =\ell(\Delta_{6,7}+\tau/8)-\int p R.
\]
Both slacks cancel in the sum, with the exact old-only result
\[
             \int(Jp)e=[X^7]e\int p R \qquad(e\in E).
\]

## Rank statement and inexpensive polynomial form

With all nine individual weights live and their numerical clocks distinct, the weighted evaluations of $P_6$ inject into the nine **physical** coordinates and have dimension seven. Thus if $\dim W_8\ge5$, the actual intersection contains at least three independent polynomials. The five linear functionals on $P_6$ given by
\[
        \int B_6 p,\quad \int X B_6 p,\quad \int B_6 Jp,\quad
        \int X B_6 Jp-\int p R,\quad \int I_6 p
\]
must have rank at most four. Neither injectivity nor dimension is taken on pooled or zero-weight coordinates.

For $F=Jp\in X P_6$, integration by parts gives these exact five densities:
\[
        -B'_6,\qquad -(X B_6)',\qquad B_6,\qquad
           X B_6+R',\qquad -I'_6 .
\]
Boundary terms at zero vanish by $F(0)=0$; at one they vanish by the literal old origin, so $B_6(1)=I_6(1)=I_7(1)=0$. The fourth density really has degree at most six: the leading degree-seven terms $X B_6$ and $-(B_6 X^2)'/8$ cancel. All five are in $P_6$ and rank can be computed just as their polynomial coefficient rank, since the real pairing $P_6$ with $X P_6$ is nondegenerate by $\int X R_0^2>0$ for nonzero real $R_0$. The first three densities are independent: any linear relation reduces to a scalar multiple of $B_6$ plus a linear polynomial times $B'_6$; evaluate at the six simple old roots. Therefore the last two densities must span at most one direction **modulo the first three**. This is a guarded algebraic target for the actual old top corrections, not a declaration that those corrections can realize it causally.

## Replay

With Python and SymPy:

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -

The exact rational cross-check verifies the density/functional equality, degree cancellation, and elimination of both scalar slack terms. The proof uses the real literal-fold hypotheses, not this fixture as a tableau.
