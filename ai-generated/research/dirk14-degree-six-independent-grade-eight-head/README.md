# A genuine independent grade-eight defect born at the sixth reverse row

This is an exact **six-row local reverse head** with true $D_0=D_1=0$, not an assembled real DIRK. It releases the scalar fifth power and the genuine twice-padded $H$ mark on one new independent direction, while keeping all literal scalar reads through degree four and both lower $H$ marks. No scalar weights, old-bank attachment for these rows, full order, or stage bound are asserted. The [changed old bank](../dirk14-degree-six-disjoint-origin-jacobi-old-root/README.md) addresses a separate necessary old rank condition, not any of the scalar binding here.

## Literal earlier rows and true scalar/mark interpolation

Use clocks $(0,1,2,3,3/2)$ and the actual rows from the [moving diffuse monogenic head](../dirk14-eight-old-diffuse-d2-moving-fourth/README.md):
\[
\begin{array}{c|rrrrr}
0&0&0&0&0&0\\
1&1/2&1/2&0&0&0\\
2&1/2&1&1/2&0&0\\
3&3/2&0&0&3/2&0\\
3/2&63/128&567/640&81/640&-3/640&0 .
\end{array}
\]
Their actual second-defect heights $h=\mathcal A X^2-X^3/3$ are
$(0,1/6,1/3,9/2,9/40)$. The rigorous replay evaluates all these literal rows, not scaled estimates of them. Adopt
\[
 T_3=3X/2,\quad T_4=(6X^2+12X-9)/5,\quad
 R_0=X/2,\quad R_1=X^2-2X+3/2 .
\]
The first five rows give the actual laws $\mathcal A p=Jp+hK(p)$ for $p\in P_4$, $K(p)=[X^2]p+T_3[X^3]p+T_4[X^4]p$, and $\mathcal A h=hR_0,\ \mathcal A(Xh)=hR_1$. Here $J$ is the zero-origin primitive. None of the old rows has access to the new donor.

## Actual sixth row from two original marks

At the sixth physical reverse row choose the distinct clock $v=4$ and its height $h_v$. For each old numerical site let $\ell_i$ be the degree-four cardinal polynomial on the five old clocks. With a candidate self $d$, the row taps
\[
           a_i=J\ell_i(v)+h_v K(\ell_i)(v)-d\ell_i(v),\qquad a_{\rm self}=d
\]
give the stipulated true scalar outputs through $P_4$ by exact interpolation. They leave one actual self freedom, rather than silently paying the next scalar power.

Let $L,W$ interpolate the earlier literal values of $h,Xh$ on those five sites, respectively. The two genuine marked equations at the new self are
\[
\begin{split}
  e_0+d\delta_0&=0,& e_0&=JL(v)+h_v(K(L)(v)-R_0(v)),& \delta_0&=h_v-L(v),\\
  e_1+d\delta_1&=0,& e_1&=JW(v)+h_v(K(W)(v)-R_1(v)),& \delta_1&=v h_v-W(v).
\end{split}
\]
The exact quadratic $e_1\delta_0-e_0\delta_1$ at $v=4$ admits
\[
                              h_v=133/15-3\sqrt{241}/5 .
\]
Choose the negative real branch shown. The actual denominator $\delta_0$ and ensuing self $d=-e_0/\delta_0$ are both nonzero. The original row and two original marked equations are checked in $\mathbb Q(\sqrt{241})$ using the literal physical stage inputs. In particular the condition for the second mark is not inferred from the existence of a formal resultant root alone.

## Actual independent high direction, not a stipulated defect

Use the original four live proper sites to calibrate cubic $T_5,R_2$ from the actual $D_5/h$ and $\mathcal A(X^2h)/h$ values. Define on all six literal rows
\[
              U=\mathcal A X^5-X^6/6-hT_5(X) .
\]
Then $U=0$ at the first five physical rows and **$U\ne0$ at the added row**. In particular $U\notin hP_3$: a cubic coefficient vanishing at all four earlier distinct live proper heights would be zero. This is a real extra direction absent from the earlier monogenic head. The actual twice-padded marked surplus $\mathcal A(X^2h)-h R_2(X)$ likewise first appears on this row, nonzero, and is exactly $\mu U$ for a live field coefficient $\mu$. Thus all $54$ true scalar and marked low reads are verified, with each of the two high outputs using the **same** earned independent grade-eight direction. Its normalized value at the genuine zero self origin is exactly zero.

A physical clock/row scale $a\ne0$ preserves these equalities, scaling $h$ by $a^3$, $U$ by $a^6$, and leaving $\mu$ unchanged. This grants a scalar shape control but is not a solved attachment. The intended full fold would still have to match the signed weights to all earned heights, realize $U$ as an actual element of the required annihilator, pay the relevant top-coefficient correction moments and all unbuilt causal rows/high tests. This leaf asserts only the six literal reverse rows and actual local grade separation.

## Replay

With Python and SymPy:

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -

The source reconstructs all six rows, checks the selected real algebraic height, compares all original low actions and confirms both nonzero new surpluses exactly. No fit or interval-only equality is used.
