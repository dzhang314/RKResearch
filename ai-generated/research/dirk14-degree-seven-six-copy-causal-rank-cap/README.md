# Six literal old copies force the degree-seven density rank to be five

This is a causal obstruction in the [degree-seven 11+9 fold](../dirk14-degree-seven-old-five-functional-gate/README.md) with six actual old evaluation copies, two true top-correction coefficients, and actual size-seven residual $Z_7=B_6P_1$. The five old functionals from that gate always have rank five. Therefore this frame has **at most four** independent grade-eight reverse marks at genuine order fourteen. It does not exclude the monogenic mark case, a five-copy old decoder with an additional non-evaluation stage, a changed degree, or general real width-twenty DIRK14.

## A rank loss gives an exact one-direction trace

Use six distinct literal old physical clocks and the reflected hull $B_6$; keep the old zero row, so $B_6(1)=I_6(1)=I_7(1)=0$. The $I_s$ are the degrees-at-most-five interpolants of the true old top corrections $\delta_{is}$. Put $R=I_7-B_6X^2/8$. The gate's first three densities are independent and span
\[
                \mathcal S=\{(B_6 q)' + g B_6:\ q\in P_1,\ g\in\mathbb R\}.
\]
If the five densities have rank at most four, then there are real $\alpha,\beta$, not both zero, with
\[
                    \alpha(XB_6+R')-\beta I_6'\in\mathcal S .
\]
Writing out $R$ gives some $q\in P_1$ and $g\in\mathbb R$ such that
\[
 \alpha I_7'-\beta I_6'
     =\big(B_6(q+\alpha X^2/8)\big)'+B_6(g-\alpha X).
\]
Integrate from $1$ and evaluate at the six actual old sites. The boundary constant and the $B_6$ term vanish, so the true combined correction there is the trace of $\int_1^X B_6(t)(g-\alpha t)\,dt$.

Let $B_c$ be the monic degree-six hull in the physical clock $c$. Because the degree is **even**, $B_6(1-c)=B_c(c)$. Substitution $X=1-c$ reverses the integral sign. Thus at each of the six measured old rows the literal correction trace is
\[
        \alpha\delta_{i7}-\beta\delta_{i6}=M(c_i),\qquad
        M=J_c\!\left(B_c(\alpha-g-\alpha c)\right).
\]
In particular $[c^8]M=-\alpha/8$. This sign and coefficient are essential; degree seven for the decoder alone would leave a degree-eight primitive.

## The actual last two old coordinates contradict the trace

Take the fifth and sixth evaluation copies in **physical chronological order**. The real space of old vectors supported on these two coordinates has dimension two. There is a nonzero such $v$ satisfying the single linear equation
\[
                  \alpha [c^6]D(v)+\beta[c^7]D(v)=0 .
\]
Therefore for some real $\lambda$ its actual two coefficients satisfy
\[
                  ([c^6]D(v),[c^7]D(v))=\lambda(-\beta,\alpha).
\]
This includes $\alpha=0$, $\beta=0$, and both coefficients zero; no division by either is used.

Put $P=D(v)$ and $F=J_cP+\lambda M$. By the coefficient trace just proved, at each of the six old copies $F(c_i)$ is the actual corrected physical output $(A_o v)_i$. The degree-eight coefficient of $J_cP$ is $\lambda\alpha/8$, so it exactly cancels the degree-eight coefficient of $\lambda M$. Hence $\deg F\le7$. At the first four physical copies, both
\[
                    F(c_i)=(A_o v)_i=0,\qquad
                    F'(c_i)=P(c_i)=v_i=0
\]
hold: the first by lower triangularity and the support of $v$, the second by the **literal** evaluation decoder and $B_c(c_i)=0$. The four sites are distinct, so their double roots force $F=0$. But the derivative at either of the last two copies still equals its actual $v_i$ since $B_c$ vanishes there. One of those coordinates is nonzero. This contradicts $F=0$.

Thus the last two densities are independent modulo $\mathcal S$, and the five-function rank is exactly five. The original [nine-coordinate intersection argument](../dirk14-degree-seven-old-five-functional-gate/README.md) would give rank at most four for a genuine five-dimensional $W_8$. It follows that $\dim W_8\le4$ on this stated real frame. Neither a numerical sign test nor a generic causal pivot is used.

## Replay

With Python and SymPy:

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -

The rational-plus-symbolic replay independently checks the even-degree reflection sign, the $-\alpha/8$ primitive coefficient, its exact cancellation, and the derivative evaluation at each site. The general proof uses arbitrary literal causal old coordinates rather than the replay's illustrative numerical site choices.
