# A live origin among the first three also forces a fifth collision

Use the actual distinct-row scalar/marked low flag from the
[regular fifth obstruction](../dirk14-degree-six-reversible-quadratic-regular-fifth-cap/README.md). Suppose the first three physical reverse clocks include zero, all heights through a proposed fourth are live, and $k\ne0$ in the true first-mark quotient $JV+VF=kW$. Here $V$ is their quadratic height interpolant, $W$ their monic cubic hull, and $F=T(V)-R_0$ is affine. This proves there is no separated fifth, covering both the polar and the nonpolar slope. It does not assume a scalar attachment or a sign of any coefficient. The $k=0$ chart, repeats, and a zero-height origin are outside this result.

At the actual origin among the first three, $V(0)\ne0$ and $W(0)=JV(0)=0$, so the **original** first constant equation forces $F(0)=0$. In particular the proper-first-three normalization $F(0)=1$ cannot be used. Normalize only by the nonzero height leading coefficient, making $V=a+bX+X^2$, $F=fX$, $k=f+1/3$. The leading coefficient of the original first quotient gives this legitimate height scale, and the live origin gives $a\ne0$. The actual $V$ is a unit modulo $W$, so $D=16a-3b^2\ne0$: otherwise $-4a/b$ is an original common root of $V,JV$ and hence $V,W$.

## A genuine fourth has the same forced proper label

Let $U,R$ be the actual scalar quotient $JW+VU=WR$. It agrees with $U=-JW/V\bmod W$ because all three actual $V$ values are live. Put $C=8a-b^2$. The exact calculation gives
\[
                      FR-kU=(f-1)X(CX+2ab)/(4D).
\]
The original two-mark square of the fourth-contact proof applies unchanged here because it used only the actual degree-three scalar/marked quotients, not a nonzero constant of $W$. In particular any fourth distinct clock $w$ has $w\ne0$ (origin is already used), and must have $F(w)\ne0$ and $\theta=-k/F(w)$, where its fourth height is $V_4(w)$ for $V_4=V+\theta W$.

If $f\ne1$, the displayed $FR-kU$ must vanish at $w$. If $f=1$ the polynomial vanishes identically, but the **original** centered second mark is still $M+\theta B_\star=0$ there. In the notation of the [proper polar proof](../dirk14-degree-six-reversible-quadratic-polar-fifth-cap/README.md), $b_0=-J^2V$, $B_\star=-b_0/V\bmod W$, $b_0+VB_\star=WM$. Independent direct substitution with $F=X$ gives
\[
                            F M-k B_\star=X(C X+2ab)/(3D).
\]
This is the new original equation, without dividing by $1-f$. Thus either slope requires $Cw+2ab=0$. If $C=0$, then $a,b$ are nonzero and this is impossible. If $b=0$, no nonzero $w$ survives either. Hence $C,b$ are live, $w=-2ab/C$, and $F(w)=fw\ne0$ gives $f\ne0$. Its actual fourth height is
\[
                       V_4(w)=-2a(6a-b^2)D/(3f C^2).
\]
Since this height is live, $6a-b^2\ne0$ as well. No generic denominator is added without an original-row reason.

## Original fifth inputs and the exact collision

At a distinct prospective fifth $x$, the genuine centered marks $(X-x)g$ and $(X-x)(X-w)g$ are represented on its actual donors by $(X-x)H_1,(X-x)H_2$ with $H_1=V_4,H_2=(X-w)V$. Their degrees are at most four; the factors kill the actual self in both and the fourth height in the second. Write $A_i=-J^2 H_i$ and let the true affine equations in the fifth height $h$ be $A_i(x)+h B_i(x)=0$ as before. The true $B_i$ have degree at most three and are uniquely calibrated by $B_i=-A_i/V_4\bmod W_4$, $W_4=(X-w)W$, using the four live prior donor values. In particular $B_i(0)=0$ independently because the original $A_i(0)=0$ and the old origin height is live.

Direct exact polynomial arithmetic gives
\[
 A_1 B_2-A_2 B_1=
 -\frac{C^3(3f+1)}{480abf(6a-b^2)D}\,X^2W_4(X-w)^2.
\]
Here $3f+1$ is live by $k\ne0$, and all other factors in the coefficient are the actual guards just proved. The rational-function identity specializes because the two modular inverses are on the genuine live donor sets; no auxiliary Euclidean pivot is assumed. In the polar case an independent direct replay checks this same identity at $f=1$. A distinct fifth cannot be at zero or $w$ (already actual labels), nor at any other zero of $W_4$. Therefore its true two linear equations are inconsistent regardless of its claimed height. This is the early-origin $k\ne0$ causal cap only.

## Replay

With Python and SymPy:

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -

The source computes all quotients over $\mathbb Q(a,b,f)[X]$ and recomputes the origin-polar branch directly over $\mathbb Q(a,b)[X]$ using the original second mark, not a limiting near-polar value.
