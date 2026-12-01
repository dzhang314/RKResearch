# The undivided polar fourth also cannot gain a fifth clock

This extends the [proper-first-three regular obstruction](../dirk14-degree-six-reversible-quadratic-regular-fifth-cap/README.md) to the singular slope and eliminated-degree cases with $k\ne0$. Keep its literal degree-four scalar law, actual three marks, distinct physical reverse chronology, and live true marked heights. In particular the first three actual clocks are nonzero. This does not cover any $k=0$ monomial head, earlier origin, zero marked height, repeats, or an unconditioned width-twenty statement.

Write $V,W,F,U,R,k$ for the same actual interpolant, cubic hull, and scalar/mark quotients. The exact constants $V(0)F(0)=kW(0)$ make both constants live. Normalize clock and height as before to $F=1+fX$, $V=a+bX+X^2$. Put $C=8a-b^2$, $D=16a-3b^2$. The true $V$ remains a unit modulo $W$. As in the previous proof this gives $D\ne0$: at $D=0$ the point $-4a/b$ would be a common $V,JV$ zero, hence a $W,V$ zero.

## Degree loss in the nonpolar slope branch

If $f\ne1$, then the earlier exact formula
\[
                   E=FR-kU=(f-1)X(C X+2ab)/(4D)
\]
is written without dividing by $C$. If $C=0$, the true tested polynomial is nonzero linear: $a\ne0$ gives $b\ne0$ as well. Its only root is zero, whose required fourth height is zero from the true first constant quotient. Thus this degree loss cannot even reach a live fourth. If $C\ne0$ and a live separated fourth exists, it is exactly the previous regular case. The branch where $E$ has a double zero at origin also has no live fourth.

## Original second mark in the polar slope branch

Suppose $f=1$, so $1-[X]F=0$. The true integrated quotients give $F^2=kU$ and $R=F$ **without division by the vanishing slope**. At a separated candidate $w$ the first original mark then reduces to $(k+\theta F(w))^2/k=0$, where $\theta=(h-V(w))/W(w)$. Thus $F(w)\ne0$ and $\theta=-k/F(w)$. The second original mark, in the same centered form, still requires $M(w)+\theta B_\star(w)=0$. It cannot be replaced by the vanished $(1-[X]F)$ multiple.

The actual ratio $B_\star$ is the quadratic uniquely determined by $b_0+V B_\star=WM$, $b_0=-J^2V$: it is $-b_0/V$ modulo $W$ by the original older marks. Exact rational-function arithmetic on these original quantities gives
\[
                 F M-k B_\star =
                     X(C X+2ab)/(3D).
\]
This is the genuine second gate at the proposed fourth. It excludes $C=0$ because then zero would be the only root; it also excludes any other zero-clock fourth with live height. Indeed $h=V(w)-kW(w)/F(w)$ and the first constant identity yield $h=0$ at $w=0$. Thus a genuine live fourth must have $C,b\ne0$ and the same finite $w=-2ab/C$.

## Exact fifth specialization and its original zero-clock equations

With $F_d=2ab-C$, the actual guard $F(w)\ne0$ gives $F_d\ne0$. The true nonzero fourth height is
\[
 V_4(w)=-4a^2b(6a-b^2)D/(3C^2F_d),
\]
so $6a-b^2\ne0$ as well. The two centered **actual fifth inputs** of the previous packet still use $(X-x)V_4$ and $(X-x)(X-w)V$ on all eligible physical donors. Their affine determinant identity has no $f-1$ denominator. Its direct polar replay gives
\[
 A_1B_2-A_2B_1 =
 -\frac{C^3}{60(6a-b^2)D F_d}\,X^2 W_4 (X-w)^2 .
\]
All displayed divisors have just been guarded. Therefore no nonzero separated fifth survives. A fifth at zero has $A_1=A_2=0$ by two primitive integrations, so live height would require $B_1(0)=B_2(0)=0$. The exact polar $B_2(0)$ vanishes only if $11a=2b^2$, and then the original numerator factor $52a-9b^2$ of $B_1(0)$ equals $5b^2/11\ne0$. This again uses the actual original equation at zero, not its product by the eliminated factor.

Thus for all **nonzero** $k$ in the stated proper-first-three, distinct and live low flag, either there is no live fourth or there is no separated fifth. The zero-height exception and other chronologies remain separate.

## Replay

With Python and SymPy:

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -

The independent exact symbolic replay recomputes the undivided original second mark for $f=1$ and directly verifies the polar fifth factor and original zero coefficients in $\mathbb Q(a,b)[X]$.
