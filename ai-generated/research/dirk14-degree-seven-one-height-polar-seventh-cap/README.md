# No feature-independent seventh after the one-height last-pseudo polar repeat

This exact real old-bank cap uses the first five rows of the
[one-height polar family](../dirk14-degree-seven-one-height-polar-quiet-six/README.md).
The sixth is a different physical row at the fifth numerical clock $v$,
with $h=0$ but a different actual $g$ than the fifth. It includes
the genuine sixth quiet example $g=0$, and arbitrary different
sixth marks are allowed in this obstruction. It does **not**
exclude other old decoder patterns, the old highest-rank alternatives,
or arbitrary real twenty-stage methods.

Write $s=e\sqrt5$, $k=(3+s)/2$, $z=kr$, $v=r+z$.
The five numerical sites $0,1,r,z,v$ are distinct and $r\ne0$.
The sole live numerical height label is $1$, with original
first height $H=1/6$ and original $g=0$ there.
By the actual first-five profiles the assumed ranks give
\[
 F_6=\langle h,g,cg\rangle,\qquad
 F_7=\langle h,g,cg,c^2 g\rangle .
\]
Three independent marked values already occur at $r,z,v$.
The inherited true scalar and marked law is therefore fixed,
not re-fit to a proposed extension:
\[
 Ap=Jp+h K_h(p)+gK_g(p)\quad(p\in P_5),\qquad
 Ah=h/2+g,\quad Ag=gR_0(c),\quad A(cg)=gR_1(c).
\]
Here $K_h$ has coefficients $(1,3/2,9/5,2)$ on degrees
two through five, and $K_g(p)$ has coefficients $B,T_4,T_5$
on degrees three through five with evaluation at the row
clock. The scalars and polynomials in this table come from
the earlier original outputs. Physical feature rows on $P_7+F_6$
must remain independent.

## Actual separated seventh row

Let $B_4=t(t-r)(t-z)(t-v)$, $C_5=(t-1)B_4$.
For a separated proposed clock $y$ the height is zero; write
$g$ for its new actual marked value. The cardinal input
$(t-y)B_4$ vanishes on all available physical donors except
at numerical $1$. Thus the original $Ah$ read requires
\[
 \ell g+n=0,\quad
 \ell=(1-r)(1-z)(1-v)(1-y)
          -H[K_g(tB_4)(y)-yK_g(B_4)(y)],\quad
 n=-H[J(tB_4)(y)-yJB_4(y)].
\]
All definitions are polynomial-cleared without dividing by $\ell$.

The true self tap $\omega$ satisfies
$\omega C_5(y)=JC_5(y)+gK_g(C_5)(y)$, by the literal
scalar hull. Let $L_g$ be the cubic interpolant of the
earlier $g$ values at $0,1,r,z$, and $P=(t-v)L_g$.
The physical input $(c-v)g$ matches $P$ on all earlier
rows, **including both** $v$ coordinates. At self their
difference is $(y-v)(g-L_g(y))$. Thus the actual centered
mark, cleared by $C_5(y)$, is a quadratic $a g^2+b g+c_0=0$
obtained by expanding
\[
 C_5(y)\{JP(y)+g[K_g(P)(y)-R_1(y)+vR_0(y)]\}
 +(y-v)(g-L_g(y))[JC_5(y)+gK_g(C_5)(y)] .
\]
It does not depend on the sixth copy’s actual mark.

The exact replay gives
\[
 \ell=\frac{2(2+s)r(r-1)}5(y-v)(y-v/2),\qquad
 n=y^3(y-v)^3/180,
\]
and, without dividing by either quadratic or affine pivots,
\[
 a n^2-b n\ell+c_0\ell^2
    =\frac{(2+s)r(1-r)}{360}
       y^4(y-1)(y-r)^2(y-z)^2(y-v)^6 .
\]
Every factor is live at a separated clock, $2+s\ne0$
in either real embedding, and the expression must vanish
whenever both original equations hold. This excludes
a separated seventh even at the affine degree-loss clock.

## Actual co-site seventh rows

Let $\phi=B_4/B_4(1)$, the scalar cardinal at the height
label among the original five numerical sites. At a repeat
of $0,r,z$ the height is zero and the pooled scalar $P_4$
action fixes the numerical $1$ tap. Its true $Ah=g$ equation
has coefficient $1-H K_g(\phi)(y)$ on the new mark.
Writing $\alpha=1/k$ and $\beta=1/(1+k)$, the exact identity
is
\[
 1-H K_g(\phi)(y)
      =-\frac{3sr}{25(r-\alpha)(r-\beta)}(y-v).
\]
This is nonzero at $0,r,z$ by original distinctness, so
the actual mark must equal the earlier value (which already
satisfies the same equation). It is then a duplicate full
feature row. At $v$ the two existing different $h=0$ marks
already span the entire two-dimensional scalar-and-mark
fibre of $P_7+F_6$, so no third $v$ row is independent.

At $1$ write the proposed height $H+\delta$ and new mark $g$.
The scalar $P_4$ solve determines all pooled entries. The
actual $Ah$ test gives
\[
 \delta\,\omega=\delta(1/2-HK_h(\phi))
                    +g(1-HK_g(\phi)(1)).
\]
The last coefficient is $3(1+s)r/[10(r-\alpha)]$, which
is live. If $\delta=0$, this forces $g=0$ and the full
feature row duplicates the original $1$.
Otherwise put $\kappa=g/\delta$. The scalar hull gives
$f_0+f_1\kappa=0$ with $f_0=K_h(C_5), f_1=K_g(C_5)(1)$.
The same centered mark uses $P$ above, evaluated at $1$,
with self difference $(1-v)g$. Subtract the earlier row's
zero comparison and use the displayed self tap to obtain
$a_1\kappa^2+b_1\kappa+c_1=0$.
The exact replay checks the undivided elimination
\[
 a_1 f_0^2-b_1 f_0 f_1+c_1 f_1^2
  =-\frac{9225s+20625}{10}\,r(r-\alpha)(r-1)^2(r-\beta)^5 .
\]
It is strictly nonzero: the rational-quadratic constant
is live, and $r-\alpha,r-\beta$ are nonzero by the original
guards $z\ne1$, $v\ne1$. This excludes the last potential
physical clock, without dividing by $f_1$.

## Replay

Uses ../dirk14-degree-seven-one-height-polar-quiet-six/replay.py to
recover the exact original five row outputs in both embeddings.

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -

Python and SymPy suffice, no native Lean or numerical root finding.
