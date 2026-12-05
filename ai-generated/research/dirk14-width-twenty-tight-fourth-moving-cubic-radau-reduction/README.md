# The remaining tight singleton moving cubic must have a singular third ghost and repeated explicit first exterior

**Necessary conditions for the original real DIRK14 width-20 chart.** In the [tight nonterminal singleton moving-cubic chart](../dirk14-width-twenty-tight-one-clock-moving-cubic-singleton/README.md), use the normalization and actual chronological ghosts from the [third-row reduction](../dirk14-width-twenty-tight-third-moving-cubic-ghost-exterior-reduction/README.md). The normalized first three cubic ghost clocks are \(1,r,c\). Then, regardless of the placement of the fourth cubic ghost,

\[
              5r^2-22r+5=0,\qquad c=\frac54(1+r).
\]

The actual first exterior row has normalized clock \(c\) and zero diagonal. Moreover, if the fourth cubic ghost precedes the first exterior, its normalized clock is \((27-5r)/12\).

These conditions do not exclude the remaining singular repeated-clock chart, and no unrestricted stage minimum is changed.

## 1. The true fourth-row equations

The third-row result already proves the theorem if the fourth cubic ghost is later than the first exterior. It remains to consider a fourth actual cubic ghost at clock \(d\), with all five ghosts (one quadratic and four cubic) preceding the first exterior. In particular, no earlier exterior taps or omitted prefixes enter its real local identities. The four cubic ghost clocks are distinct, and all four cubic heads are nonzero.

Continue with the same normalized notation: \(q\) is the first quadratic ghost's clock, and \(t,u,v\) are the first and second cubic ghosts' actual prior taps (\(t=a_{21},u=a_{31},v=a_{32}\)). Write \(w_0,w_1,w_2\) for the third cubic ghost's three prior taps. Their diagonal entries in order are

\[
         \delta_a=1-t,\quad \delta_b=r-u-v,\quad
         \delta_c=c-w_0-w_1-w_2.
\]

All of \(t,u,w_0\) are nonzero by the actual cubic head support. Use the interpolation variable \(X\) and write \(JP(y)=\int_0^y P(X)\,dX\). Let \(L,U\) be the affine polynomials already earned from the true bands in the third-row proof, and \(k=(1-q)(1-3q)/3\).

Two additional genuine band equations are essential. The pure scalar error \(A\mathbf c^{\odot4}-\mathbf c^{\odot5}/5\) and the marked extension \(A(C\mathbf h)\) both belong to \(F_5=\mathbb R\mathbf g+\mathbf h\mathcal P_2(C)\). Hence on the cubic ghost rows they equal \(\mathbf h E(\mathbf c)\) and \(\mathbf h M(\mathbf c)\), respectively, for quadratic polynomials \(E,M\). As in the preceding proof, normalize \(\mathbf h\) on the four cubic ghosts to their first-column taps. The two polynomials are therefore determined by these true local evaluations:

\[
\begin{array}{ll}
E(1)=(tq^4+\delta_a-1/5)/t,&M(1)=\delta_a,\\
E(r)=(uq^4+v+\delta_b r^4-r^5/5)/u,&M(r)=\delta_b r+vt/u,\\
E(c)=(w_0q^4+w_1+w_2r^4+\delta_c c^4-c^5/5)/w_0,&
M(c)=\delta_c c+w_1 t/w_0+w_2 r u/w_0.
\end{array}
\]

The interpolation divisions are legitimate: each true head denominator is nonzero and \(1,r,c\) are distinct.

Set \(S=h_d/t\ne0\). For the fourth cubic ghost, delete only the first quadratic input column: its tap there is exactly \(tS\). Its true scalar primitive on any polynomial \(P\) of degree at most four, before deletion, has scalar error

\[
             tS\bigl(k[X^2]P+U(d)[X^3]P+E(d)[X^4]P\bigr).
\]

This follows from the row sum, the vanishing quadratic defect there, and the three true higher scalar errors; \([X^i]P\) denotes an ordinary coefficient. Thus on the retained principal input array the scalar primitive equality is

\[
                  (A'P(\mathbf c))_d=JP(d)+tS f_d(P),
\qquad
 f_d(P)=k[X^2]P+U(d)[X^3]P+E(d)[X^4]P-P(q).
\tag{1}
\]

Let \(H_0\) be the quadratic head-ratio interpolant on \(1,r,c\) from the third-row theorem. Put

\[
 \begin{aligned}
 V_3(X)&=(X-1)(X-r)(X-c),& V_4(X)&=(X-d)V_3(X),\\
 H_3(X)&=H_0(X)+\frac{S-H_0(d)}{V_3(d)}V_3(X).
 \end{aligned}
\]

The true four head ratios are interpolated by \(H_3\), since \(d\ne1,r,c\). At the fourth ghost, every retained input (including the diagonal) is among those four distinct cubic clocks. In particular the numerical value on \(V_4\) is zero, while on \(H_3\) and \(XH_3\) the actual marked extensions are \(S L(d)\) and \(S M(d)\) in the normalized head-ratio units. Equation (1) therefore gives three necessary equalities:

\[
\begin{aligned}
 D S&=N,&D&=-t f_d(V_4),&N&=JV_4(d),\\
 R_1&=JH_3(d)+tS f_d(H_3)-S L(d)=0,\\
 R_2&=J(XH_3)(d)+tS f_d(XH_3)-S M(d)=0.
\end{aligned}                                                    \tag{2}
\]

No determinant assumption was used in deriving (2).

## 2. Excluding the regular third row, including zero fourth hull determinant

Suppose the third row is regular. All the following nonzero guards are earned in the previous result:

\[
        r\ne0,1,3,1/3,-1,\quad
        Q=r^2-6r+1\ne0,\quad
        5r^2-22r+5\ne0,\quad c=-2r(r+1)/Q .
\]

The actual regular third tap is obtained from that paid scalar system by Cramer's rule. Its first-column ratio is

\[
                       w_0/t=-8r^2(r-3)(r+1)(r^2-4r+1)/Q^3.
\]

Consequently \(B=r^2-4r+1\ne0\). Write \(P_2=2r^2-7r+2\). The exact scalar hull equality in (2) reduces to \(D_g S+d^2(r-3)BN_g=0\), where

\[
\begin{aligned}
D_g={}&6(r-1)^2Q(r^2-5r+1)d^2\\
 &+r(r+1)(31r^4-258r^3+574r^2-258r+31)d
   +4r^2(r+1)^2P_2,\\
N_g={}&-3Qd^3+5(r+1)(r^2-8r+1)d^2
                 +10r(r^2+10r+1)d-60r^2(r+1).
\end{aligned}
\]

Precisely \(D=-D_g/[60(r-3)QB]\) and \(N=d^2N_g/(60Q)\). This identity is exact even when \(D_g=0\).

### Nonzero hull determinant

If \(D_g\ne0\), substitute the actual value \(S=-d^2(r-3)BN_g/D_g\) into \(R_1,R_2\). Since \(S\ne0\), \(d\ne0\). The two marked residuals have common multiplier

\[
             \frac{3d^2(r-d)(d-1)(dQ+2r(r+1))^3}
                  {4(3r-1)D_g^2}.
\]

It is nonzero: the last cubed factor is \(Q(d-c)\). After dividing by this earned multiplier the two exact polynomials are

\[
\begin{aligned}
 P(d)={}&15(r-1)^2QBd+4r(r+1)P_2(9r^2-34r+9),\\
 R(d)={}&3(r-3)(r-1)^2(3r-1)Qd^2\\
 &+r(r+1)(41r^4-266r^3+522r^2-266r+41)d
       -4r^2(r+1)^2P_2 .
\end{aligned}
\]

Their resultant with respect to \(d\) is

\[
       48r^2(r-3)(r-1)^2(r+1)^2(3r-1)Q^3P_2^2.
\]

A common root forces \(P_2=0\), because all other factors were individually earned nonzero. Then \(P(d)=15(r-1)^2QB d\) forces \(d=0\), contradiction.

### Zero hull determinant

If \(D_g=0,d=0\), its constant coefficient forces \(P_2=0\). Here one must return to the genuine \(R_2\) before solving for \(S\): its value at \(d=0\), reduced modulo \(P_2\), is \(-11Sr/5\). This follows by cross multiplication with the original nonzero interpolation denominators (the replay audits that identity). It is nonzero since \(S,r\ne0\).

If \(D_g=0,d\ne0\), (2) gives \(N_g=0\). The second resultant is

\[
\begin{aligned}
 \operatorname{Res}_d(D_g,N_g)={}&-36r^4(r+1)^2Q^3
    (3r^2-14r+3)^2(5r^2-22r+5)\\
  &\cdot(2r^3-7r^2+2r-45)(45r^3-2r^2+7r-2).
\end{aligned}
\]

After applying the prior nonzero guards, one of the following three polynomial relations must hold. Exact polynomial ideals with \(D_g=N_g=0\) imply the corresponding displayed clock constraint:

| Additional relation | Consequence |
| --- | --- |
| \(3r^2-14r+3=0\) | \(d=3(r+1)/2=c\) |
| \(2r^3-7r^2+2r-45=0\) | \(d=r\) |
| \(45r^3-2r^2+7r-2=0\) | \(d=1\) |

The first equality with \(c\) uses \(Q\ne0\) and the exact formula for \(c\); the clock constraints hold in the respective ideals over \(\mathbb Q\) (exact reduced bases in replay, no parameter inversion). Each violates the actual distinct cubic clocks. Thus the complete regular third-row case with four prior ghosts is excluded.

## 3. The singular third row fixes the fourth cubic clock

Now \(P_5=5r^2-22r+5=0\), \(c=5(1+r)/4\), and the actual third first tap is \(w_0=-5(3r-5)/[16(q-1)]\) by the preceding proof. Solve the first two paid scalar equations for its other taps: the two-column determinant is \((1-c)(r-c)(r-1)\ne0\). Use these actual taps in (2). Modulo \(P_5\), the exact scalar hull coefficients are

\[
\begin{aligned}
D&=3(9d^2r-3d^2-76dr+20d+122r-30)/80,\\
N&=d^2(-4d^3+15d^2r+15d^2-120dr+270r-50)/80.
\end{aligned}
\]

If \(D=0\), then \(N=0\) and their polynomial numerators together with \(P_5\) imply \(d=c\), impossible. Thus \(D\ne0\) and \(S=N/D\ne0\); in particular \(d\ne0\). Substitute this value of \(S\) into the actual \(R_1,R_2\).

For precision, rational reductions modulo \(P_5\) are justified as follows. Whenever an actual expression is \(a/b\) with \(b\ne0\) and the exact rational quotient-field reduction is \(A/B\), the replay verifies \(aB-bA=0\) modulo \(P_5\) as a polynomial identity. Therefore a zero of the actual expression forces \(A=0\), **even if \(B=0\)**. Intermediate value reductions in the interpolants have only denominators proportional to \(q-1\) or nonzero constants. The original interpolation \(H_3\) retains its actual denominator \(V_3(d)\ne0\); no division by a rationally introduced norm in \(d\) is made.

The two reduced residuals are \(-5d^2(d-1)P_s/[24(9d^2-24d+10)^2]\) and \(-d^2(d-1)R_s/[24(9d^2-24d+10)^2]\), where

\[
\begin{aligned}
P_s={}&(135r-549)d^5+(4545-1155r)d^4+(3874r-14318)d^3\\
      &+(20812-6132r)d^2+(3960r-12920)d+2100-700r,\\
R_s={}&(1080r-4392)d^6+(36189-9195r)d^5+(31145r-114847)d^4\\
      &+(172700-51860r)d^3+(40240r-119600)d^2
            +(30500-12700r)d+1500r-2500 .
\end{aligned}
\]

The cross-multiplied argument and actual \(d\ne0,1\) give \(P_s=R_s=0\) without assuming the displayed new denominator is nonzero. The reduced ideal of \(P_5,P_s,R_s\) contains

\[
                   (d-r)(d-c)\left(d-\frac{27-5r}{12}\right)^2
                      \pmod {P_5}.
\]

The four cubic clocks are distinct, so the only remaining value is \(d=(27-5r)/12\). This is a necessary condition, not an existence assertion. Substitute it into the actual scalar hull fraction \(S=N/D\) (\(D\ne0\) already earned). The replay gives \(S=-4(65r-311)/729\) and the actual cubic head interpolant becomes

\[
 H_3(X)=-\frac{
 (2110r-8974)X^3+(31095-7065r)X^2+
 (6030r-28710)X+5725-1075r}{864}.
\]

These final reductions have only nonzero constant denominators.

## 4. The first exterior is at clock \(c\) with actual zero diagonal

It remains to prove this when all four cubic ghosts precede the first exterior. By the earlier singleton result its clock \(T\ne0\) and the first quadratic ghost's true tap is zero. Let \(\delta\) be this exterior's actual diagonal. Its true scalar primitive is exact through degree four, and it kills both \(\mathbf h\) and \(C\mathbf h\) on these inputs by \(A\mathbf h\in F_4\), \(A(C\mathbf h)\in F_5\), and the exterior vanishing of \(F_5\). The cubic interpolant \(H_3\) and its product with \(X\) therefore give

\[
            \delta H_3(T)=JH_3(T),\qquad
            \delta T H_3(T)=J(XH_3)(T).
\]

Also \(V_4=(X-1)(X-r)(X-c)(X-d)\) vanishes on all four preceding input clocks and its degree is four. The scalar primitive gives \(\delta V_4(T)=JV_4(T)\). Consequently, without any division by \(H_3(T)\) or \(V_4(T)\),

\[
 T JH_3(T)-J(XH_3)(T)=0,\qquad
 JV_4(T)H_3(T)-V_4(T)JH_3(T)=0.                           \tag{3}
\]

Their polynomial numerators, after reducing modulo \(P_5\) and removing the earned nonzero common \(T^2\), have an exact ideal with \(P_5\) containing \(T^2-5(r+1)T/2+10r\). Modulo \(P_5\) this polynomial is \((T-c)^2\). Thus \(T=c\). The actual interpolant satisfies \(JH_3(c)=0\) and \(H_3(c)=5(3r-5)/8\ne0\). The first marked equation forces \(\delta=0\).

This exhausts the placement alternatives for the first exterior (at least three and at most four preceding cubic ghosts), leaving precisely the scoped necessary singular geometry stated above. Its other exterior rows, and the fourth cubic ghost if it comes later, are not classified here.

## Exact replay

Pinned parent arithmetic and the actual local steps are checked under both determinant/resultant implementations (native versus direct determinant/Sylvester), two different exact ideal-basis algorithms, and cross-multiplied quotient-field reductions. There is no Lean-native claim and no unrestricted width-20 exclusion.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
