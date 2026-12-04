# The diffuse many-label chart requires a cubic base

**Theorem.** Use the original [diffuse many-label reduction](../erk16-many-seed-diffuse-fifth-fit/README.md): real strictly explicit width 25 and ordinary order sixteen, \(f_8=9\), zero first reverse seed, rank seven \(L_6=E_8^\perp\), at least fifteen numerical quadratic-seed labels, and an extra offseed annihilator row meeting at least two clocks and reaching \(J=\{i:d_i=0,\ y_i b_i\ne0\}\). Then the base \(Q_0\) of the true rank-three fifth seed fit has degree exactly three. No conclusion is made about a cubic base or a one-clock extra restriction.

Use reflected clocks \(y=1-c\), \(Y\) for their diagonal operator, and \(N=A^{\mathsf T}\). The diffuse reduction gives \(\deg Q_0\le3,\deg B_0\le1\) for its ordinary partner, and the original contrast
\[
         \mathbf V=Y\mathbf b\odot Q_0(\mathbf y)
                      -\mathbf d\odot YB_0(\mathbf y)
\]
supported exactly at certain original \(J\)-sites. The true contrast moment identity is
\[
       \sum_i V_i P(y_i)=I_{0,1}(YQ_0P)\qquad(\deg P\le11).
 \tag{1}
\]
There are \(5\le v\le7\) distinct numerical contrast clocks: the lower bound is the diffuse result, and the upper follows from the disjoint \(m+h+|J|+1\le25\), \(m\ge15,\ h\ge2\).

## 1. Actual reverse ports

The actual reverse primitive through \(L_5=D_5\) gives, for each \(R\) of degree at most one,
\[
              (N(R(Y)\mathbf V))_i=b_i I_{0,y_i}(YRQ_0)\qquad(i\in J).
 \tag{2}
\]
The scalar input \(YRQ_0\) has degree at most five and the seed multiplier \(YR B_0\) at most three, so both paid discrepancies lie in the seed-supported \(L_5\). At the original \(J\)-receivers their reads are zero. No second marked reverse port of degree six is assumed.

## 2. Two right ports fix the quadratic shape and the first two right clocks

Suppose \(\deg Q_0\le2\). At the physically latest true contrast, with reflected clock \(a\ne0\), (2) with \(R=1,Y\) stops. It gives \(I_{0,a}(YQ_0)=I_{0,a}(Y^2Q_0)=0\). In degrees at most one this would contradict the positive signed integral of \(YQ_0^2\) on \([0,a]\), so the base is quadratic. Normalize it to be monic. Using the scale \(Y=aZ\) (allowed for either real sign of \(a\)), the first two stops give
\[
                    Q_0(Y)=Y^2-\tfrac65 aY+\tfrac3{10}a^2 .
\]
Take the physically latest contrast of a different clock \(b\ne a\). The mask \(R=Y-a\) in (2) kills all later contrast contributions, even possible repeats of \(a\). Under \(Y=aZ\) its stopped primitive is a nonzero constant times
\[
        \int_0^{b/a} Z(Z-1)(10Z^2-12Z+3)\,dZ
         = (b/a)^2(b/a-1)^2(4b/a-3)/2 .
\]
Because \(b\ne0,a\), this implies \(b=3a/4\).


Thus, with \(Z_S\) the full numerical contrast hull (which contains both linear factors since the actual clocks are distinct), the polynomial \(Z_S Q_0\) is divisible by
\[
           (Y-a)(Y-3a/4)\bigl(Y^2-(6/5)aY+(3/10)a^2\bigr).
 \tag{3}
\]

## 3. Five and six contrast labels are impossible by exact right-only ranks

For \(v=5,6\), the moment identity (1) with \(P=Z_SY^j\) gives orthogonality of \(Z_S Q_0\) to degrees zero through \(11-v\) for weight \(Y\) on \([0,1]\). Its degree is \(v+2\), so it lies in the span of the monic shifted weight-\(Y\) Jacobi polynomials \(J_{12-v},\ldots,J_{v+2}\). These have rational coefficients by Rodrigues, and their defining moments prove the indicated span by the positive weighted Gram. There is one basis column for \(v=5\), and there are three for \(v=6\).

Reduce each basis polynomial modulo the monic quartic (3), as a polynomial in \(Y\) over \(\mathbb Q[a]\). Because the divisor is monic its exact polynomial remainder commutes with every specialization of (a). The denominator factors (4,5,10) are rational units and no parameter-dependent divisor is inverted. The four remainder coefficient rows must have a nontrivial kernel at an actual \(a\). At \(v=5\) the gcd of the four polynomial entries is 1, and at \(v=6\) the gcd of all four three-by-three minors is 1; the exact rational replay verifies both statements. Thus there is no specialization of \(a\) with the required kernel. This part involves no left compensation and no restriction on \(h\).

## 4. Seven contrasts force the compensated left ports

If \(v=7\), the disjoint physical budget \(m+h+|J|+1\le25\) with \(m\ge15,\ h\ge2\) forces \(m=15,\ h=2\).

The fifth seed-null kernel \(U\) has dimension \(5-3=2\) and is contained in the compensated blind carrier \(\mathcal H\): it vanishes on the seeds and \(J\), is anchored at the origin, and has zero ordinary mass. Thus \(U=\mathcal H\) when \(h=2\). There is an actual \(F_4\)-lift \(\mathbf w_0\) of \(Q_0\) on the seed sites. For this low lift, the consecutive rank-three trace at \(F_5\) and the actual clock marks bound the \(F_4\) trace in \(Q_0 K[Y]_{\le1}\) and the \(F_3\) trace in \(K Q_0\). If \(f_4=4\), the \(F_4\) trace has rank at least \(4-\dim U=2\), so it has the base lift. If \(f_4=3\), \(f_3=2\), and zero seed trace on \(F_3\) would make \(F_3=U\) clock-invariant, contrary to the paid outgoing grade-three gain. This is the [original rank-three low-lift argument](../erk16-width25-eighth-nine-rank-seven-fifteen-seeds/README.md) and depends on separation on the distinct seed labels through degree six, not on their number being seven.

For any multiplier \(M\) of degree at most two with \(Y-1\mid M\), subtract \(M(Y)\mathbf w_0\) from the scalar input \(MQ_0\) to cancel the seed inputs. Then compensate its remaining physical blind entries using the same \(U=\mathcal H\), with any terminal difference irrelevant to \(A\). The multiplier kills the literal origin even if it is dead and offseed. The first correction advances from \(F_6\) to \(F_7\); the blind correction advances from \(F_5\) to \(F_6\). Both have zero reads at the original \(J\)-sites. The paid scalar discrepancy of \(MQ_0\) is in \(F_6\) or earlier, since \(\deg(MQ_0)\le5\). Hence, at each actual \(J\)-site,
\[
 I_{y_i,1}(MQ_0)=\sum_{j<i,\ j\in J} A_{ij} M(y_j)Q_0(y_j)
             \qquad(\deg M\le2,\ Y-1\mid M).
 \tag{4}
\]
This pays the true stopped left tests at original receivers; the clock-one factors also kill any earlier numerical unit repeats.

There is a first true contrast with clock \(u\ne1\), since \(v\ge5\). Equation (4) with \(M=Y-1,Y(Y-1)\) stops there, because any preceding contrast clocks are 1. These stops, scaled by \(Z=(1-Y)/(1-u)\), give the same weight-\(Z\) quadratic and hence
\[
 Q_0(Y)=(1-Y)^2-\tfrac65(1-u)(1-Y)+\tfrac3{10}(1-u)^2.
\]
Comparison yields \(a=5/6,\ u=1/6,\ Q_0=Y^2-Y+5/24\). Accordingly the already earned \(b=3a/4\) is \(5/8\).

At the earliest contrast of a clock \(u'\) different from \(1,u\), use \(M=(Y-1)(Y-u)\) in (4); the earlier contrast inputs vanish. The same normalized primitive with upper coordinate \((1-u')/(1-u)\) gives \(u'=1-3(1-u)/4=3/8\). Thus the four distinct actual contrast clocks are \(1/6,3/8,5/8,5/6\).

Write the monic numerical contrast hull \(Z_S=G H\), where \(G\) is monic on those four clocks and \(\deg H=3\). For \(k=0,1,2,3\), apply (1) with \(P=G H\,Y^k\), of degree at most ten. The left side vanishes label by label, giving \(I_{0,1}(Y G Q_0 H Y^k)=0\). The four-square moment matrix on \(1,Y,Y^2,Y^3\) has explicitly nonzero rational determinant; the exact replay verifies it, hence \(H=0\), contrary to its monic definition. Thus seven contrasts cannot occur with a quadratic base either. The case split is exhaustive because \(5\le v\le7\), and the exact work uses no good-prime or whole tableau specialization.
