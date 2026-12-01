# Structural fifth collision after a regular fourth in the live-first-defect flag

This is an exact **conditional causal obstruction**. It applies to the true low flag specified below, with separated reverse clocks, live heights, three **nonzero** early clocks, and a regular fourth. In particular it excludes a fifth row after the [literal positive four-row prefix](../dirk14-degree-six-reversible-quadratic-four-rows/README.md), even if scalar weights or later sites are entirely reattached while preserving that exact head. It does not impose the fixed positive fixture on the mathematical statement. It does not rule out singular third/fourth cases, an earlier or a zero-height origin, repeated new clocks, $D_1=0$, other folds or all twenty-stage methods.

## The true hypotheses and the degree-six fold context

A real lower-triangular weighted-reverse matrix $\mathcal A$ has clock diagonal $X$ and actual heights $g$. On the first prospective five rows, assume true scalar reads
\[
  \mathcal A p=Jp+g T(p)(X)\quad(p\in P_4),\qquad
  \mathcal A(X^j g)=g R_j(X)\quad(j=0,1,2).
\]
Here $Jp(x)=\int_0^x p(t)\,dt$, $T$ is a linear polynomial map with $T(P_2)\subseteq P_1$, $T(P_3)\subseteq P_2$, $T(P_4)\subseteq P_3$, and the actual mark ratios satisfy $\deg R_j\le j+1$. For the disjoint degree-six fold with live first defect these are exactly the true low requirements. Copies are not pooled or averaged anywhere in this proof.

Let the first three distinct numerical clocks be nonzero, with live heights. Let $V\in P_2$ interpolate those heights and $W$ be their monic cubic hull. Define
$F=T(V)-R_0$, $U=T(W)$, and their genuine quotients
\[
                    JV+VF=k W,\qquad JW+VU=W R .
\]
Here $F,R$ are affine, $U\in P_2$, and $k$ is constant. Use the **regular** chart $k\ne0$, $1-[X]F\ne0$ and $[X^2](FR-kU)\ne0$. The next row is assumed to be a separated fourth $w$ with live height. The [original two-mark fourth calculation](../dirk14-degree-six-reversible-quadratic-four-rows/README.md) then gives
\[
                 (FR-kU)(w)=0,\qquad
                 V_4=V+\theta W,\quad \theta=-k/F(w),
\]
where $V_4$ is the actual cubic height interpolant on the four paid rows and $F(w)\ne0$. The quotient identities give $E(0)=0$ for $E=FR-kU$ because
$V(0)F(0)=kW(0)\ne0$ and $V(0)U(0)=W(0)R(0)$. If $w=0$, the forced height is $V_4(0)=0$, contrary to its liveness. Thus $w$ is the nonzero root of the true quadratic, with no clock-order assumption.

## The two original centered fourth-degree inputs at a proposed fifth

Let $W_4=(X-w)W$ and suppose a fifth actual distinct clock is $x$, with actual height $h$. Consider its two true linear combinations of marked inputs:
\[
                        (X-x)g,\qquad (X-x)(X-w)g .
\]
They are represented on **all actually available donors** by the degree-at-most-four polynomials $(X-x)H_1$, $(X-x)H_2$, where
\[
                        H_1=V_4,\qquad H_2=(X-w)V .
\]
The second expression is valid on the older three donors by $V$, on the fourth because of the factor $X-w$, and on the fifth because of the factor $X-x$. No unseen future donor or replacement of an older mark is used.

Subtract the true marked output from the actual scalar read of each polynomial. This gives two necessary affine equations $A_i(x)+h B_i(x)=0$. Explicitly $A_i=J(XH_i)-X JH_i=-J^2 H_i$; for $B_i$, take $T(XH_i)-X T(H_i)$ minus the corresponding ratio $R_1-X R_0$ or $R_2-(X+w)R_1+X w R_0$. Each $B_i$ has degree at most three. At the four older rows the same equations hold with $h=V_4$ there, since their donor sets are subsets of the full four and their actual reads are already true. Thus these two polynomials are uniquely determined by
\[
                         B_i = -A_i/V_4\pmod {W_4}.
\]
Inversion here is only modulo the four-point hull and is legitimate because all four actual heights are live. The disputed fifth height is not used to calibrate either $B_i$.

The determinant $A_1 B_2 - A_2 B_1$ is a multiple of $X^2W_4$ by the two integrations from origin and the four old-clock relations. Its remaining degree is at most two. The exact identity below shows the only surviving double root is the already-used $w$, not a nearly confluent new clock.

## Normalization, exact factor, and all denominator guards

Normalize $F=1+fX$, $V=a+bX+X^2$ by nonzero clock scale $F(0)$ and nonzero height scale $[X^2]V\cdot F(0)^2$. The constant first quotient gives $F(0),V(0)\ne0$ from $kW(0)\ne0$; the leading first quotient gives $k=[X^2]V\,(1/3+[X]F)\ne0$, so all normalization scales are live. Measured zeros and clock coincidences are invariant under this scaling, and the true quotient and interpolation identities transform by nonzero overall scales. One does not need the scalar $T(X)$ to keep its original constant value under this algebraic normalization.

In these units let $D=16a-3b^2$, $C=8a-b^2$, $F_d=2abf-C$. The exact replay over $\mathbb Q(a,b,f)[X]$ proves
\[
 \begin{split}
   E&=(f-1) C\,X(X-w)/(4D), & w&=-2ab/C,\\
   F(w)&=-F_d/C, &
   V_4(w)&=-4a^2b(6a-b^2)D/(3 C^2F_d),\\
   A_1 B_2-A_2 B_1
      &=-\frac{C^3(3f+1)}{240(6a-b^2)D F_d}\;
                                   X^2 W_4 (X-w)^2 .
 \end{split}
\]
For specialization, $a=V(0)\ne0$. Also $D\ne0$ follows from actual $V$ invertible modulo $W$: $kW=JV+FV$, and if $D=0$, then $b\ne0$ and $-4a/b$ is a common root of $V,JV$ and hence of $W$. With $D$ live, the formula for the leading $E$ coefficient yields $C\ne0$ from its earned nonzero value. The already nonzero separated fourth root forces $b\ne0$, and $F(w)\ne0$ makes $F_d\ne0$. The explicit live fourth height $V_4(w)$ then proves **$6a-b^2\ne0$**, not an added generic condition. Finally $3f+1\ne0$ by $k\ne0$. Thus the factor coefficient is live and no component lost by clearing a denominator can supply a separated nonzero fifth.

The polynomial calculations in the replay use ordinary monic quotient and unique modular inverses. Rational-function identities specialize to these actual maps: their defining linear systems remain invertible at the actual distinct live donor values. Equivalently clear denominators in the displayed identities, then specialize at the now verified displayed guards. No extra intermediate Euclidean pivot from the symbolic generic computation is assumed on real data.

At the candidate $x=0$, $A_1,A_2$ are both zero by their two integrals. Since $h$ is live, the **original** two equations would require both $B_i(0)=0$. The exact original coefficients are
\[
 B_1(0)=-\frac{a^2b^2(44af+8a-8b^2 f-b^2)}
                 {10(6a-b^2)D F_d},\qquad
 B_2(0)=-\frac{2a^2b^2(11a-2b^2)}
                 {5(6a-b^2)C D}.
\]
If $B_2(0)$ vanishes, $11a=2b^2$ and the bracketed numerator factor of $B_1(0)$ becomes $5b^2/11\ne0$. Thus origin with live fifth height is excluded separately. If a zero fifth height were allowed, this origin argument would not exclude it. These exclusions finish only the stated **regular** separated fifth, with no assumption about real-rooted tail scalar hulls.

## Replay

With SymPy and python-flint:

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -

The replay separately evaluates the positive four-row ingress and every normalization guard on its actual real box, then checks the general rational-function factor and original zero-clock coefficients. No sign of a near-zero numerical discriminant is used.
