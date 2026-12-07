# Five dirty abscissae: the third mixed stage and the fixed-triple obstruction

**Theorem.** In the real neutral aligned full-spread late-surplus nineteen-stage order-twelve chart with a length-one adjoint escape and single-clock second adjoint, assume the quadratic stage defect is nonzero on more than one numerical abscissa. There are [exactly five dirty abscissae](../erk12-late-surplus-one-adjoint-exactly-five-dirty-abscissae/README.md). The first three distinct nonzero clean abscissae are the **third, fourth and fifth** dirty abscissae, in that order. At most **one** of those three abscissae is one of the fixed Lobatto nodes. Thus the chart requires three distinct abscissae with both clean and dirty stages, at least two nonfixed. No statement that every later clean or dirty representative has the same profile is needed. The unrestricted real ERK12 stage interval remains 19–20.

## Two vanishing inputs identify the third nonzero clean abscissa

Use normalized numerical abscissae, the first nonzero clean one being $1$. Write $x,y,1,t,v$ for the dirty abscissae in order of their first physical occurrences. The [initial chronology](../erk12-late-surplus-one-adjoint-thirteen-all-multidirty-exclusion/README.md) already puts the first clean $1,t$ before dirty $v$ and dirty $v$ before the first other nonzero clean abscissa $Y$. Put $B=(X-t)X(X-1)(X-1/2)$, $P=1-3X/t+(4/t-2)X^2$, $W=X(X-1)(X-t)P$, and $H=I_B$, where $I_f(X)=\int_0^X f(z)\,dz$. The genuine inputs from those proofs are $\mathbf S$ with model $B$, $\mathbf U=A\mathbf S$, and $\mathbf W$ with model $W$ and zero dirty values. The input $\mathbf S$ vanishes on all dirty stages except those at $v$, where it has a common nonzero value. On clean stages $\mathbf S=B(\mathbf c)$ and $\mathbf W=W(\mathbf c)$. The earlier exact result excludes $t=1/2$ as well as $t=0,1$.

The additional input $\mathbf T=(C-vI)\mathbf S$, of model $T=(X-v)B$, vanishes on **all five dirty statuses**. Both $\mathbf W,\mathbf T$ vanish as well on clean $0,1,t$, hence on all predecessors of $Y$. Let $\mathbf h=H(\mathbf c)-\mathbf U$. On the clean stages, every member of $F_6$ equals $D(C)\mathbf h$ for an affine $D$; on dirty stages one adds a term $P(C)V(C)$, $\deg V\le4$. This follows from the seven independent columns $\mathbf d\mathcal P_4(C),\mathbf h,C\mathbf h$ in [the previous packet](../erk12-late-surplus-one-adjoint-exactly-five-dirty-abscissae/README.md). For a polynomial $f$ let $D_f$ here denote the affine interpolation of $I_f/H$ at $1,t$. Only the two original clean rows are needed to fix these coefficients, since the given input $\mathbf W$ or $\mathbf T$ vanishes on their predecessors. The same notation $D_H$ will be useful purely as polynomial arithmetic. Partial integration gives
\[
 I_T=(X-v)H-I_H,\qquad D_T=X-v-D_H.
\]
On the early prefix through $Y$ one has $A\mathbf W=A\mathbf T=0$. If two dirty representatives at $v$ on this prefix had different $U$ values, subtraction of the true defect equations $I_W-A\mathbf W$, $I_T-A\mathbf T$ on those two rows would force $D_W(v)=D_T(v)=0$. The same argument applies to two *clean* representatives at $v$ separately. But $D_W$ has a unique zero
\[
 \rho=\frac{t(12t^2-26t+15)}{10(t-1)^2},\qquad
 D_H(\rho)=\frac{t(2t^2-6t+5)}{10(t-1)^2}\ne0.
\]
Thus $D_W(v),D_T(v)=-D_H(v)$ cannot both vanish. This handles even the case $v=0$ without assuming that repetitions at the origin are individually truthful.

It follows that $U$ vanishes on every predecessor of $Y$. Otherwise, at the first nonzero $U_i$, the [all-stage commutator](../erk12-late-surplus-one-adjoint-thirteen-all-multidirty-exclusion/README.md) gives $(c_i-v)U_i=0$: all earlier $U$ vanish and any earlier nonzero $S$ has abscissa $v$. Thus $c_i=v$. The first dirty representative at $v$ had $U=0$, so the just proved two-input constancy rules out a later dirty change there. If this first nonzero value were on a clean stage at $v$ before $Y$, one must have $v=0$ since $v$ differs from $1,t$. Its first clean representative at $0$ also had $U=0$, giving the same contradiction.

For completeness, the coefficient at $Y$ can be determined without the unknown amplitudes at $x,y$. Define $g=2(2t-1)/(t-1)$ and $J=X^2(X-1)^2(X-t)^2$. There is the scalar polynomial identity
\[
                         J'=g(X-t)B-\frac{t}{t-1}W.
\]
Its right side is realized by the genuine input $\mathbf V=g(C-tI)\mathbf S-t\mathbf W/(t-1)$. The sixth-grade defect $J(\mathbf c)-A\mathbf V$ vanishes at the first clean $1,t$, since $\mathbf S,\mathbf W$ are zero on their predecessors and $J$ vanishes on the targets. Its two clean coefficients vanish, so $A\mathbf V=J(\mathbf c)$ on every clean row. At $Y$ this gives
\[
 J(Y)=g(v-t)U_Y\ne0.
\]
The earlier $U$ vanish, so the commutator also gives $(Y-v)U_Y=0$. Hence **$Y=v$**, and in particular $v\ne0$. The first clean occurrence at $v$ has
\[
 U_v=\frac{v^2(v-1)^2(v-t)(t-1)}{2(2t-1)},\qquad h_v=H(v)-U_v.
\]
The subscript here refers to this *clean* stage, not its earlier dirty peer.

At that row $I_W(v)=D_W(v)h_v$. Cancelling the factors $v,t,v-t,v-1$ known nonzero, and the positive quadratic $6t^2-15t+10$, gives the actual bivariate restriction
\[
 R(t,v)=18t^3v-18t^3-6t^2v^2-29t^2v+33t^2+4tv^2+14tv-15t+4v^2-5v=0.      \tag{1}
\]
It is quadratic in $v$ and cubic in $t$, and contains neither the first two dirty abscissae nor a freely chosen tableau coefficient.

## Two of the first three clean abscissae cannot both be fixed

Suppose at least two of $1,t,v$ were fixed. The [local rank budget](../erk12-late-surplus-one-adjoint-small-clock-six-dirty-shared-fixed-prefix/README.md) already allocates fourteen dimensions: five dirty labels, seven clean fixed labels, and two extra clean dimensions at $1,t$. A nonfixed clean $v$ uses the last dimension. If $v$ is fixed but $h_v\ne0$, this too uses it: the fixed clean weighted evaluation of $h$ is zero with nonzero mass, so $h$ must vary among the clean stages there.

The only apparent exception is fixed $v$ with $h_v=0$. In that case $I_W(v)=0$ and $I_T(v)=0$ since the inputs vanish on every predecessor of the first clean $v$. As $I_T(v)=-I_H(v)$, both quintic obligations of the [fixed-ratio proof](../erk12-late-surplus-one-adjoint-exactly-five-dirty-abscissae/README.md) apply, now with $Y=v$. The two proved gcds in that packet exclude both $v$ and $v/t$ as ratios of distinct positive fixed nodes. Neither $1$ nor $t$ could be fixed, contrary to the assumption of at least two. This disposes of the exception; no condition is imposed here on fixed $v$ when it is the *only* fixed member of the triple.

In the remaining cases all fifteen dimensions are used. Every clean stage at an abscissa outside $0,1,t,v$ is therefore fixed and individually truthful through grade six: a nonfixed clean status or a clean disagreement on another fixed fibre would require one more independent local dimension. These other abscissae exist because all seven fixed labels have clean stages. Let $Z$ denote the first such clean abscissa in physical order. The true input $\mathbf T$ is zero on every predecessor: it vanishes on all dirty stages and all clean stages at $0,1,t,v$. Truth at $Z$ gives
\[
            I_T(Z)=\int_0^Z (X-v)(X-t)X(X-1)(X-1/2)\,dX=0.          \tag{2}
\]
Thus any choice of two fixed early labels together with $Z$ entails a triple of **three different nonzero fixed nodes** in the original unscaled coordinates. In (2) discard only the nonzero factor $Z^2/120$. The remaining polynomial and (1) have no common root for any of the three placements, as follows.

Let $a,b,c$ be three different nodes and $r=b/a,\ell=c/a$. In placement $(1,t)$ use $(t,v,Z)=(r,V,\ell)$, in placement $(1,v)$ use $(t,v,Z)=(V,r,\ell)$, and in placement $(t,v)$ use $(t,v,Z)=(V,rV,\ell V)$. In the third placement remove factors $V$ from (1) and $V^2$ from (2) after its previous $Z^2/120$ deflation; here $V=t\ne0$. The respective upper degree pairs in the surviving variable are $(2,1),(3,1),(3,2)$ directly from the polynomials. At the prime $10{,}000{,}019$ the five-root polynomial $132X^5-330X^4+300X^3-120X^2+20X-1$ splits into five distinct nonzero roots, all different from the positive endpoint $1$. Its leading coefficient is a unit. At any extended place of its splitting field, the six fixed positives therefore reduce to these six distinct values. For **each** placement and all $6\cdot5\cdot4=120$ ordered triples, the verifier checks both polynomials have their full degree and their gcd is one. Hence the characteristic-zero resultant is nonzero at every actual triple. The remaining real unknown need not itself have good reduction. The three possible placements have all been excluded.

The algebra and residue tests are exact and concern the original-stage chart. This packet is not a native Lean proof or an improvement in the unrestricted real stage count.
