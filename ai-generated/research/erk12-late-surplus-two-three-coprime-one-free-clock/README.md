# In the coprime chart every clock except the second is finite up to the last repeated label

**Theorem.** In the real late-surplus full-spread one-adjoint-escape
nineteen-stage ERK12 chart with head lengths \((2,3)\), suppose the
affine marker is coprime to \(F=XD_5\). The original clocks
\(c_3,\ldots,c_{17}\) belong to a fixed **finite set of real algebraic
numbers**. Stage 19 is at 1; stage 18 repeats the clock of some
physical stage in 1–17. In particular the entire clock vector has
finite fibres over \(c_2\), of real dimension at most one. This
holds at every inlet, singular or smooth. No stage-count improvement,
existence of a method, or finiteness of the free tableau entries is
claimed.

## Five unknown clocks, not four clocks plus an arbitrary parameter

By the [finite eleventh clock](../erk12-late-surplus-two-three-finite-eleventh/README.md)
and [rigid seven final rows](../erk12-late-surplus-two-three-rigid-final-seven/README.md),
the six distinct clean clocks \(0,c_5,c_7,c_9,c_{10},c_{11}\)
are already finite and algebraic. Write \(E_0\) for their monic
hull and \(k=c_{12}\) for the **seventh**, distinct, clean clock.
Write \(u=c_{17},v=2u-1=c_{15}=c_{16},a=c_{14},b=c_{13}\).
All eleven clean labels are distinct as roots of
\[
 H=E_0D,\qquad
 D(X)=(X-k)(X-u)(X-v)(X-a)(X-b).
\]
It is essential that \(D\) is a quintic: \(k\) is not assumed known.

The [original pooled rows](../erk12-late-surplus-two-three-pooled-reciprocal/README.md)
are
\[
 B_{\rm ord}=\frac L F+\frac{TQ_*^2}{F E_0D},
 \qquad S=\frac{\nu Q_*}{E_0 D}.
\]
Here \(B_{\rm ord}\) and \(S\) denote rational functions whose simple
residues are the nonterminal ordinary and reverse-head pools,
respectively; \(L/F\) has nonzero residue at all six fixed roots.
The nonzero \(\nu\) may depend on the tableau; \(Q_*\) is the known
monic marker. Necessarily \(F\mid L E_0D+TQ_*^2\), with \(0\ne T\)
of degree at most two. As \(E_0(0)=0,\ Q_*(0)\ne0\), also \(T(0)=0\).
Use the five other (proper) fixed nodes \(j\) to impose
\[
                L(j)E_0(j)D(j)+Q_*(j)^2T(j)=0.                 \tag{1}
\]
This is a three-dimensional space of pairs \((D,T)\) with
\(\deg D\le5,\ T\in X\mathcal P_1\). Indeed any proper node
already in \(E_0\) forces a second root of \(T\), so there is at
most one. That constraint, if present, is independent on \(T\);
the other distinct equations are independent on \(D\) by
interpolation. Projection to the first component is injective.
As a monic quintic occurs, choose a basis of these pairs
\((D_5,T_5),(D_n,T_n),(D_m,T_m)\), where \(D_d\) is monic of
degree \(d\), \(0\le m<n\le4\). The subscript 5 on this basis
element denotes its degree, not the earlier fixed-node polynomial.

## A backward half cannot vary continuously

For an indeterminate half \(u\), solve \(D(u)=D(2u-1)=0\) for the
two coefficients of the monic pair
\((D,T)=(D_5,T_5)+A(D_n,T_n)+B(D_m,T_m)\).
The determinant has degree \(m+n\) with nonzero leading coefficient
\(\pm(2^n-2^m)\). Its roots and the values with \(F(u)F(v)=0\)
are finite exceptions to be treated by the next section. Elsewhere
the solution is rational in \(u\), and the true half pool is
nonzero, so \(T(u)\ne0\). Discard the impossible regular branch if
this is the zero rational function. By the actual half and double
pools,
\[
                  \lambda=-4\,\frac{T(v)Q_*(v)F(u)}
                                    {T(u)Q_*(u)F(v)}.             \tag{2}
\]

At infinity the Cramer coefficients have leading terms
\(A\sim\alpha u^{5-n},\ B\sim\beta u^{5-m}\). The limit of
\(D(uZ)/u^5\) is
\[
 f(Z)=Z^5+\alpha Z^n+\beta Z^m,\quad
 \alpha=(2^m-32)/(2^n-2^m),\quad \beta=-1-\alpha ,
\]
since the normalized roots tend to 1 and 2. To first determine the
possible limit of (2), the cross-product \(D_mT_n-D_nT_m\) vanishes
at all five proper nodes by (1), and **also at zero** because both
second components belong to \(X\mathcal P_1\). If this polynomial is
nonzero, its degree is at least six: hence \(n=4,\ \deg T_m=2\).
The term \(BT_m\) dominates at \(u\) and \(2u-1\), so the corresponding
ratio for \(T\) tends to four. In (2) the ratios for \(Q_*,F\)
tend to 2 and \(1/64\). We get \(-\lambda\longrightarrow1/2\).
If the cross-product vanishes, \(T_m\ne0\): otherwise \(D_m\), of
degree at most three, would have to vanish at at least four proper
nodes outside \(E_0\). With \(R=T_m/D_m=T_n/D_n\), at either
root \(j=u,v\) the rational identity \(T(j)=T_5(j)-R(j)D_5(j)\)
applies. If this fixed rational function is zero there is no true
regular half. Otherwise its degree at infinity is an integer \(d\),
and (2) gives \(-\lambda\longrightarrow2^{d-3}\).
In every viable case the putative limit is a power of two.

For each of the ten choices of \(m,n\), the three roots of
\(f(Z)/((Z-1)(Z-2))\) all have real part strictly less than 1.
Here is a short exact check: translate \(Z\) by \(+1\) and write
the resulting monic cubic as \(Z^3+pZ^2+qZ+s\). In increasing
\((m,n)\) order the triples \((p,q,s)\) are
\[
\begin{array}{c|c@{\quad}c|c}
(0,1)&(6,16,26)&(0,2)&(6,16,47/3)\\
(0,3)&(6,81/7,58/7)&(0,4)&(59/15,17/3,49/15)\\
(1,2)&(6,16,11)&(1,3)&(6,11,6)\\
(1,4)&(27/7,37/7,17/7)&(2,3)&(6,9,4)\\
(2,4)&(11/3,13/3,5/3)&(3,4)&(3,3,1).
\end{array}
\]
Each has \(p,q,s>0\) and \(pq>s\), the cubic Hurwitz inequalities.
This includes repeated zero roots before translation.

Now use the **individual** reverse reciprocal identity on \(a,b\):
\[
          (\lambda+2)(v-a)(v-b)=(1-u)(2v-a-b).                  \tag{3}
\]
If it held identically for any two of the three branches of
\(D/((X-u)(X-v))\), take leading values at infinity of \(a/u,b/u\),
say \(\alpha_1,\alpha_2\). These exist on each complex algebraic
branch: the three scaled roots are integral at infinity since
their monic cubic has finite coefficients, and their reductions
are roots of the displayed quotient of \(f\). From (3) we obtain
\[
         -\lim\lambda
              =2+\frac1{2-\alpha_1}+\frac1{2-\alpha_2}.
\]
For \(\operatorname{Re} w<1\), the real part of \(1/(2-w)\) lies
strictly between zero and one. Thus the real part of this limit
lies strictly between two and four, contradicting its power-of-two
value. In particular the necessary equation in \(u\) is **not**
identically zero. For instance take the product of the cleared left
side minus right side of (3) over all three choices of the omitted
cubic root \(k\); it is a symmetric rational function of the cubic
roots, hence rational in \(u\). Its numerator is nonzero by the
argument above. Therefore the actual physical half is in a finite
algebraic set, also including the finite exceptional values already
set aside. No path of actual real tableaux going to infinity is assumed.

## Any fixed half, including a singular interpolation value

Fix \(u\) and \(v=2u-1\). Let \(P=(X-k)(X-a)(X-b)\). For any two
candidate pairs the polynomial \(P_1T_2-P_2T_1\), of degree at
most five, vanishes at zero and at all five proper nodes. At a
node where \(E_0(j)(j-u)(j-v)=0\), it vanishes because both
\(T_i(j)=0\); elsewhere this follows by cross multiplication in (1).
It is therefore identically zero. All such pairs have **one common
rational function** \(T/P\), and hence one common ordinary row
\[
                 \frac L F+
       \frac{(T/P)\,Q_*^2}{F E_0(X)(X-u)(X-v)} .
\]
That function is defined over the fixed algebraic data by linear
interpolation; if no monic candidate pair exists the fibre is empty.
Each of \(a,b\) has nonzero ordinary pool, so each lies among the
finitely many poles of this fixed rational function, even at a
fixed node of \(F\).

Once \(u,v,a,b\) are fixed, write
\(H_0=E_0(X)(X-u)(X-v)(X-a)(X-b)\). The ordinary residues
\(B_{(u)},B_{(a)}\) are fixed and nonzero. The actual
\(g_{(j)}/B_{(j)}=Y_j^2(Y_j-2)/4,\ Y_j=(1-j)/(1-u)\), at
\(j=u,a\), makes \(g_{(u)}/g_{(a)}\) fixed and nonzero. But the
true head rational row gives
\[
 \frac{g_{(u)}}{g_{(a)}}=
 \frac{Q_*(u)H_0'(a)}{Q_*(a)H_0'(u)}
                    \frac{a-k}{u-k}.
\]
All denominators are nonzero since \(u,a\) are distinct clean labels
at which \(Q_*\ne0\), and \(k\) is yet another clean label. The last
fraction is an injective fractional linear function of \(k\) because
\(a\ne u\). Thus \(k\) is fixed. This works even if it is a
removable point of the ordinary row, an exceptional half lies on
\(F\), or both interpolation determinants drop rank at that half.
The last clock assertions now follow from the rigid physical
chronology. This is a written proof with an exact replay, not a
native Lean result.
