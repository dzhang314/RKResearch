# Six dirty abscissae require a fixed abscissa among the first two nonzero clean labels

**Theorem.** In the real neutral aligned full-spread late-surplus nineteen-stage order-twelve chart with one length-one adjoint escape and a single-clock second adjoint, suppose there are six numerical abscissae with nonzero quadratic defect. At least one of the first two distinct nonzero clean abscissae is a fixed Lobatto abscissa. This excludes the entire previously surviving shared-fixed inlet with both early clean labels nonfixed, at every numerical clock count and with no hypothesis on donor pool sizes. It does not exclude the other six-dirty charts or change the unrestricted ERK12 interval of 19–20.

**Plan.** Assuming both early clean abscissae nonfixed, the [shared-fixed prefix](../erk12-late-surplus-one-adjoint-small-clock-six-dirty-shared-fixed-prefix/README.md) supplies five distinct early dirty abscissae and the first fixed row. We use the second fixed row to construct two actual inputs supported only on clean fixed stages. Their primitives impose two *affine* equations on the sixth dirty abscissa. The first two otherwise free dirty abscissae disappear from those equations, which turn out to be inconsistent.

Retain that prefix's normalized notation; \(A\) below is the tableau divided by its first nonzero clean abscissa. The clean nonfixed labels are \(1,t\). The dirty labels in physical order are \(x,y,1,t,v,u\). Original stages 8 and 9 are dirty and clean at the same \(v\); stage 10 is dirty at \(u\). All features through grade six are constant on each label/status pair, and every clean fixed stage is individually truthful. With \(m=xy\),
\[
 P(X)=1-3X/t+(4/t-2)X^2,\quad
 e=x+y=m(1+1/t)+1/2,\quad \kappa=1-(4/t-2)m\ne0 .
\]
The equality for \(e\) follows from the [fourth-dirty formula](../erk12-late-surplus-one-adjoint-fourth-dirty-clock/README.md); it includes the exceptional predecessor \(y=0,\ x=1/2\).

Let \(k=X(X-1)(X-1/2),\ B=(X-t)k,\ H=I_B\), writing \(I_f(X)=\int_0^X f(z)\,dz\). Use the prior true input \(\mathbf S\) of scalar model \(B\) and \(\mathbf U=A\mathbf S\). On dirty stages at \(z\), \(S_z=(z-x)(z-y)(z-1)(z-t)/\kappa\). The vector \(\mathbf U\) vanishes on all dirty stages other than \(u\), with \(U_u\ne0\), and on both nonfixed clean labels. At the clean fixed stages \(S=B,\ U=H\). The previous commutator gives
\[
                         (u-v)U_u=A_{10,9}H(v).
\]
The first fixed \(v\) is the unique real root of \(48v^5-324v^4+890v^3-1245v^2+880v-250\), and \(t=v(4v^2-9v+5)/(6v^2-15v+10)\).

## Two actual transfers supported only on clean fixed stages

In addition to the known input \(\mathbf W\) with model \(W=X(X-1)(X-t)P(X)\), form
\[
 \gamma=\frac{U_u}{(u-v)S_u},\qquad
 \mathbf G=\mathbf U-\gamma(C-vI)\mathbf S,\qquad G=H-\gamma(X-v)B.
\]
All factors divided here are nonzero. At the fifth dirty label \(v\) the extra factor \(C-vI\) kills the possibly nonzero \(S_v\); on dirty \(u\) the definition cancels \(U_u\). Both inputs therefore vanish on **every dirty stage**, including those at fixed abscissae. They also vanish on both nonfixed clean labels and the origin. Their values on clean fixed labels are \(W(z),G(z)\). In particular \(G(v)=H(v)\ne0\) and \(W(v)\ne0\).

Let \(Z\) be the next distinct positive clean fixed abscissa in physical order. The unscaled \(v,Z\) are distinct positive Lobatto nodes. Only the clean predecessors at \(v\) can contribute to \(A\mathbf W,A\mathbf G\) there, with the same incoming total. By their grade-five truth this gives
\[
   \gamma=
   \frac{I_H(Z)-I_W(Z)H(v)/W(v)}
        {(Z-v)H(Z)-I_H(Z)} .                                      \tag{1}
\]
This follows also by \(I_{(X-v)B}(Z)=(Z-v)H(Z)-I_H(Z)\). No vanishing denominator case is silently discarded: the replay verifies it is a unit at the displayed places for every fixed pair, hence is nonzero. On stage 10 the prior clean fixed stage is literally the single stage 9. For each of the two inputs \(\mathbf T=\mathbf W,\mathbf G\) we consequently know
\[
                        (A\mathbf T)_{10}=
            \gamma(u-v)^2 S_u\,T(v)/H(v).                           \tag{2}
\]

## The freely varying first two dirty abscissae cancel

The true fifth-grade defect \(\mathbf h=H(\mathbf c)-\mathbf U\) takes the nonzero values \(H(1),H(t)\) on the first two nonzero clean stages. The five independent dirty vectors \(\mathbf d\,\mathcal P_4(C)\) and \(\mathbf h,C\mathbf h\) therefore span the seven-dimensional \(F_6\). For either polynomial \(T=W,G\), the genuine defect \(I_T(\mathbf c)-A\mathbf T\) has on dirty \(z\) the form \(P(z)V_4(z)+[H(z)-U_z]D_T(z)\) for \(\deg V_4\le4\) and \(\deg D_T\le1\). The affine \(D_T\) is already determined on the earliest clean \(1,t\): the inputs \(\mathbf T\) had zero values on all their predecessors, so
\[
              D_T(1)=I_T(1)/H(1),\qquad D_T(t)=I_T(t)/H(t).
\]

Set \(N_0=(X-x)(X-y)(X-1)(X-t)(X-v)\). The following congruence is the useful simplification:
\[
 N_0 \equiv \kappa M \pmod{P},\qquad
 M=\frac{(1+t)X-t}{4-2t}(X-1)(X-t)(X-v).
\]
Indeed \(X^2-eX+m\) reduces modulo \(P\) to \(\kappa((1+t)X-t)/(4-2t)\). Here \(t\ne2\) is checked at the fixed quintic. Since \(P\) has nonzero values at the five dirty labels and \(\kappa\ne0\), \(M\) is invertible modulo \(P\). For \(L_T=I_T-D_T H\), let \(R_T\) be the degree-at-most-one representative of \(L_T/M\bmod P\). It depends on \(v,t,Z\) but **not on \(x,y\)**.

At the first five dirty labels, \(U=0\) and \(A\mathbf T=0\), since no earlier clean fixed source exists. Thus the unique quartic-or-lower fit there to \(L_T/P\) is
\[
                    V_4=\frac{\kappa L_T-N_0 R_T}{\kappa P}.
\]
The numerator is zero modulo \(P\) by construction, and its degree is at most six. Now evaluate the same identity at the sixth dirty stage \(u\). Since \(N_0(u)/\kappa=(u-v)S_u\), subtracting the fitted value, using \(U_u=\gamma(u-v)S_u\) and (2), gives the necessary equation
\[
           R_T(u)+\gamma\left(D_T(u)-(u-v)T(v)/H(v)\right)=0.       \tag{3}
\]
This is affine in \(u\). It holds for both independent original inputs, and contains no freely specialized tableau coefficient.

## The two affine equations cannot share any root

The quintic for \(v\) is irreducible over \(\mathbb Q\): its reduction modulo 7 has degree five and is irreducible. At 1321 it has the simple root 122, and at \(10{,}000{,}019\) the simple root 3,803,654. For either prime choose the place of \(\mathbb Q(v)\) sending \(v\) to that root; the leading coefficient and its derivative there are units. Extend the place to the compositum with the splitting field of the fixed interior polynomial \(132X^5-330X^4+300X^3-120X^2+20X-1\). It splits simply at both primes, so all five interior labels have five distinct nonzero residues different from the positive endpoint 1.

The verifier tries every one of the thirty ordered pairs of different positive fixed nodes, including the endpoint. For each pair it sets \(Z/v\) equal to their ratio, checks all denominators in (1) and the polynomial inverse modulo \(P\), and builds the two lines (3) directly by exact polynomial arithmetic. Their two-by-two coefficient determinant is nonzero in **every** pair at **both** primes. Hence in characteristic zero the lines cannot share \(u\), even if \(u\) or the other abscissae were transcendental a priori. No reduction of \(x,y,u\) is necessary: only the coefficient determinant in the fixed algebraic field was reduced. This finishes the stated six-dirty exclusion. It is a written original-stage proof with two exact finite-field replays, not a native Lean proof or a change of the unrestricted stage count.
