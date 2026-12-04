# The marked fifteen-label C(2) case with fifth pure rank four is impossible

**Scope.** Consider the real width-20 ordinary order-14 lower triangular chart with \(b_s\ne0,\ c_s=1,\ e_6=13,\ e_7=15,\ e_{11}=19\), \(C(2)\), and fifteen distinct singleton dirty labels in the actual terminal-zero \(q\)-band. The [marked mesh](../dirk14-width-twenty-marked-c2-fifteen-live-mesh/README.md) gives four literal joint-zero ghost axes \(K\), no clean nonterminal rows, and \(f_5\in\{3,4\}\). Here assume **only the \(f_5=4,\ F_5=K\) alternative**. The actual fourth and fifth proper dirty rows would have to occur at the same numerical clock, contrary to distinctness. This rules out this rank-four alternative, not the \(f_5=3\) case or width 20 in general.

Use the actual scalar/head laws from the [first-five calculation](../dirk14-width-twenty-marked-c2-fifteen-live-first-five/README.md#1-the-principal-dirty-array-proves-two-literal-zero-diagonals). In detail, let \(T\) be the **principal dirty array** in original order, with no RK-order assumption on that smaller matrix. Its dirty origin is the literal first row. Write \(Jp(x)=\int_0^x p\). Then
\[
 \begin{array}{ll}
 T p-Jp\in \mathbf w\mathcal P_1(c), &\deg p\le 5,\\
 T p-Jp\in \mathbf w\mathcal P_2(c), &\deg p\le 6,\\
 T\mathbf w,\ T(C\mathbf w)\in \mathbf w\mathcal P_2(c).
 \end{array}
\]
Here a scalar polynomial in an array expression is evaluated at the actual dirty clocks. These properties use \(AK\subset F_6\) and the genuine \(F_6,F_7\) head bands; \(\mathbf w\) is chosen zero on \(K\) and at the origin. Its values are nonzero at the first three proper dirty rows \(a,b,c\). The actual fourth and fifth proper dirty rows, with distinct nonzero clocks \(d,e\), are explicit by the principal-array commutator from the cited endpoint. Their head values are **not** assumed nonzero. None of the arithmetic below uses the fixed Lobatto numerator or positivity of the output weights.

## 1. The first four scalar primitives force an affine-constant branch

The three inputs \(p,xp,x^2p\), where \(p=xV\) and
\[
 V=(x-a)(x-b)(x-c)=x^3-sx^2+tx-u ,
\]
vanish through the third proper dirty row, and their actual \(T\)-images vanish also at the fourth by its zero diagonal. Thus the three values \(Jp,J[xp],J[x^2p]\) on \(a,b,c,d\) must respectively be \(\mathbf w\) times an affine, an affine, and a quadratic polynomial. Use the elementary linear operator \(L f=x^{-2}J[xf]\) on polynomials, meaning \(Lx^k=x^k/(k+2)\), and write \(F_k=L(x^kV)\), \(0\le k\le2\).

Let \(Q\) be the degree-at-most-two polynomial representing the reciprocally scaled values \(x_i^2/w_i\) at \(a,b,c\), up to common nonzero scale. Precisely, writing \(\operatorname{rem}_V\) for polynomial remainder, the conditions on \(Q\) are that \(\operatorname{rem}_V(QF_0)\) and \(\operatorname{rem}_V(QF_1)\) have zero quadratic coefficient. They are two independent linear equations: in the value coordinates of \(Q\), polynomial interpolation gives their coefficients \(F_k(x_i)/V'(x_i)\). If a combination of these two rows vanished, \(J[p(\alpha+\beta x)]\) would vanish at \(0,a,b,c\); its derivative vanishes there as well. These four double roots are impossible at degree at most six unless \(\alpha=\beta=0\). The same reasoning gives independence of the two affine value columns.

Choose \(Q\) to be 360 times the cross product of those two constraint rows in the coefficient basis \(1,x,x^2\); rescale \(\mathbf w\) accordingly. Put \(A_k=\operatorname{rem}_V(QF_k)\). The scalar laws then give at \(d\)
\[
                         d^2 F_k(d)=w_d A_k(d)\qquad(k=0,1,2).
\]
The affines \(A_0,A_1\) are independent, so \(G=[x]A_1\,F_0-[x]A_0\,F_1\) has constant pivot
\[
                      \Omega=[x]A_1\,A_0-[x]A_0\,A_1\ne0 .
\]
In particular no division by \(A_0(d)\) or \(w_d\) is needed. Since \(uV(d)\ne0\), the fourth clock is a common root of the two polynomials
\[
 R_1=\frac{F_1A_0-F_0A_1}{uV},
 \qquad
 R_2=\frac{F_2\Omega-GA_2}{uV}.
\]
The products in these divisions vanish modulo \(V\) by their defining residues. The exact arithmetic gives, with \(D=-\operatorname{disc}(V)\),
\[
\begin{aligned}
 E&=9s^2u-st^2-18tu,\\
 D&=4s^3u-s^2t^2-18stu+4t^3+27u^2,\\
 Z&=27s^3u-6s^2t^2-126stu+25t^3+216u^2,\\
 [x]A_0&=-uE/60,\qquad \Omega=u^2DZ/360,\\
 \operatorname{Res}_{2,3}(R_1,R_2)
            &=\frac{u^3 E^2 D^3 Z^2}{1185137049600000}.
\end{aligned}
\]
The indicated resultant is the fixed degree-\((2,3)\) Sylvester determinant. A common finite root kills it even if a specialized leading coefficient drops. The exactly known guards \(u,D,\Omega\ne0\) now force \(E=0\), i.e. \(A_0\) is constant and nonzero.

If \(s=0\), \(E=0\) gives \(t=0\), but \(R_1=3u^2 x/10\) then forces \(d=0\). Otherwise rescale all dirty clocks and the principal array by \(1/s\); the displayed scalar laws are preserved because each primitive rescales by \(1/s\), and no global order assertion for the rescaled array is required. In these scaled coordinates \(s=1\), \(t\ne0,1/2\), and
\[
 u=\frac{t^2}{9(1-2t)},\qquad
 R_1(x)=\frac{t^2(3t-1)(10t-3)((12t-3)x-t)}{3240(2t-1)^2}.
\]
Here \(3t-1,\ 10t-3,\ 16t-5\) are all nonzero by the specialized \(\Omega\). If \(4t-1=0\), the numerator at \(d\) cannot vanish; otherwise \(d=t/(12t-3)\). This handles the lower-degree branch explicitly rather than inferring a root from a generic leading term.

## 2. The actual head mark forces the fifth to reuse the fourth clock

Rescale \(\mathbf w\) again so that \(w_i=x_i^2F_0(x_i)\) at \(a,b,c,d\), using the nonzero constant \(A_0\). This statement is still valid if \(w_d=0\). Put \(V_4=(x-d)V\) and
\[
                         W_4=x^2F_0-\frac{x V_4}{5}.
\]
The highest terms cancel, so \(W_4\) has degree at most four and matches the actual \(\mathbf w\) at the origin and the first four proper dirty rows. The explicit fifth has no access to its own input. Thus the actual \(T(W_4-\mathbf w)\) is zero through that fifth row. The degree-four scalar law and \(T\mathbf w\in\mathbf w\mathcal P_2(c)\) imply \(JW_4=\mathbf w\) times a quadratic at all five proper rows. Likewise \(xV_4\) vanishes through the fourth and its actual \(T\)-image also vanishes at the fifth, so \(J[xV_4]=\mathbf w\) times an affine there.

Their multipliers are determined by the first three actual nonzero heads. In the polynomial ring modulo \(V\), \(F_0\) is invertible by \(QF_0\equiv A_0\ne0\). Let \(A,B\) be the degree-at-most-two remainders of \(L(V_4)/F_0\) and \(L(W_4/x)/F_0\), respectively; they equal the actual multipliers by uniqueness. Their cross comparison at the fifth forces \(L(W_4/x)(e)A(e)-L(V_4)(e)B(e)=0\), without division by the fifth head or either multiplier. The exact identity is
\[
 L(W_4/x)A-L(V_4)B
              =-V_4\,\frac{(12t-3)x-t}{18(16t-5)} .
\]
Since \(V_4(e)\ne0\), this says \(e=t/(12t-3)=d\), contradicting the original distinct dirty labels. All five comparisons are at actual chronologically available dirty inputs; no virtual row or additional moment is used.

## Replay

Both exact modes check the homogeneous identities, lower-degree guards, and final divided comparison. The fast mode uses a fixed Sylvester matrix and the modular inverse through \(Q/A_0\); the direct mode uses the rational polynomial resultant and Euclidean inverse of \(F_0\) modulo \(V\). The causal rank arguments are mathematical, not a new Lean-native theorem.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
