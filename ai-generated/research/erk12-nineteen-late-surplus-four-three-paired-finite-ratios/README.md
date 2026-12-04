# The whole equal-sixth/seventh chart has finitely many initial clock ratios

**Theorem.** In the remaining real 19-stage ERK12 aligned, late-surplus,
full-spread, one-escape four/three chart with \(c_6=c_7\), set
\(S=c_6/c_3\). For each ordered pair of proper fixed failures
\(\beta,\epsilon\) (forward abscissae), there is an explicitly
constructible **nonzero univariate polynomial** over
\(\mathbb Q(\beta,\epsilon)\) that every admissible \(S\) must satisfy.
Its degree is at most **3,628** if \(c_6=\beta\), and **1,872**
if \(c_4=\beta\). Thus the ratios with their two placements and
20 ordered failure pairs have at most **110,000 candidates** in
all, even counting nonreal roots. These are intentionally coarse
upper bounds, not a list of actual tableaux or a claim that any
candidate is real. In particular the entire initial clock tuple
\((c_3,c_4,c_5,c_6,c_7)\) is finite on this chart: \(c_3=\beta/S\)
in the first placement and \(\beta/2\) in the second.
The dirty clock \(c_2\), later abscissae and amplitudes are not
claimed finite here.

The essential observation is that the equations excluding the
[opposite orientation of the repeated pair](../erk12-nineteen-late-surplus-four-three-paired-first-donor/README.md)
apply even when its **second** member is the model. In that proof
the first-model assumption was used only to fix \(S\), *before*
the equations for the new model rows at 8 and 9 were formed.
In either orientation the model receives the same driving value
\(W_0(a)+W_1(a)P(a)\); the argument at the doubled pair subtracts
its two distinct amplitudes without prescribing either. Thus that
proof's two finite arithmetic obstructions provide nondegenerate
specializations of a pair of symbolic elimination tests, not an
exhaustion of the parameter \(S\).

## Two univariate determinants covering every physical value

Fix the failure pair and one placement. Work initially over
\(K(S)\), \(K=\mathbb Q(\beta,\epsilon)\). The cubic \(\rho\)
is over \(K\) as the complementary factor of the fixed polynomial.
Use \(a=2,b=S\) when \(c_6=\beta\), and \(a=S,b=2\) otherwise.
Keep precisely the equations and notation \(P,B,Q,Y_i,Z_i,K_{ij}\)
of the cited paired-root proof. Here \(y=x_8,\ X=x_9\) remain
first-class unknowns. Both are new model clocks; in particular
\(P(y)\ne0,\ X\ne b\).

1. Clear the common \(S\)-denominators identically in the four
   \(Y_i\) and the three \(Z_i\), using the common scalings below.
   Form the four nominal cubic resultants \(R_i(S,y)\) of
   \(Y_3\) with the three minors \(K_{ij}\) and their sum.
   In \(K[S,y]\) remove from each the primitive-in-\(y\)
   versions of \(P(y)^2 Q(y)\). The rational reasons for
   divisibility are the two distinct common model roots when
   \(P(y)=0\), and the common \(X-b\) at \(Q(y)=0\). The
   calculations at the reference specialization below certify
   the stated degrees, simplicity and coprimality generically.
   Gauss's lemma over \(K[S]\) then gives exact polynomial
   divisions with no \(S\)-denominators. The four resulting
   \(R'_i\) have degree at most ten in \(y\).
2. Form the polynomial quotients in \(X\) on dividing \(Y_3\)
   and the three \(K_{ij}\) by the monic \(X-b\); temporarily
   retain only the quotient. On the separate component \(Q(y)=0\)
   the remainders really vanish by the explicit \(Y_i(b,y)\)
   calculation. The four resulting \(H_i\) have degree at most
   two in \(X\). Because \(X\ne b\), all four \(H_i\) must
   vanish on any candidate in this component.

For \(r=(r_0,\ldots,r_3)\), write \(r[t]=\sum_{i=0}^3 t^i r_i\).
There exist explicit small integers \(t,u,t',u'\) such that both
of the following polynomials in \(S\) are **nonzero**:
\[
 \begin{split}
 E_{\rm reg}(S)&=\operatorname{Res}^{10,10}_{y}
                    \big(R'[t],R'[u]\big),\\
 E_{\rm col}(S)&=\operatorname{Res}^{2,16}_{y}
        \left(Q,\ \operatorname{Res}^{2,2}_{X}
                       \big(H[t'],H[u']\big)\right).
 \end{split}                                                       \tag{1}
\]
All resultants are homogeneous at the displayed degree caps,
including lower-degree specializations. Choose the first integer
quadruple in lexicographic order producing two nonzero determinants
at the reference value below; one can equivalently take the first
conjugate reference value at which the quadruple works.
Every candidate \(S\) annuls their product. Indeed at its actual
\(y\), the primitive version of \(P\) is nonzero. If the primitive
version of \(Q\) is nonzero, the four \(R'_i\) vanish there;
otherwise the four \(H_i\) have the actual common \(X\).
An \(S\) where a determinant coefficient or a leading coefficient
vanishes is not removed or divided out. Primitive factors are
taken only over \(K[S]\); in particular the argument does not
remove a content factor that could hide a possible ratio.

**Why nonzero?** For \(a=2\), take any of the previously checked
three roots of \(\rho(2s)+4\rho(s)=0,\ S_*=\beta/s\); for \(a=S\),
take either of the two previously checked non-1 roots of \(P-H\)
with \(s=\beta/2\). A reference point may be complex and need not
define a tableau. At each reference the 100-component exact
certificate proves that the four homogeneous \(R'_i\) share no
point of the projective line. There is a \(0\le t\le3\) making
\(R'[t]\) a nonzero form. At its at most ten projective zeros
at most thirty choices of \(u\) are bad, since at each the
coefficient polynomial in \(u\) is nonzero of degree at most
three. Thus \(0\le u\le30\) suffices. At each of the two
quadratic roots the four reduced \(H_i\) have no common projective
zero. We can choose one \(0\le t'\le6\) making the chosen form
nonzero at both components and one \(0\le u'\le12\) avoiding
all at most four projective zeros of these forms. The inner
resultant is nonzero at both roots. The outer quadratic has
full leading coefficient at the reference, so even a smaller
inner \(y\)-degree cannot create a simultaneous zero at infinity.
The cited checks include every genuine divisor in these
specializations; both integers in (1) can therefore be chosen
before applying them to the indeterminate \(S\). This proves
finiteness without inferring real nonexistence from an isolated
finite-field specialization.

## An explicit degree budget

For reproducibility the following common clearing uses no
vanishing divisor at an admissible real \(S\). Write \(P=P_*/W\).
When \(a=2,b=S\), use \(W=S^3\rho(\beta/S)\) and
\(P_*(X)=\sum_{i=0}^3 \rho_i\beta^i S^{3-i}X^i\).
When \(a=S,b=2\), simply use \(W=1,P_*=P\), independent of \(S\).
Write \(p_a=P_*(a),p_b=P_*(b),\ d=(a-1)p_a\), and put
\[
 \begin{split}
 l_*&=(X-1)[p_aW_1(a)+W W_0(a)],\\
 B_*&=[dW K_0+(dK_1-l_*)P_*]/J_2,\qquad
 U=dW_0(b),\ U_0=l_*(b)-dW_1(b),\ U_1=J_2(b).
 \end{split}
\]
Thus \(l=l_*/d,\ B=B_*/(dW)\). Let \(\Delta=(a-1)(b-1)(a-b)\),
\(D_0=\Delta p_a U\), and \(\Lambda_i\) be \(\Delta\) times the
cardinal quadratic at \(i=1,a,b\). For each scalar input \(N\) of
the previous proof, \(I=\int N\), use
\[
 \begin{split}
 c_0 &=-I(1)\Lambda_1 p_aU-W I(a)\Lambda_a U-I(b)U_0\Lambda_b p_a,\\
 c_1 &=-I(b)U_1\Lambda_b p_a,\quad
 D_*=[-D_0 W I-P_*c_0-c_1 B_*]/J,\\
 \widehat Y&=\frac{D_0 W P_*(y) I(X)+
 P_*(X)[c_0(X)P_*(y)+c_1(X)B_*(y)+J(X)D_*(y)]}{J_2(X)(X-y)},\\
 \widehat Z_i&=[W y^{i+1}-P_*(y)]/(y-1).
 \end{split}
\]
Each indicated polynomial division is exact by interpolation.
These scalings are common across all four inputs, so they preserve
line membership. Take the primitive part of
\([B_*(y)p_b-P_*(y)B_*(b)]/(y-b)\) for \(Q\) in (1).
The only nonconstant scalar denominators used in this construction
are formed from distinct \(1,a,b\), the nonzero \(W,p_a,p_b\),
and \(W_0(b)\ne0\). They are nonzero at real candidates and at
the checked reference choices.

Here are upper bounds on degrees in \(S\), in the two placements.
They use only addition of polynomial degrees under multiplication,
maxima under addition, and the fact that exact polynomial division
cannot increase degree in the coefficient variable.
\[
\begin{array}{c|rrrrrrrrrrr}
 &l_*&B_*&D_0&c_0&c_1&D_*&\widehat Y&K_{ij}& R_i&Q&H_i\\ \hline
 a=2&3&7&13&17&14&21&25&28&159&13&30\\
 a=S&5&5&9&13&7&13&14&14&84&5&14
\end{array}
\]
The last column allows a rise of two when taking a generic
quotient by \(X-S\) before imposing the zero remainder. Each
\(H_i\) still has \(y\)-degree at most four. Thus if the last
three degree bounds of a row are \(r,q,h\), the two degrees in
(1) are at most \(20r\) and \(16q+2(4h)\). These are
\(3180+448=3628\) and \(1680+192=1872\), respectively.
The small accompanying replay independently calculates the common
degree ledger. The paired-first-donor input provides the exact
nondegenerate reference checks. This is a finite family of
necessary **abscissa** ratios, not an exclusion, an exact count
of methods, or a Lean-native endpoint.
