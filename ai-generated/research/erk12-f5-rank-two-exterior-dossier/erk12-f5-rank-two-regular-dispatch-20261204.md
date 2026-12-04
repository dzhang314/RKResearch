# The third honest row excludes the regular rank-two F5 sheet

**Scope.** This is an exact obstruction over the reals for one exterior width-19 construction, not a stage-count bound for arbitrary ERK methods. Keep the five-row classical RK4 dense-three head, the first rough row, the eleven pairwise distinct honest reflected clocks away from 0 and 1 with nonzero scores, the physically late same-clock mirror of opposite score, and the retained reflected-zero row of nonzero score. The only scored old head is the scalar origin. Write \(T=1-c\), \(K(T)=T(T-1)\), \(Q=K^2\), \(Jg(T)=\int_T^1 g(S)\,dS\). Use the same strict causal compensated base \(B\), evaluation \(E\), rough index \(r\), rough clock \(a\), and terminal \(w\) as in the rank-two escape gate. The actual grade-four identity is
\[
    BEQ'=-EQ+Q(a)e_r.
\]
The genuinely second primitive \(U=BEK-EJK+JK(a)e_r\) is independent of \(L=Be_r\). No rank-one forward formula for \(BEK\) and no canonical adjoint are assumed.

The honest cofactor space used here is
\[
       \left\{\,\left.\frac{R\,f}{K P'}\right|_{\rm honest}:\ f\in \mathbb R[T]_{\le3}\,\right\},
       \qquad
       P(T)=\prod_{i=1}^{11}(T-T_i),\qquad 0\ne R,\ \deg R\le2 .
\]
The obstruction is for a **regular cofactor**, \(\gcd(R,pP)=1\), where \(p=(1-T)k_5\) and \(k_5=(2T-1)(66T^4-132T^3+84T^2-18T+1)\) is the five-node Jacobi factor for weight \(T(1-T)\) on \([0,1]\). This includes regular degree drops. It does not assume an honest clock cannot itself be a Jacobi node. A root shared by \(R\) with \(p\) or \(P\) changes the transfer and is not excluded here.

## 1. Transfer identities needed at the first three honest rows

The rank-two escape argument supplies \(TU=(\alpha+\beta T)L\), \(\alpha\ne0\), \(L_w=0\). Both primitive directions have actual signed marked moments zero through six and zero cross-products through one. The underlying orders are at most \(5+6+1=12\) for the marks and \(5+5+1+1=12\) for the cross-products: expand each primitive error before using the corresponding original one- or two-child rooted condition. It also supplies the four-dimensional honest annihilator of \(S_7\), the space of compensated rooted profiles through size seven. In particular \(L,TL\in S_7\). A polynomial equality \(RX/K=Z\) on the honest clocks for \(X\in S_7\) has \(\deg Z\le6\), by the four elementary residue identities for \(P\).

For clarity, the cofactor-space condition above is also available outside the branch where \(M=-2(D_1+a\nu)/a^2\ne0\). The literal marked identities of the no-canonical-adjoints argument give \(MP_3\) if \(M\ne0\), and \((D_0+\nu)P_3\) if \(M=0,D_0+\nu\ne0\). These numerators have degree at most two by the actual short profiles through size ten. In the remaining case use \(\nu,T\nu,T^2\nu,D_2,TD_2\); if \(D_2\) is nonconstant affine in \(\nu\), the true \(T^2D_2\) gives the fourth shift and the degree bound. If it is proportional, use a nonaffine \(D_3\) or \(N=\nu B\), forced by the last-three-honest-column veto in the first-adjoint dispatcher. In either nonaffine case the five rows \(\nu,T\nu,T^2\nu,D,TD\) lie in the four-dimensional annihilator. After multiplication by \(KP'\), their numerators are \(n,Tn,T^2 n,d,Td\) with \(\deg n\le3,\deg d\le4\). A dependence has form \(A_2 n+B_1 d=0\). Divide by \(R=\gcd(n,d)\): the remaining \(n\)-quotient has degree at most one, and the \(d\)-quotient at most two. Nonaffineness, \(\deg n\le3,\deg d\le4\), imply \(\deg R\le2\). The four-dimensional span after division is exactly \(\mathbb R[T]_{\le3}\). The degree bound for \(N\) follows by applying \(B\) to the actual short inputs through size eight, using \(\nu S_9=0\). This argument uses the nonaffine row rank and not the rank-one hypothesis on \(BEK\).

### Scalar shape, including degree drops

Since \(L,TL\in S_7\), \(R L=K\varphi\) with \(\deg\varphi\le5\) on the honest clocks. Testing the marked \(L\) moments with \(R\mathbb R[T]_{\le4}\) and ordinary scalar exactness gives the positive Jacobi inner product for \(\varphi\), and hence \(\varphi=A_* k_5\), \(A_*\ne0\). The short source \(U+EJK\in S_6\) now gives \(R(0)=6\alpha A_*\): multiply \(R(U+EJK)/K\) by \(T\), use \(JK/(T(T-1))=-T/3+1/6+1/(6T)\), and evaluate the resulting polynomial identity at zero. There are eleven honest clocks and the polynomial degrees are at most seven, so this operation is an identity, not extrapolation from small data.

Set \(V=U-\beta L\). Its marked moments vanish through seven and its marked squares through three, because \(TV=\alpha L\). On honest clocks \(R V=-R(0)p/6\). The unmarked test of \(RV\) gives \(V_w=1/6-1/(252\lambda_w)\) by \(\int_0^1p=-1/42\). The actual moment of \(V(RV+R(0)p/6)\) vanishes; every nonterminal summand is zero, while the terminal term is \(\lambda_w R(0)V_w(V_w-1/6)\). Thus
\[
        U_w=V_w=L_w=0,\qquad \lambda_w=1/42 .
\]
This endpoint deduction need not assume regularity.

Let the polynomial \(H_2\) of degree at most two interpolate \(\lambda_i V_iP'(T_i)\) on the eleven honest clocks; its degree is from the eight vanishing \(V\) moments including the zeroth. For \(d=\deg R\) use marked squares \(j=0,\ldots,d-1\), or none if \(d=0\). They say that the sum of residues at the roots of \(P\) of \(T^j H_2p/(RP)\) is zero. There is no residue at infinity. Coprimality allows the corresponding sums at the roots of \(R\) to be taken with the remainder of \(H_2p/P\) modulo \(R\). The first \(d\) coefficients at infinity of that remainder divided by \(R\) determine it, so they force \(R\mid H_2\), even when \(R\) has a repeated root. Therefore for a polynomial \(q\) with \(\deg q\le2-d\),
\[
                 \lambda_i p(T_i)P'(T_i)=R(T_i)^2 q(T_i).
\]
The factor \(q\) incorporates the nonzero normalization. If \(d=2\) it is a nonzero constant, which rules out honest Jacobi coincidences. For \(d=1,0\), an honest Jacobi coincidence is not discarded: it must also be a root of \(q\). In particular, this relation is used without dividing by \(p(T_i)\).

Here is the exact comparison used for both transfers. For \(F=f/R\) with \(\deg f\le13\), interpolate \(F\) by a polynomial \(I_F\) of degree at most six at the seven Lobatto nodes (regularity makes all evaluations defined). Then \(f-RI_F=T p\,h\) with \(\deg h\le6\). The difference between the actual sum and Lobatto on \(F-I_F\) is an honest sum with numerator \(TRqh\) over \(P'\), of degree at most nine. It vanishes. The contribution at each scalar endpoint of \(F-I_F\) is zero by interpolation; ordinary exactness treats \(I_F\). This works even if \(p(T_i)=0\) at an honest site because the spectral formula was multiplied, not divided.

### Two distinct actual inputs

From the rank cap, applied to \(W=BE(TQ)'+E(TQ)-aQ(a)e_r\) and its first mark, \(W\) and \(TW\) lie in \(\operatorname{span}\{L,TL\}\). The other seven independent directions are \(E(K\mathbb R[T]_{\le4}),e_r,U+EJK\): positivity separates their polynomial parts from the marked defects, and \(JK(0)\ne0\) separates \(U+EJK\) from the first six. Since \(L\) has at least eight nonzero distinct honest clocks by its seven marked moments, \(W\) is a constant multiple of \(L\). At the first honest clock \(b\) its coefficient is \(Q(a)+(a-b)Q'(a)\).

First, take the **actual** input \(L\in S_6\). For \(X=BL\in S_7\) the five original marked identities on \(L\) give \(\sum_i\lambda_i T_i^j X_i=0\) for \(j=1,\ldots,5\). Compare \(T^jK Z/R\) with the same Lobatto rule; its numerator degree is at most thirteen. Both endpoint summands are zero. The five-by-five Vandermonde in the interior nodes gives \(Z=k_5\ell\), \(\deg\ell\le1\). Hence for some \(\omega\),
\[
                         (BL)_i=\omega(T_i-b)L_i
\]
at every honest site, including any honest Jacobi node.

Second, for \(g\in(1-T)\mathbb R[T]_{\le4}\), the actual input in \(S_6\) is \(Eg-6g(0)U-g(a)e_r\); it has zero rough component. Use \(U+EJK\in S_6\) and the endpoint-zero polynomial correction to see membership. For its output \(X\) the same five actual adjoints give \(\sum_i\lambda_i T_i^j X_i=\int_0^1 T^j Jg(T)\,dT\). The right side is ordinary scalar quadrature, of degree at most eleven. Thus \(T Z-RJg/(T-1)=k_5 s_2\) with \(\deg s_2\le2\). The constant coefficient of \(s_2\) is \(-R(0)Jg(0)\), so on honest rows
\[
                  X_i=Jg(T_i)-6Jg(0)U_i+(u+vT_i)L_i .
\]
The identities for \(BL\) are a different input; they do not follow from this augmented polynomial family.

## 2. Three honest rows, with no division by the third \(L\) value

Write \(b,x,y\) for their reflected clocks, in physical order, and \(C_i=-Q'(a)L_i\). This is a scalar at one site, not a diagonal matrix. Here \(Q'(a)\ne0\) follows from the first honest equation \(C_b=Q(b)\ne0\). The literal first two pure-row equations determine
\[
 B_{xb}=(b-x)Q(x)/Q(b),\qquad C_x=Q(x)+Q'(b)B_{xb}.
\]
The actual \(BL\) formula forces \(C_x\ne0\) because \(B_{xb}C_b=(b-x)Q(x)\ne0\). Then \(\omega=-Q(x)/C_x\). Thus neither \(b\) nor \(x\) can be a Jacobi node; \(y\) still may be one on a regular degree drop, in which case \(C_y=0\).

The \(K\)-equations set \(r(t)=\beta'+\alpha'/t\), where \(\alpha'=-\alpha/Q'(a)\ne0\), by the two values
\[
 r(b)=-JK(b)/C_b,\qquad r(x)=(B_{xb}K(b)-JK(x))/C_x .
\]
On honest rows \(U_i=C_i(r(T_i)-e/2)\), \(e=1/(2a-1)\). The third coefficients \(B_{yb},B_{yx}\) are determined by \(\sum B_{yi}Q'(T_i)=C_y-Q(y)\), \(\sum B_{yi}K(T_i)=JK(y)+r(y)C_y\), where the sums are over \(b,x\). The determinant is \(4(b-x)K(b)K(x)\ne0\). In particular the **BL gate**
\[
 C_b B_{yb}+C_x B_{yx}+(y-b)C_y Q(x)/C_x=0
\]
is an affine equation in the unknown \(C_y\). The additional pure equation from \(W\) gives
\[
 D_y C_y=N_y,\qquad D_y=b-\kappa-\mu r(y),\quad
 N_y=(y-\kappa)Q(y)+\mu JK(y),
 \quad \kappa=[5(b+x)-3]/4,\quad \mu=2\kappa-5bx .
\]
This follows by interpolating \((TQ)'=\kappa Q'+\mu K\) at the two earlier clocks. In particular it is valid at either collapsed pivot; no inverse of the \(Q',(TQ)'\) pair is used.

For any \(g\) whose modified input vanishes at \(b,x\), chronological strictness gives \(X_b=X_x=X_y=0\). At \(b,x\) one may divide by \(C_b,C_x\) to solve the affine output correction. At \(y\) evaluate it **without** dividing by \(C_y\). With \(P_3(T)=(T-b)(T-x)(T-y)\), the resulting necessary equality is
\[
  G_g\coloneqq C_y\left[
     \frac{Jg(b)}{C_bP_3'(b)}
     +\frac{Jg(x)}{C_xP_3'(x)}
     +\frac{6\alpha'Jg(0)}{P_3(0)}
   \right]+\frac{Jg(y)}{P_3'(y)}=0.
\]
For \(C_y\ne0\) it is the usual second divided difference times \(C_y\). For \(C_y=0\), \(U_y=L_y=0\), and the literal necessary condition is \(Jg(y)=0\), exactly the same cleared identity. No sufficiency of these equations is asserted.

Use \(g_1=T^2(T-1)(T-b)(T-x)\). Also normalize the cofactor by \(\widetilde R=R/(-Q'(a)A_*)\). It is the unique polynomial of degree at most two with values \(6\alpha'\) at \(0\), \(K(b)k_5(b)/C_b\) at \(b\), and \(K(x)k_5(x)/C_x\) at \(x\). The extra third relation \(C_y\widetilde R(y)=K(y)k_5(y)\) is valid including \(C_y=0\).

## 3. Exact complete finite dispatcher

Run `python3 erk12-f5-rank-two-regular-dispatch-20261204.py` with SymPy. It asserts every factorization up to a nonzero rational constant, exact subresultant identities in the polynomial ring, and all specialized gcds over their rational number fields. There are three disjoint cases.

- **\(\mu\ne0,D_y\ne0\).** Substitute \(C_y=N_y/D_y\). After removing only endpoint or collision factors, \(G_{g_1}\) and the BL gate are both quadratics in \(y\). Their resultant has, beyond the forbidden factors, a linear factor \(E=(b^2+2b-2)x-b(2b-1)\) and a factor \(H\) quartic in \(x\). At \(E=0\) the denominator \(b^2+2b-2\) cannot vanish, being coprime to \(b(2b-1)\). The specialized linear subresultant forces \(y=x\), except for factors already making \(C_x=0\) or \(\mu=0\). At \(H=0\) write that subresultant as \(\ell y+\ell_0\). If \(\ell\ne0\), a literal polynomial divisibility by \(H\) forces \(D_y=0\). If \(\ell=0\), the resultant of \(H,\ell\) leaves six possible proper \(b\)-factors. The corresponding common gcds of \(H,\ell,\ell_0\) in \(x\), for factors \(2b-1,3b+2,5b-3,5b-2,b^2+2b-2,5b^2+4b-4\), are \(1,x-1,x,x-1,1,x-(5b-4)/6\). The last makes \(C_x=0\).
- **\(\mu\ne0,D_y=0\).** Do not divide by \(D_y\). Its vanishing fixes \(y=\mu\alpha'/(b-\kappa-\mu\beta')\), with nonzero numerator and hence nonzero denominator. The numerator of \(N_y\) becomes \(H\) times forbidden \(y=1,b,x\) factors and the old guards. Keep \(C_y\) free. The determinant of the two affine equations \(G_{g_1}=0\), BL \(=0\) in \(C_y\) gives one more polynomial; its resultant with \(H\) leaves only eight proper \(b\)-factors. Over \(b+1,2b-1,3b+2,5b-2,2b+3,5b-3,b^2+2b-2,5b^2+4b-4\), the respective \(x\)-gcds are \(1,1,x-1,x-1,x-b,x,1,(x-(5b-4)/6)^3\). None permits a valid clock.
- **\(\mu=0\).** At \(b=1/2\) the value of \(\mu\) is \(-1/4\), for every \(x\), so only now set \(x=(5b-3)/(10b-5)\). Then \(D_y=b-\kappa=-b(b-1)/(2(2b-1))\ne0\). BL is redundant with \(G_{g_1}\) on this branch. The resultant of the cleared first augmented gate and the cleared normalized cofactor equation has five forbidden linear factors and one degree-22 factor. The second augmented input is the unique cubic \(g_e\) vanishing at \(1\), taking \(1\) at \(0\), and taking \(6U_b,6U_x\) at \(b,x\). The coefficient of \(e\) in its cleared third equation is \((36-72b)/(b^2-b)\) times the cleared \(G_{g_1}\). Thus its constant term alone must vanish. The resultant of that constant equation and \(G_{g_1}\) is **coprime to the degree-22 factor**, the primary exact veto. As a cross-check, a Sturm count finds exactly six real roots of the degree-22 factor, each in its own pinned rational interval; the linear subresultant's \(y\)-coefficient is coprime with that factor, so each has a unique algebraic \(y\). No floating tolerance or sampling enters the exclusion.

These cases exhaust the regular sheet, even when the quadratic interpolant drops degree or the third honest clock is an allowed Jacobi coincidence. The scalar closure takes place by the third honest row; no later fit, no positivity of the output weights and no optimization is involved.

### Relation to the constructive checks

The earlier outward-verified moving scaffold (`erk12-f5-rank-two-moving-clock-scaffold-20261204.py`) solves **only** the augmented polynomial constraints, through its fourth honest clock, with two viable fifth clock choices in that subsystem. It fails the independently derived third \(BL\) equation, and does not define an order-twelve tableau or even a complete physical bank. At that scaffold the actual normalized third \(L\) read is in \((0.17392659,0.17392660)\), while the required value lies in \((-0.02367705,-0.02367704)\). Both the scaffold and its veto (`erk12-f5-rank-two-moving-BL-veto-20261204.py`) are retained as optional cross-checks of the distinction, not as ingredients in the variable-mesh exclusion. The earlier fixed \(b=1/5\) enumeration is superseded by the exact dispatcher.
