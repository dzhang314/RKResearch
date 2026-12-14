# The terminal double of a scalar homogeneous ERK6 two-double candidate is nonconsecutive

**Theorem.** Over an ordered field, a six-stage explicit tableau of scalar time-dependent homogeneous order six with four distinct clocks and two doubles cannot end at two equal clocks. This uses neither the fixed-clock-1 exclusion nor the prior terminal-singleton theorem. The last two equal clocks would be the nonzero double \(x\), because \(c_1=0\) already and a triple is not in scope.

Use the pair-path formula of the [terminal-singleton argument](origin-double.md#one-invariant-for-all-orders-of-these-clocks): \(W_{ab}\) sums \(b_i a_{ij}\) over \(j<i\) with unordered clocks \(a,b\), \(m_a\) is the quadrature mass at \(a\), and \(S_{aa}=2 W_{aa}, S_{ab}=W_{ab}\) off the diagonal. Thus \(S_{ab}=m_a m_b+[L(a)+L(b)]/[2 N'(a)N'(b)]\), where \(N\) is the vanishing quartic and \(L\) interpolates \(-[m_a N'(a)]^2\) at the two singleton clocks. As both \(x\)'s would be stages 5 and 6, the entire \(x\)-fiber adjoint weight is the single \(x\)-to-\(x\) edge, so
\[
 W_{xx}=(B_1)_5=m_x(1-x). \tag{1}
\]

Write the other nonzero clocks as \(y,z\) and \(s=x+y+z\). Quadrature on \(N\) and \(tN\) gives \(xy+xz+yz=6(s-1)/5\), \(xyz=3s/10-2/5\). Solving for \(S=y+z,T=yz\) gives
\[
 \Delta=10x^2-12x+3,\quad S=(12x^2-15x+4)/\Delta,\quad
 T=(15x^2-20x+6)/(5\Delta). \tag{2}
\]
If \(\Delta=0\), Cramer's relation gives \(12x^2-15x+4=0\), then \(x=2/3\) by \(5(12x^2-15x+4)-6\Delta=2-3x\), contrary to \(\Delta=-5/9\). For \(a\ne0\), put \(J_a=m_a N'(a)=1/4-(s-a)/3+(6(s-1)/5-sa+a^2)/2\), using Lagrange quadrature; \(J_0=(3-2s)/60\). These are the only input moments.

One tail calculation handles both cases below. Suppose an early repeat ends at stage 4 with the two later clocks both \(x\). At a finite pole \(e\) or the origin pole at infinity, its outgoing quadratic tail has highest-to-constant coefficient ratio \(W_{xx}a_{54}/[b_4(e-x)^2]\), with \(e=0\) at infinity. If \(f=720Q_e/u\), the remaining transfer or incoming factor in \(f\) is linear. Since \(f\) is a monic cubic, if its constant is nonzero, the root of that linear factor must be
\[
 \lambda=-\frac{f(0)}{720(e-x)^2 A G a},\qquad
 A=b_4a_{43},\quad G=a_{32},\quad a=c_2. \tag{3}
\]
Indeed \(W_{xx}a_{54}a_{43}a_{32}a_{21}=1/720\) by the full tall path, and \(a_{21}=a\). The common pole product has the claimed degrees from \(Q_e/u\) after the usual \(u\) transfer and \(1+u\) factors. Formula (3) is used only when these divisibilities and the nonzero constant have been verified.

## The origin is the other double

Here \(L\) is the negative linear remainder of \(J_t^2\bmod(t^2-St+T)\). If \(D_4=50x^4-120x^3+105x^2-40x+6=5\Delta(x-y)(x-z)\), substitution into (1) gives
\[
 W_{xx}-m_x(1-x)=-\frac{60x^3-116x^2+66x-9}{72x^2D_4}. \tag{4}
\]
Thus \(M_3(x)=60x^3-116x^2+66x-9=0\). Its reduction has no root modulo 13 and is cubic, hence \(M_3\) is irreducible over \(\mathbb Q\).

If the second origin is at stage 3, the clocks are \(0,y,0,z,x,x\) after naming the singletons; the adjoint weight of the last early singleton \(z\) gives \(A=m_z(1-z)-W_{xz}=0\). If the second origin is at stage 4, the clocks are \(0,y,z,0,x,x\); the same \(A\) is \(b_4a_{43}\), and \(G=W_{yz}/m_z\). The infinity pole has one linear transfer after removing \(u(u+1)\) and a quadratic tail, so apply (3) with \(a=y,e=0\). The constant of \(f\) is nonzero: its reduction in \(\mathbb Q[x]/M_3\) is \(-66x^2+66x-9\). The formulas in (2) put \(y,z\) in the degree-two quotient \(K[Y]/(Y^2-SY+T)\) over \(K=\mathbb Q[x]/M_3\) with \(y=Y,z=S-Y\). The two alleged zero quantities \(A\) and \(f(\lambda)\) have respective norms \(12x^2+6x+3,\ 11x+4\) modulo 13, with all denominators checked invertible in that calculation. The companion script independently checked the unreduced symbolic identity (4) and both modular norms.

## Both doubles are nonzero

Let \(y\) be the other double and \(z\) the singleton (the origin is now singleton). Since \(L(t)=-J_0^2+(J_0^2-J_z^2)t/z\), equation (1) gives
\[
 F=z\{J_x^2-J_0^2-2(1-x)J_xN'(x)\}+x(J_0^2-J_z^2)=0. \tag{5}
\]
The resultant of \(900\Delta^2 F\) and \(5\Delta(z^2-Sz+T)\), with respect to \(z\), is \(625 x^2\Delta^3(15x^2-20x+6)D_4P_8(x)\), where
\[
 P_8(x)=17100x^8-84840x^7+181000x^6-216972x^5+160002x^4-74424x^3+21348x^2-3456x+243.
\]
The other factors are nonzero by (2) and the distinct nonzero nodes. The monic reduction of \(P_8\) modulo 7 is \(x^8-x^6-3x^4+2x^2-2x+2\); the fourth Frobenius iterate of \(x\) is \(-x^7-2x^6-x^5-2x^4+x^3+x^2+3x\) with gcd 1 after subtracting \(x\), and the eighth is \(x\). Thus \(P_8\) is irreducible. In \(\mathbb Q[x]/P_8\), the remainder of (5) modulo \(z^2-Sz+T\) has nonzero linear coefficient (checked modulo 7), recovering \(z\) uniquely as the negative constant divided by the linear coefficient.

If \(z\) is the first early nonzero clock (stage 2), \(W_{0z}=m_z z\). If it is last early (stage 4), \(A=m_z(1-z)-W_{xz}=0\). If it is in the middle, the clocks are \(0,y,z,y,x,x\), and \(G=z-W_{0z}/m_z\) and \(A=b_4a_{43}=m_z(1-z)-W_{xz}\). The \(y\)-pole has one linear transfer after the universal factors and one quadratic tail, so use (3) with \(a=e=y\). In the three cases the alleged zero quantities \(W_{0z}-m_z z,\ A,\ f(\lambda)\), respectively, have these nonzero reductions modulo 7 in ascending coefficient order:
\[
 (6,0,5,1,6,6,0,2),\quad (1,1,3,3,1,2,4,5),\quad (4,1,6,3,2,2,1,6).
\]
The [companion checker](consecutive-check.py) verifies the resultant, irreducibility, and all divisions before evaluating these expressions. A nonzero reduction certifies nonvanishing in characteristic zero because the checked operations and their inverses reduce at the chosen prime. This is not an assertion about actual tableaux in those finite characteristics.
