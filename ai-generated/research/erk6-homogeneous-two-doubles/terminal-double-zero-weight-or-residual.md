# Scalar homogeneous ERK6: neither the penultimate weight nor its residual can vanish

**Proposition.** Suppose a six-stage explicit tableau over an ordered field has scalar time-dependent homogeneous order six and clocks \((0,\operatorname{perm}(x,y,z),x,0)\), with \(0,x,y,z\) distinct. Then \(b_5\ne0\) and \(r_5\ne0\), where \(r=\mathbf b^\mathsf T A-\mathbf b^\mathsf T(I-C)\). Thus neither zero case can occur in the terminal-origin, penultimate-double branch. This conclusion does not exclude a tableau with both quantities nonzero.

Put \(s=x+y+z\). Four-clock quadrature gives \(xy+xz+yz=6(s-1)/5\) and \(xyz=3s/10-2/5\). The pair-path Gram formula, with singletons \(y,z\), is \(W_{ab}=m_a m_b+[L(a)+L(b)]/[2N'(a)N'(b)]\) off the diagonal, and the right side is \(2W_{aa}\) on the diagonal. Here \(W_{ab}\) sums \(b_i a_{ij}\) over unordered clock pairs at \(j<i\), \(m_a\) is the quadrature mass at \(a\), \(N=t(t-x)(t-y)(t-z)\), \(J_a=m_a N'(a)\), and \(L\) interpolates \(-J_a^2\) at \(y,z\).

For the double-\(x\) pole, the complement polynomial is \(E(v)=(1-xv)(1-yv)(1-zv)\). Substitution in the pole identity gives
\[
 720Q_x(u)/u=(u+1)(u+2)(u+11-6s). \tag{1}
\]
In particular the penultimate tail \(b_5+(B_1)_5u/x\) has one of these three roots. Its leading coefficient is nonzero by the full tall path.

## The weight cannot vanish

If \(b_5=0\), its root is zero, so \(s=11/6\). The three nonzero clocks are roots of
\[
 M(t)=60t^3-110t^2+60t-9.
\]
Now \(W_{xx}=0\), so \(L(a)=-J_a^2\) at every nonzero clock. For any distinct nonzero \(a,b,e\), Lagrange quadrature gives \(J_a=a^2/2-7a/12+5/36\). Thus \(W_{ab}=-(J_a-J_b)^2/[2N'(a)N'(b)]\), which simplifies to
\[
 W_{ab}=\frac{(2-3e)^2}{72ab(a-e)(b-e)}.
\]
Denote the three early nonzero clocks chronologically by \((a,b,e)\). The scalar monomial \(X_1^3\) uses only these three stages: the two origins contribute no \(X_1\), and the fifth stage has weight zero and cannot enter an earlier path. The only contributing path has weight \(W_{ab}W_{be}/m_b\), so its coefficient, including its clocks, is
\[
  \frac{abe\,W_{ab}W_{be}}{m_b}
  =-\frac{[(2-3a)(2-3e)]^2}{5184(a-e)^2J_b}.
\]
The denominator is nonzero: the clocks are distinct and \(J_b=(3b-1)(6b-5)/36\) shares no root with \(M\). The required coefficient is \(1/48\). Substitution of \(a+e=11/6-b,\ ae=3/(20b)\) and reduction modulo \(M\) gives the actual coefficient minus \(1/48\) as
\[
 -\frac{45470b^2-53790b+17991}{357696}.
\]
The numerator has positive leading coefficient and discriminant \(-378838980\), so the difference cannot vanish over an ordered field.

## The residual cannot vanish

If \(r_5=0\), the clock-fiber sums force \(r\) to live just on the two origins: \(r_6=-b_6\ne0\) and \(r_1=b_6\). With \(\mathbf q=A\mathbf c-C^2\mathbf1/2\), the identity \(r\mathbf q=0\) gives \(q_6=0\) because \(q_1=0\). The checked cubic-moment relation on the zero fiber is \(\sum_{c_i=0}(rA)_i=-2\sum_{c_i=0}b_iq_i\). Also \((rA)_6=0\) by strict triangularity. Therefore \((rA)_1=-b_6a_{61}=0\), so \(W_{00}=0\).

Write \(\Delta=10x^2-12x+3\), \(S=y+z=(12x^2-15x+4)/\Delta\), \(T=yz=(15x^2-20x+6)/(5\Delta)\), as in the general four-clock calculation. The value \(\Delta\) is nonzero by its quadrature equations. Using \(J_0=(3-2s)/60\) and the negative linear remainder of \(J_t^2\) modulo \(t^2-St+T\) for \(L\), the pair formula gives
\[
 W_{00}=\frac{U(x)}{72x^2(15x^2-20x+6)},\qquad
 U(x)=30x^4-120x^3+146x^2-66x+9.
\]
The denominator is nonzero because \(x,\Delta,T\ne0\), so \(U(x)=0\).

But \(r_5=0\) implies \((B_1)_5=(1-x)b_5\ne0\); its tail root is \(-x/(1-x)\). If this equals \(-1\) or \(-2\), then \(x=1/2\) or \(2/3\), and \(U(x)=-5/8\) or \(7/27\), respectively. Otherwise (1) gives \(-x/(1-x)=6s-11=M(x)/\Delta\). Clearing the paid denominators gives \(P(x)=0\) for \(P=-60x^4+180x^3-182x^2+72x-9=-M-2U\). Hence \(M(x)=0\). But \(U\bmod M=-(38x^2-42x+9)/12\), and reducing \(M\) by this quadratic gives \((486-900x)/361\). Their common root would have to be \(27/50\), where the quadratic is \(-3249/1250\ne0\). This excludes the residual-zero case.

Both arguments use symbolic rational identities, directly replayed in exact arithmetic. The only ordered-field step is the sign of the final quadratic in the first case. No modulo-prime tableau assumption is used.
