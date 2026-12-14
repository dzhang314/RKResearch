# A scalar homogeneous ERK6 two-double candidate has no clock 1

**Theorem.** A six-stage explicit tableau over an ordered field satisfying scalar time-dependent homogeneous order six cannot have four distinct abscissae, two doubled, and contain the abscissa 1. The [terminal-singleton theorem](origin-double.md) eliminates a terminal singleton. The proof below covers all possible terminal doubles; it does not use the independent consecutive-repeat exclusion for general nodes.

Use the notation of the checked fixed-clock scalar pole proof: \(B_j=\mathbf b^\mathsf{T}\!A^j,\ T=A+C,\ r=B_1-B_0(I-C),\ \mathbf q=A\mathbf c-\tfrac12 C^2\mathbf1\). The tall condition pays \(b_6\prod_{i=1}^5 a_{i+1,i}=1/720\). We use the checked low-order homogeneous identities: \(r\ne0\), \(r\) annihilates clock vectors, \(B_1\mathbf q=r\mathbf q=0\), \(B_0\mathbf q=B_0C\mathbf q=0\), \(B_0C^2\mathbf q=-\epsilon,\ B_0 C^3\mathbf q=\beta\), and \(rT\) on \(\mathbf1,\mathbf c,C^2\mathbf1,C^3\mathbf1,\mathbf q\) gives \(0,0,2\epsilon,-2\beta,-3\epsilon\), respectively. Also \(B_1 C^j\mathbf1=1/((j+1)(j+2))\) for \(0\le j\le4\). Let \(W_{ab}\) be the aggregate of \(b_i a_{ij}\) over \(j<i\) with unordered clocks \(a,b\), and \(m_a\) the total weight at clock \(a\).

## Shared calculations

The support is \(0,x,y,1\), with \(x+y=1,\ xy=1/5\), from the two quadrature moments of the vanishing quartic. Its masses are \(m_0=m_1=1/12,\ m_x=m_y=5/12\). In particular \(x,y\notin\mathbb Q\). These letters \(x,y\) always designate the two interior clocks except when the terminal clock is 0, where we explicitly use \(c\) for the other double (possibly 1).

The quadratic path Gram calculation in the previous terminal-singleton proof gives
\[
 (2\ \text{if }a=b,\ 1\ \text{otherwise})\,W_{ab}
 =m_a m_b+\frac{L(a)+L(b)}{2N'(a)N'(b)},\qquad
 N(t)=t(t-1)(t-x)(t-y), \tag{1}
\]
where \(L\) interpolates \(-[m_a N'(a)]^2\) at the two singleton clocks \(a\). All later checks use this same formula.

The cubic \((t-1)(t-x)(t-y)\) gives
\[
 \beta+2\epsilon=-\frac15\sum_{c_i=0}b_i q_i,\qquad
 \sum_{c_i=0}(rA)_i=-2\sum_{c_i=0}b_i q_i. \tag{2}
\]
The second relation uses \(rA\) on clock vectors equal to \(rT\). In particular, \((rA)_1=0\) at a singleton origin. If \(\epsilon=\beta=0\), then \(\mathbf q\) is not a cubic clock vector: a representative would be \(t\) times a quadratic, and the three zero moments with \(1,t,t^2\) yield the shifted Gram determinant \(1/43200\), contradicting \(q_2\ne0\). Thus \(\ker r=\operatorname{span}(\mathbf1,\mathbf c,C^2\mathbf1,C^3\mathbf1,\mathbf q)\) is \(T\)-invariant. When \(r\) is supported on only one fiber, it is also \(C\)-invariant, and hence contradicts \(A^5\mathbf1\ne0\).

At the pole of a double \(d\), use the existing factorization of \(720 Q_d(u)/u\) into the incoming polynomial normalized by its universal \(1+u\) factor, the transfer with its first \(u\) removed, and the outgoing tail. At a finite pole with first and last copies \(i,j\), these have degrees \(i-2,j-i-1,6-j\). A penultimate tail at clock \(d\) with terminal clock \(c\ne d\) is \(b_5+(B_1)_5u/(d-c)\). At infinity use denominator \(-c_j\) for every later nonzero clock, and the \(1+u\) factor comes from the transfer itself. As before, all maximum-degree terms are paid by the adjacent path. For a singleton, the same factorization gives its outgoing tail as a divisor of \(Q_d(u)\). The checker uses \(720Q_d= \sum_{j=2}^6(720/j!)[z^{6-j}]E_d(z)\prod_{h=2}^{j-1}(u+h)\).

## Terminal clock 1

If the other double is the origin, \(r\) lives on the origin alone, since \(r_6=0\). At its second occurrence \(\ell\), \(r\mathbf q=0\) gives \(q_\ell=0\). By (2), \((rA)_1=0\) because \(rA\) is supported strictly before \(\ell\). This forces \(a_{\ell1}=0\), but (1) gives \(W_{00}=b_\ell a_{\ell1}=-1/72\).

If the other double is \(x\), \(r\) lives on the \(x\)-fiber and the origin is singleton. Equation (2) gives \(\beta=-2\epsilon\) and \((rA)_1=0\); \(\epsilon\ne0\) by the invariant-space argument. Thus \(rA\) kills 1 and the clock but not its square, and must see all three nonzero clocks before the last \(x\). This puts that last \(x\) at stage 5. Its tail root is 2: the polynomial at \(x\) is \((u-2)(u-1)^2\), and root 1 would force \(r_5=0\). For the first \(x\) at stage \(i\), its incoming polynomial is therefore \((1+u)(1-u)^{i-2}\) with constant 1. Because \((rA)_1=0\) and the origin is singleton, \(a_{i1}=W_{0x}/m_x=(1-2x)/3\). This contradicts \(a_{i1}=x\) if \(i=2\), or the highest incoming coefficient \(a_{i1}=x^2/c_2\) if \(i=3\). At \(i=4\), the difference of the stage-5 and stage-4 rows on the three nonzero earlier clocks kills 1 and the clock. It is proportional to their barycentric row \(1/\prod_{h\ne a}(a-h)\), with \(x\)-entry \(W_{xx}/b_5\). Formula (1) on \(x,y\) now gives the stage-4 taps at \(y,1\) as \(1,(5x-4)/3\); the linear incoming coefficient plus 1 is \(4(5x-1)/3\ne0\), instead of zero.

## Terminal origin with clock 1 present

Let \(c\) denote the other double and \(\lambda\) the penultimate tail root. If the penultimate clock \(a\) is singleton, \(r_5=0\) fixes \(\lambda=-a/(1-a)\), with \(a=1\) already excluded by \((B_1)_5\ne0\). The inner singleton fails its pole: \(720Q_a(\lambda)\) is \(9-20x\) if \(c=x\), or \(50x-23\) and its conjugate if \(c=1\). Thus the penultimate clock is \(c\). Its remaining pole polynomial is \((u-1)(u+1)(u+2)\), so \(\lambda\) is one of these roots and \(k=(B_1)_5/b_5=-c/\lambda\).

Sum the contributions of all length-five paths, each omitting one stage. Their ratios to the unique length-six weight are \(\sigma_1=1/a_{21}\), \(\sigma_j=a_{j+1,j-1}/(a_{j+1,j}a_{j,j-1})\) for \(2\le j\le5\), and \(\sigma_6=b_5/(B_1)_5=1/k\). The two paid scalar coefficients \(X_0^5\) and \(X_0^4 X_1\) give \(\sum \sigma_j=6,\ \sum c_j\sigma_j=6c-3\). In the order \((0,a,b,e,c,0)\), put \(G=a_{32}, H=a_{43}, J=a_{42}, V=b_5 a_{54}, F=b_5 a_{53}\). The four interior ratios are
\[
  \frac{b-G}{Ga},\quad \frac{J}{HG},\quad
  \frac{F}{VH},\quad \frac{(B_1)_4-V}{kV}. \tag{3}
\]
The identities in the checker come from the following common reconstruction. The edge between the two early singleton clocks contributes its entire pair weight. For each early singleton \(t\), its weight paired with \(c\) is the early contribution plus \(b_5 a_{5,\operatorname{stage}(t)}\); \(W_{cc}=b_5 a_{5,\operatorname{first}(c)}\). The full tall condition gives \(kVHGa=1/720\). If the first \(c\) is stage 2, solve this for \(V\), and the pair weights fix \(H,J,F\) in terms of \(G\). If it is stage 3, the nonterminal roots allocate one \(\eta\) to its incoming quotient, giving \(G=-c(c-a)/(a\eta)\); the two possible allocations are both tested. The stage-4 singleton pair fixes \(J\), and the tall equation and \(V=W_{ce}-m_eH\) are imposed. If the first \(c\) is stage 4, \(G\) is the singleton pair, \(V=W_{cc}\), and the leading path fixes \(H\). The linear incoming coefficient fixes \(J\) because its two remaining roots are known. The \(b_5\) dependence cancels between the last two terms in (3), also in the weighted sum since \(c_4=c_5\). The exact checker has 36 cases after conjugacy when \(c=1\); it gives nonzero resultants for first \(c\) at stage 2 or 3 and a nonzero sum residual for first \(c\) at stage 4.

## Terminal interior double \(x\)

The penultimate singleton 1 is excluded by \((B_1)_5\ne0\), and if the penultimate singleton is \(y\) its prescribed root \((x-y)/x\) fails: \(720Q_y\) gives \(-1\) or \(23-30x\) according as the other double is 0 or 1. A consecutive terminal repeat at \(x\) requires \(W_{xx}=m_x(1-x)\) since \(W_{xx}=(B_1)_5\) then contains the entire aggregate \(B_1\)-weight on the \(x\)-fiber. Formula (1) excludes this for each of the other doubles \(0,1,y\). The penultimate clock \(h\) is therefore the other double. Its remaining pole polynomial, including at infinity if \(h=0\), is \((u-1)(u^2+(3-6x)u+2)\). The quadratic has negative discriminant, so the penultimate tail root is 1. This gives \((B_1)_5=(x-h)b_5\), \(r_5=(x-1)b_5\), and \(r_6=(x-1)b_6\).

Project to the first four stages by subtracting \(r/(x-1)\) from \(B_0\); denote the resulting row by \(\widetilde B\) and \(\widetilde B A\) by the row of early loads \(L_i\). The projected weights are exactly \(m_a\) at the four early clocks. Its two early moments are \(\widetilde B A\mathbf1=1/2,\ \widetilde B A\mathbf c=1/6\). In the early order \((0,a,b,e)\) write \(G=a_{32}, H=a_{43}, J=a_{42}\), where \(H=L_3/m_e,\ J=(L_2-m_bG)/m_e\). Define \(D_h=b_5(q_5-q_{\mathrm{first}(h)})\). The two identities for \(rT C^2\mathbf1,rT\mathbf q\), and \(rq=0\), give the same relation in all cases:
\[
 L_3 G a=\frac18-L_2 a^2-L_3 b^2+(h-x)D_h. \tag{4}
\]
Indeed \(rA\mathbf q=-3\epsilon-rC\mathbf q\), with \(rC\mathbf q/(x-1)=(h-x)D_h\), and \(2\epsilon/(x-1)=1/12-\widetilde B A C^2\mathbf1\).

If \(h\ne0\), the origin is singleton, so \(L_1=1/12\) by (2). The first \(h\) cannot be stage 3, because the remaining irreducible quadratic could not split between the incoming and transfer factors. Let \(j,i,l\) denote the first \(h\), first \(x\), and the remaining singleton \(z\). With early taps \(U=(a_{pq})_{p,q\le4}\), pair summation gives
\[
\begin{split}
 b_5(a_{5i}-U_{ji})&=W_{hx}-m_h(1-h)+W_{hh}+m_zU_{lj}-m_hU_{ji},\\
 b_5(a_{5l}-U_{jl})&=W_{hz}-m_hU_{jl}-m_zU_{lj},\qquad b_5a_{5j}=W_{hh}.
\end{split} \tag{5}
\]
For the first formula subtract the entire \(B_1\)-weight on the \(h\)-fiber from the \(h,x\) pair, correcting for the \(h,h\) and singleton outgoing terms. Thus \(D_h\) is \(x\) times the first right side, \(z\) times the second, plus \(hW_{hh}\). Equation (4) is linear in \(G\). If the first \(h\) is stage 4, the recovered early taps fail the incoming linear coefficient. If stage 2, \(b_5a_{54}\) from (5) differs from \(1/[720(x-h)H G h]\), its tall value. The eight exact comparisons are in the checker.

If \(h=0\), the two origins are stages 1 and 5. With \(D_0=b_5q_5\), (2) and \((rA)_5=(x-1)xb_5\) give \(L_1=1/12+2D_0/(x-1)\). Let \(U_t\) denote the early tap from origin to clock \(t\). The weighted taps \(V_t=b_5a_{5,\mathrm{first}(t)}\) satisfy \(V_y=W_{0y}-m_yU_y,\ V_1=W_{01}-m_1U_1\), and \(V_x=W_{0x}-m_0+W_{00}+m_yU_y+m_1U_1\), by the same pair-outgoing balance. Hence \(D_0=xV_x+yV_y+V_1\), a linear equation in \(D_0,G\). Eliminate \(G\) from (4) and the tall condition \(xV_eHGa=1/720\); all six exact resultants in \(D_0\) are nonzero. This completes the clock-1 exclusion.

The [companion checker](clock-one-check.py) contains these same reconstructions once each and uses only rational reductions modulo \(x^2-x+1/5\). The replay checks the arithmetic, not a separate Lean formalization.
