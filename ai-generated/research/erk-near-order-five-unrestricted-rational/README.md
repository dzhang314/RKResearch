# A rational unrestricted five-stage family with limiting product \(5/1152\)

For a real five-stage explicit tableau let \(M\) be the maximum of 1 and the magnitudes of its coefficients, and let \(\delta\) be the largest factorial-cleared relative residual through order five (including every lower order). The following gives an explicit rational family with
\[
                          \boxed{\delta M^2\longrightarrow5/1152}
                          =0.00434027777777778\ldots .
\]
This improves the unrestricted upper bound on its leading coefficient-cap constant. It does **not** retain exact order four, whose sharp constant \(0.0066504622589\ldots\) was proved separately. No global unrestricted leading-constant claim is made here.

## Rational reconstruction with chosen lower moments

Let \(\mathbf c=(0,u,v,k,w)^T\), \(\mathbf d=A\mathbf c=(0,0,D,E,F)^T\). Choose the eight lower-order moment values
\[
\begin{gathered}
 m_0=\mathbf b^T\mathbf1,\ m_1=\mathbf b^T\mathbf c,\
 m_2=\mathbf b^T\mathbf c^2,\ m_d=\mathbf b^T\mathbf d,\
 m_3=\mathbf b^T\mathbf c^3,\ m_{Cd}=\mathbf b^T C\mathbf d,\\
 m_{A2}=\mathbf b^T A\mathbf c^2,\quad \mu=\mathbf b^T A\mathbf d,
\end{gathered}
\]
along with \(a,s_2,\chi,u,v,k,w\). As in the earlier exact-order-four reconstruction define
\[
\begin{gathered}
 U=24(m_{A2}-u m_d-a\mu),\quad D=v(v-u)/a,\\
 B=\frac{a(s_2-v\mu)+(k-v)U/24}{k(k-u)(k-v)},\quad
 E=\frac{s_2-v\mu}{B(k-v)},\quad z=\chi/(BD),\\
 p_0=m_2-u m_1-a m_d,\quad q_0=m_3-u m_2-a m_{Cd},
 \quad T=m_3-(u+v)m_2+uv m_1,\quad
 \rho=24(q_0-wp_0)/U.
\end{gathered}
\]
Continue using the rational formulas
\[
\begin{aligned}
 b_4&=B\rho/(k-w),&
 b_3&=(m_{Cd}-w m_d-\rho BE)/[(v-w)D],\\
 b_5&=(T-b_4 k(k-u)(k-v))/[w(w-u)(w-v)],&
 b_2&=(m_1-b_3v-b_4 k-b_5w)/u,\\
 b_1&=m_0-b_2-b_3-b_4-b_5,&
 F&=(m_d-b_3D-b_4E)/b_5 .
\end{aligned}
\]
Set \(\ell_3=(k\mu-s_2)/[(k-v)D]\) and
\[
\begin{gathered}
 a_{21}=u,\quad a_{32}=D/u,\quad a_{31}=v-a_{32},\\
 a_{43}=z,\quad a_{42}=(E-zv)/u,\quad a_{41}=k-a_{42}-z,\\
 a_{54}=B/b_5,\quad a_{53}=(\ell_3-b_4z)/b_5,\quad
 a_{52}=(F-a_{53}v-a_{54}k)/u,\quad a_{51}=w-a_{52}-a_{53}-a_{54}.
\end{gathered}
\]
All other entries vanish. These are the same two-stage-support moment identities as before, but with the observed lower moments in place of their exact targets. Substitution verifies the eight chosen moments and \(s_2=\mathbf b^T AC\mathbf d,\ \chi=\mathbf b^T A^2\mathbf d\) exactly; the companion script directly checks these equalities with tree recursion for the family below.

## A specific rational choice

Let \(t>0,\ \kappa=1/36\), and put
\[
 \begin{gathered}
 u=t,\quad v=2/5,\quad k=1+\kappa t,\quad w=1,\quad
 a=2-5t+(5\kappa/8)t^2,\quad
 s_2=1/40-(\kappa/256)t^2,\quad
 \chi=1/120-(\kappa/768)t^2,\\
 m_0=1,\quad m_1=1/2,\quad m_3=1/4,\\
 m_2=1/3+(119\kappa/4608)t^2,\quad
 m_d=1/6+(5\kappa/192)t^2,\quad
 m_{Cd}=1/8+(49\kappa/9216)t^2,\quad
 \mu=1/24+(\kappa/256)t^2,\\
 m_{A2}=p_0-q_0+u m_d+a\mu .
 \end{gathered}
\]
The last choice gives \(U=24(p_0-q_0)\), hence \(\rho=-1\) exactly. It has leading deviation \((m_{A2}-1/12)/t^2\to-\kappa/128\). The denominators are nonzero for sufficiently small positive \(t\): \(U\sim t,\ k-w=\kappa t\ne0,\ D\to2/25,\ B\to1/36,\ b_4\sim-1/t,\ b_5\sim1/t\), and the other clock differences appearing as denominators have nonzero limits. Thus this really supplies finite explicit tableaux, rational for rational \(t\).

The companion script computes every one of the seventeen tree residuals as a rational function and evaluates its limit divided by \(t^2\). The exact leading rates are:

| Weight | Leading factorial-cleared residual divided by \(t^2\) |
|---|---:|
| \(\mathbf b^T\mathbf1\) | \(0\) |
| \(\mathbf b^T\mathbf c\) | \(0\) |
| \(\mathbf b^T\mathbf c^2\) | \(119/55296\) |
| \(\mathbf b^T\mathbf d\) | \(5/1152\) |
| \(\mathbf b^T\mathbf c^3\) | \(0\) |
| \(\mathbf b^T C\mathbf d\) | \(49/41472\) |
| \(\mathbf b^T A\mathbf c^2\) | \(-1/384\) |
| \(\mathbf b^T A\mathbf d\) | \(1/384\) |
| \(\mathbf b^T\mathbf c^4\) | \(-245/82944\) |
| \(\mathbf b^T C^2\mathbf d\) | \(115/165888\) |
| \(\mathbf b^T CA\mathbf c^2\) | \(-5/1152\) |
| \(\mathbf b^T CA\mathbf d\) | \(5/1152\) |
| \(\mathbf b^T\mathbf d^2\) | \(5/1152\) |
| \(\mathbf b^T A\mathbf c^3\) | \(5/1152\) |
| \(\mathbf b^T AC\mathbf d\) | \(-5/1152\) |
| \(\mathbf b^T A^2\mathbf c^2\) | \(5/1152\) |
| \(\mathbf b^T A^2\mathbf d\) | \(-5/1152\) |

Thus \(\delta/t^2\to5/1152\). Independently,
\[
 tA\to
 \begin{pmatrix}
 0&0&0&0&0\\
 0&0&0&0&0\\
 -2/25&2/25&0&0&0\\
 1&-1&0&0&0\\
 1&-1&0&0&0
 \end{pmatrix},\qquad
 t\mathbf b\to(0,0,0,-1,1)^T .
\]
So \(tM\to1\), proving the claimed product. The usual cap argument (choose \(t=(1+\eta)/R\) for fixed \(\eta>0\), then let \(\eta\to0^+\)) gives the corresponding \(\limsup R^2\delta(R)\le5/1152\) for the unrestricted coefficient-cap optimum.

The rational parameters arose by balancing leading residuals after loosening the lower moments; the proof is the exact construction and all-tree replay, not a numerical fit or claimed minimax solution. Run `python verify.py` (Python, SymPy). This is not a Lean formalization or a numerical-roundoff result.

