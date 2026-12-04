# A real quartic continuation with the fifth tail gate exactly zero

This exact continuation keeps the full canonical \(D_0,\dots,D_4,N\), all 180 actual \(5+6\) primitive error products, the retained endpoint weight \(1/42\), and the true signed mirror transmission. Unlike the earlier fixed quartic, it also pays the new frozen fifth-adjoint tail divided difference. The physical tableau is **strict real order ten at nineteen stages**; this is a better constrained continuation, not a stage bound.

Fix \(a=6/25,\,b=1/5,\,v=0.90775766346749,\,t=0.73652860375509\) exactly; \(x=-1/12\) and the first \(y\) and common \(\zeta\) retain their earlier exact definitions. Use
\[
 f(T)=(T-\zeta)^2(T-\kappa)(1+\xi T).
\]
The six contraction variables \((\kappa,s,r,z,u,\xi)\) are approximately
\[
 (0.7275698701020362,\ 0.08474519308918654,\ 0.2693768427032940,\
  0.7643815618461104,\ 0.7844828268218148,\ -1.2328073525544798).
\]
The equations are the fourth-latest literal \(D_3,N\) compatibility, fifth-latest \(D_4\) compatibility, scalar quartic interpolation at \(r,u\), the fixed six-column \(L^{\mathsf T}WV\) mixed gate, and the new six-column fifth-adjoint gate. A fixed-derivative box of radius \(10^{-108}\) verifies existence and guards all pivots. The two remaining true scalar roots are isolated in disjoint real intervals. All physical nodes, scalar masses, and all necessary denominator values remain nonzero and distinct where required.

After exact scalar selection, two weighted degrees of freedom pay all three independent double-error \(5+6\) directions and the third pays \(D_5H=0\). The new scalar gate also gives \(D_5 V=0\) before or after this choice, for the first-five interpolation combination \(V\) in the fifth-tail invariant theorem. It does **not** give \(D_5EJK=0\): that independent read lies in \((-2.42459\cdot10^{-5},-2.42458\cdot10^{-5})\). The other tracked first mark, \(D_3BH\), also remains nonzero, in \((1.07905\cdot10^{-6},1.07907\cdot10^{-6})\).

The standalone outward-rounded replay `erk12-f5-terminal-zero-Jacobi-fifth-tail-zero-20261204.py` checks every one of the 1,205 original conditions through order ten in both normalized and unscaled recursions. It exactly checks zero for all 180 primitive \(5+6\) products and all 99 **full** \(5+6\) roots with no immediate size-five child in the right subtree. The first missing actual order-eleven condition is again the root with three leaves and the unary extension of the size-six bush; its nonzero normalized residual is \(+0.00004532043257394958\ldots\). The 81 remaining full \(5+6\) weights are not claimed to hold.
