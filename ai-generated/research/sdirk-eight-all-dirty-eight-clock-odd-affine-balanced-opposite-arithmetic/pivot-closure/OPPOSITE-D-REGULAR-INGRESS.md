# Opposite-D fourth: low-degree regular rear tests

Keep the genuine regular endpoint/trace and opposite linear-denominator arithmetic assumptions of [the regular fourth packet](REGULAR-FOURTH.md), and suppose that the actual fourth is the spare D at \(+h\). This is a rank-safe reduction of remaining value constraints, **not their exclusion**.

The actual fourth fixes \(T=J z_-z_+\ne0\) with no primitive rank loss. The two genuine front singleton rows \(Q_0+Q_1 z_+=P_0+P_1 z_+=0\) are reconstructed from the paid endpoints and trace. By [the exact first coefficient-loss exclusion](OPPOSITE-D-RANK-DROP.md), \(Q_1\ne0\). Thus \(w=z_+=-Q_0/Q_1\ne0\) is known rationally in \(h,u\); the actual compatibility \(Q_0P_1-Q_1P_0=0\) has guarded bidegree \((14,14)\), tested irreducible in the exact polynomial ring over the rationals. The extra factor \(Q_0\) is also a true guard where this \(w\) is used. The folded same-gap impossibility and all literal clock and phase guards continue to apply.

In the true rear local coordinate, the graph pole is \(\alpha_u/\beta_u\) and \(K_{\rm rear}=1/(2w)\). With \(x_v=-h+v,\ y_v=-h+2v\) its two S equations no longer need an interpolation of \(\beta_v\):
\[
 \begin{split}
 n(x_v)-w\kappa(v)(x_v-\alpha_u/\beta_u)&=0,\\
 D_0(v)n(y_v)+w\kappa(v)C(v)(y_v-\alpha_u/\beta_u)&=0 .
 \end{split}
\]
They have exact cleared degrees at most 3 and 6 in \(v\). Use also the first rear singleton U from the linear \(Y\) reconstruction, at original clock \(-x_v\), with known \(w\). It is of degree at most four in \(v\) before known guard stripping. There is no division by a leading \(v\)-coefficient. In the replay the exact reduced bidegrees with \(v\) included are \((18,10,3),(18,10,6),(20,13,3)\) in \((h,u,v)\).

Take exact full nominal \(v\)-resultants of the first graph row with the other two rows, and strip only genuine nonzero \(h,u\) factors. Their bidegrees in \((h,u)\) are \((135,70)\) and \((77,49)\). They factor into shapes \((18,10),(100,50),(17,10)\) and \((14,10),(63,39)\), respectively. Actual roots are preserved even at a specialized leading drop, by the nominal Sylvester image test. The smaller rear-U factor \((14,10)\), paired with the exact front compatibility, gives the univariate \(h\) projection of degree 286 with irreducible degrees \(3,5,6,111,150,1,1\) and respective multiplicities \(1,1,1,1,1,5,6\). This is a proper subbranch of the necessary value projection; it is not a solved algebraic fibre.

Run **SYMPY_GROUND_TYPES=flint python check_regular_other_d_pivot.py** (SymPy 1.14 and Python-FLINT 0.8). Use **--small-h** to replay the optional small-factor univariate projection. Joint finite fibres and the larger-factor branch are not claimed. This source ingress does not change the overall stage bound.
