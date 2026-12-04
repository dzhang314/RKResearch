# Midpoint count without a splitting field

The previously written two-midpoint argument can be shortened further. Work over the actual characteristic-zero field. The two genuine polynomials have shapes
\[
 U=L_4-Az-Bz^2,\qquad V=L_3-Dz-Fz^2,
\]
where \(L_4,L_3\) are coprime, \(L_4\) squarefree, and \(A,D,F\) have degrees at most two, three and one. With \(B=0\), either \(A=0\) and there are at most eight pairs, or the nonzero polynomial \(A^2L_3-AL_4D-FL_4^2\) budgets at most nine. For nonvanishing in the second case, \(L_4\mid A^2L_3\) would imply \(L_4\mid A^2\) by coprimeness, then \(L_4\mid A\) by squarefreeness, which contradicts the degrees. No splitting assumption is needed.

When \(B\ne0\), the two polynomial coefficients in \(BV-FU\) are \(R_0=BL_3-FL_4\), \(R_1=FA-BD\). In characteristic zero they yield a nonzero polynomial in the clock,
\[
 Q=B R_0^2-A R_0R_1-L_4R_1^2 .
\]
If it vanished identically, either \(R_1=0\) would make \(L_3\) a polynomial multiple of \(L_4\), or the rational solution \(z=-R_0/R_1=P/H\) in lowest terms would satisfy \(H\mid BP^2\). Thus \(H\) is a unit and \(z\) is a polynomial root of both equations. Then \(z\mid L_4,L_3\), so \(z\) is itself constant, impossible by \(\deg L_4>\deg A\). This proves nonvanishing already over the original field.

Each clock fibre has at most two pairs. Every occupied clock is a root of \(Q\), and a pair of defects at that clock forces both \(R_0,R_1\) to vanish there, giving multiplicity at least two. Since \(\deg Q\le10\), the ten distinct physical pairs fit exactly in the multiset of its roots. Their projected clock multiset is **equal** to that root multiset, not just a subset. This gives the midpoint count directly. When the six reflected pairs force \(V\) to be odd in the centered clock, both \(R_0,R_1\) vanish at zero. The clock zero therefore occurs at least twice in the root multiset, and hence in the physical stages. As each fibre has at most two defects, there are exactly two midpoints. No parity count or existence of extra points over an algebraic closure is required. Only the usual six-pair graph/degree argument to obtain oddness remains. This is a proposed next Lean step, not a result certified by this packet.
