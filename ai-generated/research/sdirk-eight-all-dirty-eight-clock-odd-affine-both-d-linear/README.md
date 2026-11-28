# Odd-affine F and opposite doubled endpoints: both-D openings with linear denominator

Assume a strict ten-stage SDIRK method over a characteristic-zero field, of ordinary order at least eight, no literal zero quadratic defect, and exactly eight distinct clocks. Both literal endpoints are doubled labels, and these labels are different: \(-h,h\) centered with \(h=m-1\ne0\). Each physical end triple sees both D labels, so together they consume all four physical D copies. Use the [odd-affine opposite-endpoint ingress](../sdirk-eight-all-dirty-eight-clock-odd-affine-both-d/README.md). The coefficient ratio \(f=F/B\ne0\) is forced odd, \(f(t)=\sigma t,\ \sigma=(h^2-3m^2/5)/L_4(h)\), and \(D=t^2-h^2,\ N=(L_3-fL_4)/D=-\sigma t(t^2-R)\). In this packet \(M\) is linear of degree one; the companion excludes constant \(M\). Neither a repeated root of \(q\) nor a canceled D aggregate is presumed absent.

## Exact two-sided measurements

An arithmetic end with the other D third would place its second row at centered zero, an impossible zero of \(q\) on a singleton. The remaining literal laws are arithmetic other-D second (A2), or star with either physical order. Both are recorded in the companion. Every allowed law sees the other D at the same normalized defect \(d=\kappa(2h)/2\ne0\). Let \(s_f,s_r\) be the two physically different S readings at the front and rear, with respective normalized defects \(g_f,g_r\ne0\). For the original graph \(g=N/M\) and actual nonzero mirror scale \(\lambda\), use
\[
  J=B\lambda=-2L_4(h)/d,\qquad
  \bar M=\lambda M,\quad \bar A=\lambda A_2.
\]
The paired product \(J\) is fixed and nonzero. The paired sum and singleton equations give the exact affine-in-\(\lambda\) readings
\[
\begin{split}
 \bar A(-h)&=-J(1/2+\lambda d),&
 \bar A(h)&=-J(d+\lambda/2),\\
 \bar A(s_f)&=\lambda L_4(s_f)/g_f-Jg_f,&
 \bar A(s_r)&=L_4(s_r)/g_r-J\lambda g_r,\\
 \bar M(s_f)&=\lambda N(s_f)/g_f,&
 \bar M(s_r)&=N(s_r)/g_r.
\end{split}
\]
The first three \(\bar A\) values determine its quadratic, and the two \(\bar M\) values determine its linear polynomial. The fourth \(\bar A\) value gives an affine equation. The trace, scaled by \(\lambda\), gives a second affine equation: from \(\lambda D_3=D\bar M+\sigma t\bar A\),
\[
      \bar d_1=-h^2\bar M'+\sigma\bar a_0,\qquad
      \bar d_3=\bar M'+\sigma\bar a_2 .
\]
Use these in the [uniform paid coefficient trace](../sdirk-eight-all-dirty-uniform-trace/README.md). This never divides by \(\bar M\) at a D clock. All nonzero guards use the literal phases, clock differences, nonzero S and D defects and the actual paired geometry.

## Same laws: the two scale values are genuinely excluded

For A2/A2 or star/star, \(s_r=-s_f=-s\), \(g_f=g_r=g\), and \(L=N(s)/g\ne0\). By odd \(N\), \(\bar M(s)=\lambda L,\ \bar M(-s)=-L\). Hence
\[
      \bar M(0)=(\lambda-1)L/2,\qquad
      \bar M'=(\lambda+1)L/(2s).
\]
The value \(\lambda=1\) violates coprimality because \(N(0)=0\), whereas \(\lambda=-1\) violates the actual nonzero slope. The scale \(\lambda=0\) is not admissible by the true mirror definition.

Taking odd \(\bar A\) differences and canceling only \(\lambda-1\) gives
\[
           0=L_4(s)/g+Jg-J(d-1/2)s/h .
\]
Taking even averages and scaling them by the true nonzero \(\lambda+1\) gives a unique pair \(c_0,c_2\):
\[
          c_0+h^2c_2=-J(1/2+d)/2,\qquad
          c_0+s^2c_2=(L_4(s)/g-Jg)/2.
\]
The equally scaled slope of \(\bar M\) is \(L/(2s)\). Therefore the scaled trace is a second scalar equation in \(h\) alone. The exact guarded numerator degrees are \(10,13\) for A2/A2 and \(4,7\) for star/star. Each numerator pair has unit gcd over the rationals, excluding every field extension and both star role placements.

## Mixed laws and the fourth S

Orient by true weighted mirror so A2 is front and star rear. No exclusion of \(\lambda=\pm1\) is assumed on this mixed branch. Take the two-by-two determinant of the rear \(\bar A\) row and scaled trace as a necessary univariate condition. Guarded exact denominator clearing leaves one irreducible degree-17 factor. At its exact coefficient quotient field the replay checks both affine equations, including their actual constant terms. If both coefficients vanish, it tests incompatibility or reports an unresolved rank-zero branch, rather than dividing. The single retained exact field has a unique nonzero scale, with actual distinct D copy defects, correct \(M\) degree, and coprime \(M,N\).

All four D copies are already used, so the actual fourth row must be a new S. As in the polynomial-denominator proof, let \(T_2\) interpolate the first three actual defects, \(JT_2\) start at \(-m\), and \(Q_{\rm aff}\) be the affine factor in the ordinary primitive congruence on \(\mathbf g-T_2(\mathbf t)\). The first two physical reads determine it, the third is checked, and the actual diagonal gives the necessary fourth read
\[
        \lambda(Q_{\rm aff}-1)N-(JT_2-T_2)\bar M=0 .
\]
The fourth must also be a root of \(L_4\bar M^2-\bar A\bar M N-J\lambda N^2\), which is \(\lambda^2\) times the actual nodal polynomial, after taking out the two already observed S factors. This even retains a zero fourth primitive coefficient and uses neither unknown fourth scale nor division by an individual grouped weight. The exact nodal/primitive gcd is a unit in the degree-17 field before any fourth guard stripping. Both star physical roles give the same rear readings, so they are covered equally.

Together with the [constant-denominator proof](../sdirk-eight-all-dirty-eight-clock-odd-affine-both-d/README.md), this excludes opposite distinct doubled endpoints when both actual end triples use both D labels, regardless of which allowed degree occurs for \(M\). Other end counts or shared endpoint clocks are not claimed here.

Run **SYMPY_GROUND_TYPES=flint python check_linear_double_opens.py** (SymPy 1.14, Python-FLINT 0.8). This source proof and exact replay are not an end-to-end Lean theorem or a general stage-bound increase.
