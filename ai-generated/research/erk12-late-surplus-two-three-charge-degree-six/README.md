# The actual normalized charge primitive has degree exactly six

**Theorem.** In the [real nineteen-stage aligned full-spread ERK12 two/three chart](../erk12-late-surplus-two-three-zero-tap-exclusion/README.md), the scalar model \(S\) of the primitive of the actual tenth-stage charge has **degree exactly six**. Equivalently the original normalized charge polynomial \(p_x=S'\) has its full quintic degree. This rules out a genuine additional part of the surviving nonzero-tap chart without assuming that the other coefficients of \(S\) are nonzero. It neither establishes existence on the remaining part nor changes the unrestricted real stage bound.

## Only one new curve needs an arithmetic exclusion

Use \(z=c_6/c_3,\ r=c_8/c_3,\ x=c_{10}/c_3\), and the [scale-free charge identity](../erk12-late-surplus-two-three-scale-free-charge-shape/README.md). Its five true coefficient numerators \(U_i=60H(x)[Y^i]S(Y)\) for \(2\le i\le6\) have nonzero common normalization and satisfy \(\Phi(U_2,\ldots,U_6)=0\). The original tenth polynomial \(A_2(z,r,x)\) vanishes. If the top coefficient of \(S\) were zero, then
\[
                        A_2(z,r,x)=U_6(z,r,x)=0.                   \tag{1}
\]
The primitive \(x\)-resultant in (1), of bidegree \((34,18)\), factors into the two irreducibles \(G_2 L\) of respective bidegrees \((8,2),(26,16)\). Exact coefficient comparison identifies \(G_2\) with the [already excluded formal-root component](../erk12-late-surplus-two-three-formal-root-exclusion/README.md), obtained by evaluating the original \(\mathcal Q\) at the zero of \(D\). Thus \(L(z,r)=0\). This is a necessary padded-resultant implication even if a specialized \(x\)-leader drops. Every actual case already satisfies \(M_{135}(z,r)=0\), the original irreducible inlet component of bidegree \((135,85)\).

## Exact projection, not a modular candidate count

Let \(\mathcal R(z)=\operatorname{Res}_r(M_{135},L)\). Before computing it, homogeneity of the Sylvester determinant bounds its degree by \(135\cdot16+26\cdot85=4370\). The replay evaluates the integer resultant at \(0,1,\ldots,4370\) and constructs it by exact integer interpolation at these **4,371** points. Specialized degree losses use the padded determinant (zero if both leaders vanish, otherwise the indicated power of the surviving leader with the Sylvester sign). Thus the interpolation certifies the entire polynomial, including its behavior at degree-drop points; the expensive expanded coefficient array is not needed in the repository.

The true degree is **3955**. The full characteristic-zero primitive factorization, up to sign, is
\[
\begin{split}
 &z^{605}(z-1)^{24}(z-2)^{438}(z-3)^{245}(3z-5)^{140}
   H_2^{24}P^{160}Q^{245}H_3^{60}H_7^5\,I_{595} I_{835},\\
 &H_2=3z^2-6z-4,\qquad P=3z^2-15z+20,\qquad Q=9z^2-46z+60,\\
 &H_3=9z^3-39z^2+50z-12,\qquad
 H_7=18z^7-159z^6+320z^5+1223z^4-7174z^3+14060z^2-12400z+4000 .
\end{split}                                                        \tag{2}
\]
The last two factors are primitive irreducibles of the indicated degrees, each simple. The powers in (2) are projection multiplicities, not numbers of methods. The known early clocks exclude \(0,1,2\); [the nodal result](../erk12-late-surplus-two-three-nodal-moment-obstruction/README.md) excludes \(3,5/3\). The quadratics \(P,Q\) have negative real discriminant.

## Each remaining number field is tested against the original data

For \(z\) a root of \(H_2,H_3,H_7\), work over the full characteristic-zero quotient field. The original \(r\)-gcd of \(M_{135},L\) has degrees \(6,4,1\) with squarefree degrees \(3,1,1\), respectively. For \(H_2\), in the three-dimensional reduced \(r\)-algebra the original \(f_r,R_3\) scale equations have no common nonzero scale. For \(H_3\) the sole \(r\) is exactly \(1\), an excluded dirty-clock coincidence. For \(H_7\) substitute the unique \(r\) into (1); its \(x\)-gcd is literally \(x\). This forces \(x=0\), not the distinct new tenth clock. No reduced-clock collision by itself is taken as a characteristic-zero contradiction.

For the last two fields one may check their residues together. At 1009 their product retains degree 1430 and is squarefree, with irreducible factor degrees \(1,2,4,4,6,6,12,37,41,102,109,199,291,616\). The leading coefficient is a unit, so a hypothetical \(z\) is integral at every extension of this place. For *every* listed factor, at least one of \(M_{135},L\) retains its \(r\)-degree and the common \(r\)-gcd is linear. At that unique residue \(r\), one of \(A_2,U_6\) retains its \(x\)-degree two and their \(x\)-gcd is linear. Thus \(r,x\) also are integral, with forced residues in the full field. Evaluate the **polynomial** \(\Phi(U_2,\ldots,U_6)\), not a quotient involving an untested clock or scale: all fourteen values are nonzero. Hence no lift can satisfy the true charge-shape identity. This excludes the two fields without assigning a residue to \(t\) or any free tableau coefficient.

Run `python3 check.py` with SymPy and python-flint. Its compact source reconstructs the exact inputs and produces and checks (2), rather than shipping large polynomial samples. This is a written proof with exact arithmetic, not a native Lean theorem.
