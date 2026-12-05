# The scalar charge primitive has exactly a double zero at the origin

**Theorem.** In the [real aligned nineteen-stage ERK12 full-spread one-adjoint-escape two/three chart](../erk12-late-surplus-two-three-charge-degree-six/README.md), the primitive \(S\) of the true charge adjusted at stage ten has a double zero at zero, **not a triple zero**. Combined with its degree-six theorem, the charge \(S'\) is a quintic of the form \(Y q(Y)\), where the quartic has nonzero constant and leading coefficients. This concerns a specific scalar model in the stated chart, not the unrestricted stage bound.

The [normalized charge identity](../erk12-late-surplus-two-three-scale-free-charge-shape/README.md) gives \(S(0)=S'(0)=0\). The additional condition for a triple zero is \(U_2=60H(x)[Y^2]S(Y)=0\), with \(H(x)\ne0\). Using the original normalized clocks \(z=c_6/c_3,\ r=c_8/c_3,\ x=c_{10}/c_3\), the true tenth quadratic \(A_2\) also vanishes at \(x\). Its primitive resultant with \(U_2\) factors, up to constant, as
\[
       z^3r^3\,\mathcal Q(r)\,G_2\,L_{7,3}\,L_{13,8}.
\]
Subscripts on the last two irreducibles are bidegrees in \((z,r)\). The physical \(z,r\) are distinct nonzero clocks. The [original regular inlet](../erk12-late-surplus-two-layer-q-first-both-fits-regular/README.md) supplies \(\mathcal Q(r)\ne0\), and the [formal-root exclusion](../erk12-late-surplus-two-three-formal-root-exclusion/README.md) eliminates \(G_2\). The replay identifies both factors by coefficient comparison. At least one remaining curve would therefore meet the original irreducible inlet \(M_{135}\) of bidegree \((135,85)\).

To check the entire intersection in characteristic zero, form each \(r\)-resultant with \(M_{135}\). Its degree in \(z\) is at most \(135j+85i\) for \(L_{i,j}\). Exact integer interpolation of the padded Sylvester values consequently requires only 1001 and 2186 evaluations. These exhaust each polynomial, even where a leading coefficient specializes to zero. Let \(P=3z^2-15z+20\), \(Q=9z^2-46z+60\), and let \(H_3,H_7\) be the explicit cubic and septic in the degree-six theorem. The complete primitive factorizations, up to sign, are
\[
\begin{array}{ll}
 L_{7,3}:&z^{115}(z-2)^{120}(z-3)^{70}(z-4)^7(3z-5)^{20}P^{45}Q^{70}H_3^{15}H_7^5H_8^6 I_{205},\\
 L_{13,8}:&z^{333}(z-2)^{222}(z-3)^{140}(z-4)^{18}(3z-5)^{40}P^{85}Q^{140}H_3^{30}I_{320}I_{387}.
\end{array}
\]
The \(I_n\) are primitive irreducibles of degrees \(n\). The one new small factor is
\[
 H_8=45z^8-522z^7+1053z^6+13608z^5-104040z^4+329376z^3-538800z^2+419200z-96000.
\]
The degrees of the full projections are 895 and 2000. The powers record resultant multiplicity, not numbers of admissible clocks. The [nodal obstruction](../erk12-late-surplus-two-three-nodal-moment-obstruction/README.md) together with original collisions eliminates all linear factors; \(P,Q\) have no real roots. In the full cubic number field, \(\gcd_r(M,L)\) is \(r-1\) or \((r-1)^2\), respectively. Over the septic there is exactly one common \(r\) and the specialized gcd of \(A_2,U_2\) is literally \(x\), a forbidden clock. In the octic field the unique common \(r\) leaves the original \(f_r,R_3\) scale equations with no common nonzero root. These are characteristic-zero checks, not identifications of clocks merely from their residues.

For the three remaining irreducibles use characteristic 1009 exactly as in the degree-six theorem. Their reductions retain degree, have no multiple factors, and break into five and thirteen full residue fields, of total degrees 205 and 707. In every field one of \(M_{135},L\) retains full \(r\)-degree and their gcd is linear; next one of \(A_2,U_2\) retains full \(x\)-degree and their gcd is linear. This forces both clocks to be integral at an extending place with the tested residues. The polynomial \(\Phi(U_2,\ldots,U_6)\), required to vanish on every true chart including \(U_2=0\), is nonzero at each forced pair. There is no original solution to lift. Thus \(U_2\ne0\) without assuming a leading coefficient of the scalar charge.

Run `python3 check.py` with SymPy and python-flint. This is a written proof with exact arithmetic, not a native Lean theorem.
