# Cancelled canonical line relation eliminates the four open T=5 pivot-drop tuples

**Scope.** This held certificate acts only on the four remaining \((T,r,\rho,y)\) tuples of the shared paid real regular width-nineteen zero-affine finite-distinct unit-marker rank-two chart at \(47\), with \(T=5\), \(\Delta=0\), \(B_4\ne0\), and nonzero distinct finite reflected residues. It authenticates the previous OPEN clock support and uses exact polynomial identities among the original common canonical residue reads, not a characteristic-zero pivot or reconstructed \(F,M\). No user-wide or unrestricted stage-count change (**19–20**).

## 1. Exact polynomial cancellation before any r evaluation

The [canonical triangular writer](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-guarded-rank-zero-triangular-preprocessing/replay.py) obtains \(A,B_1,B_2,B_3,B_4\) from the five specified entries of the same primitive, commonly normalized canonical residue matrix (row-major entries \(1,0,3,6,9\)). Its literal signed check is
\[
        \texttt{pivot*C.from_dict(vd)==u*C.from_dict(b3d)+v*C.from_dict(b4d)} .
\]
This check is in the full two-variable polynomial ring of the common residue entries, not a solve at feasible \((T,r)\) points. The authentic receipt pins the three signed triples from these checks. The [global residue normalization proof](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-rank-zero-pivot-guard-removed/README.md#1-the-three-actual-global-residue-polynomials-are-associates) makes their pivots common after the whole-row multipliers \(1,2,10\). Write \(m_i=(A,B_1,B_2)_i\) for the actual low read polynomials and keep the two actual high reads, so
\[
                     \Delta\,m_i=U_i B_3+V_i B_4
\]
holds identically before specializing \(T=5\).

At \(T=5\) read the seven normalized \(r\)-quadratics. Direct polynomial computation gives, with \(\Delta(5,r)=29+14r+4r^2\ne0\) as a polynomial,
\[
               7U_i(5,r)+V_i(5,r)=c_i\Delta(5,r),\qquad
               (c_0,c_1,c_2)=(32,13,5).
\]
These are checked in literal coefficients, not inferred from coinciding values on the two roots alone. The full canonical identities then give
\[
 \Delta(5,r)(m_i-c_i B_4)=U_i(5,r)(B_3-7B_4).
\]
Antisymmetrize between two indices \(i,j\) and cancel \(\Delta(5,r)\) in the **polynomial domain** \(\mathbb F_{47}[r]\). This is legal before evaluation, regardless of a zero of \(\Delta\) at the physical residue. It proves the exact necessary identities at either root, and indeed at every \(r\),
\[
        U_i(5,r)(m_j-c_j B_4)-U_j(5,r)(m_i-c_i B_4)=0 .
\]
No association of the primitive pivots in characteristic zero is used. No residue-zero denominator is evaluated. The only projective normalization at the actual point is division by the paid \(B_4\) to set \(B_4=1\).

## 2. Four exact clock checks, with authentic inverse line

The [open pivot-drop receipt](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-t5-delta-drop-rational-ratio-selector/receipt.txt) has \(r=1,19\) and no other roots of \(\Delta(5,r)\), with \(B_3/B_4=7\) from the actual high rows. Its remaining ratio support \(s^2-s-4=(s-20)(s-28)\) is already the entire genuine \(\mathbb F_{47}\) support by the paid orientation splitting proof. Cover both roots on both \(r\) coordinates; no whole scale removal from a same-pair witness is claimed.

Use the [original inverse-line quotient](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-polynomial-inverse-projection/README.md#2-polynomial-inverse-line-and-the-degree-three-exceptional-split) with \(\rho=-15B_4(s)/(1-B_4(s))\), \(y=s\rho\), and two old polynomial divisions \(\ell_{1-\rho},\ell_{1-y}\). The selector checks the paid markers, actual reverse equation, and form of the normalized monic quartic line, as well as the entire division of \(Lq\) by \(D\) with its expected nonzero constant. The two exact normalized read vectors are:
\[
 \begin{array}{c|c|c|c}
      s&(\rho,y)&(m_0,m_1,m_2)&(m_0,m_1,m_2)-(32,13,5)\\ \hline
      20&(21,44)&(13,34,8)&(28,21,3)\\
      28&(4,18)&(41,13,27)&(9,0,22).
 \end{array}
\]
Here \(m_0=L_0-D_1 B_4\), \(m_1=L_1\), \(m_2=L_2\), as for the same common canonical matrix. The first cross relation \(U_0(m_1-c_1)-U_1(m_0-c_0)\) is \(23,32,29,8\) at the ordered tuples \((s,r)=(20,1),(20,19),(28,1),(28,19)\). Each is nonzero in characteristic \(47\); the other two identities are also verified numerically. Thus all four tuples contradict a genuine exact polynomial cancellation. None needs an old harmonic/tenth reconstruction. Together with a separately verified empty \(\Delta\)-unit \(T=5\) test, this completes only the stated paid finite-distinct rank-two \(B_4\ne0\) scale, not other marker, pole, or stage-count branches.

## Held one-shot replay

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    timeout 8s python3 replay.py /path/to/ai-generated/research

Python 3.10+ standard library only. Caps: five seconds wall, four seconds CPU, 128 MiB address space, 16 KiB output file size and 256 KiB authenticated reads. Operates on the seven short coefficient arrays and exactly four observed tuples; no factor search, original model arithmetic, or prior selector replay. No worker execution.
