# Exact vertical classification on the five pinned witness scales

**Task and boundary.** The [fixed s = −1 norm receipt](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-ratio-minus-one-norm-selector/receipt.txt) supplies a nonzero resultant witness and an exact degree-five **bound** on admitted vertical scales. This held selector classifies only those five geometric scales for the same deflated line projection on the shared paid real regular width-nineteen zero-affine affine-\(r\) chart at 47, with a unit primitive fixed marker, nonzero canonical rank two, and distinct finite nonzero reflected clocks in the \(B_4\ne0\) leaf. It uses neither new sample ratios nor a full bivariate scale reconstruction. A vertical scale is not a physical solution; even an empty vertical set leaves nonvertical physical support unresolved. No unrestricted real ERK12 claim (**19–20**).

## 1. Exact five-dimensional coefficient base

Use the [reciprocal projection theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-reciprocal-projection/README.md) and the original witness proof. The pinned receipt has nonzero multiplication norm of degree 98 and admitted intersection
\[
       J(T)=(T-5)q_2(T),\qquad
       q_2(T)=(T+9)(T+14)(T^2+23T+45).
\]
The two ascending wires are \(J=\texttt{260b0a002901}\) and \(q_2=\texttt{1e202a2e01}\). They are verified from the receipt and by exact multiplication, and \(J\) is checked monic and squarefree. Every admitted vertical scale of the old result is a root of \(J\) by the witness argument. The new reciprocal theorem proves that its vertical set is identical pointwise, so no other admitted scale needs testing. In particular all four base scales in \(q_2\) remain in the coefficient algebra; a canonical zero-matrix \(r_0=2\) is not a proof about an actual different \(r\).

Read the same pinned 324-byte ordered TRIPLES record. The \(1,2,10\) whole-row multiplication and common \(\Delta\) are checked before moving to
\[
 A=\mathbb F_{47}[T]/(J).
\]
Each original scalar coefficient row is verified in the exact base-safe basis \((q_0(1-r/2),\,q_2r/2,\,r(r-2))\) with the \(\mathbb F_{47}[T]\) divisions and multiply-backs done **before** reducing modulo \(J\). The determinant \(P'\) is then built over \(A[u,v]\) from the polynomial reciprocal line, with each monic divided difference multiplied back. No coefficient in \(A\), including pivots or factors of \(J\), is inverted. This retains every component, including a point where any or all rows of the specialized determinant drop.

## 2. One Laurent norm, finite and exact

Let \(h=u^2D(0)\). Work in \(A[u,u^{-1}]\) where \(h\) is a unit with the displayed explicit monomial inverse. Form the monic quartic \(H/h\) in \(v\). Reduction modulo it is exact before forming the four columns of multiplication by \(P'\), and the code checks every division identity. The norm determinant uses the ordinary signed two-row Laplace expansion of a \(4\) by \(4\) matrix. By the ordered padded \((4,12)\) identity already proved over the polynomial base,
\[
    \bar S'(u)=h^{12}
        \det\!\left(\operatorname{mult}_{P'} \text{ on }
                     A[u,u^{-1}][v]/(H/h)\right)\in A[u].
\]
The identity descends to \(A\) by reduction of polynomial identities. There is no supposed field norm on a zero-divisor quotient, and no Gaussian elimination or pivot inversion: this is the multiplication determinant of a free rank-four module. Taking \(h^{12}=D(0)^{12}u^{24}\) has exactly this scalar and sign even when the second polynomial has degree less than twelve or vanishes on a restricted component. We check that the resulting Laurent coefficients outside \(0\le i\le84\) are all absent, with \(84\) from the padded degree bound. Intermediate reciprocal remainders have \(u\)-exponents between \(-24\) and \(18-j\) in the \(v^j\)-coefficient: before the division \(v^iP'\) has total degree at most 18, \(v\)-degree at most 15, and every replacement of \(v^4\) uses Laurent coefficients with exponent range \([-2,4-j]\). At most twelve successive leading-degree reductions occur along each term. The code uses this bound as an independent guard.

## 3. What the gcd certifies

Write \(\bar S'=\sum s_i(T)u^i\), each \(s_i\) represented with \(T\)-degree below five. The exact monic answer is
\[
                V=\gcd(J,s_0,\ldots,s_{84}).
\]
For any geometric root of the squarefree \(J\), its evaluation map \(A\to\overline{\mathbb F}_{47}\) makes the reciprocal resultant identically zero exactly when every \(s_i\) vanishes. Therefore the entire admitted vertical set of either projection is the root set of \(V\). This includes the case where all \(s_i\) vanish on one component, or on all of \(A\). The driver emits the 425 coefficient bytes (85 blocks, each of width five in ascending \(T\)-order), the exact \(V\), its nonvertical complement \(J/V\), and its overlap with \(q_2\). No off-vertical root, including a scale with alternative physical \(r\), is discarded. There is **no** \(r\)-fibre, marker-resident, or physical tableaux elimination in this replay.

## Held replay

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    timeout 25s python3 replay.py /path/to/ai-generated/research

Use Python 3.10+ standard library only. There is no selectable coordinate other than a path for the same authenticated inputs. The program caps wall time at 20 seconds, CPU at 18 seconds, address space at 128 MiB, output file size at 16 KiB, and inputs at 256 KiB. The only reconstruction is a \(3\) by \(3\) determinant over the degree-five coefficient algebra and a \(4\) by \(4\) monic Laurent norm over that same algebra, followed by at most 85 degree-five gcds. No field factorization, interpolation grid, scale scan, full \(F,M\), or previously run witness is needed. Unexpected input, degree, or caps are failures, not negative mathematical evidence.
