# Single fixed nonvertical T=5 pilot for the Delta-unit inverse cubics

**Scope.** On the shared paid real regular width-nineteen zero-affine finite-distinct unit-marker rank-two chart at \(47\), keep \(B_4\ne0\) and the separate **residue** pivot guard \(\bar\Delta(T,r)\ne0\). Test only the fixed admitted nonvertical scale \(T=5\). This scale is the \(T-5\) complement in the [verified degree-five witness receipt](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-five-scale-exact-vertical-selector/receipt.txt); no other scale or factor is an input. The existing [fourth-order origin exclusion](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-order-four-origin-disc/README.md) covers exactly the pair \((5,0)\), including valued lifts in residue extensions, not the whole affine scale. Thus removing \(r=0\) is a same-pair exclusion and every other geometric \(r\) remains eligible. This held pilot makes no claim about \(\Delta=0\), any broader scale family, or unrestricted real ERK12 (**19–20**).

## 1. Two exact cubics, no pivot division before projection

Read only the authenticated TRIPLES record, apply the actual row scales \(1,2,10\), check the common \(\Delta\), and evaluate its seven scalar quadratics at \(T=5\). The independent constant check is \(\Delta(5,0)=29\); this prevents the pilot from accidentally being a scale with identically zero pivot. The original line equations, normalized by the paid \(B_4\), give
\[
  b=B_3/B_4,\quad L(Z)=Z^4+bZ^3+pZ^2+jZ+k,\quad
  (k-D_1,j,p)=\frac{b(U_0,U_1,U_2)+(V_0,V_1,V_2)}{\Delta}.
\]
The [exact fixed-pencil proof](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-q2-vertical-inverse-pencil-selector/README.md#1-exact-inverse-quotient-and-two-degree-four-conditions) supplies the two necessary polynomial conditions \(F_1,F_2\) and the further unit \(\alpha\ne0\). They are actually **cubics** whenever \(p,j,k\) are affine in \(b\). If \(p_1,j_1\) are their linear coefficients, the \(b^4\) terms in \(F_2\) cancel as \(p_1^2-p_1^2\), and those in \(F_1\) cancel as \(j_1p_1-D_4j_1+j_1(D_4-p_1)\). This requires no generic rank or coprimality assertion.

For the fraction-free construction, use \(P_0=\Delta(k-D_1),J_1=\Delta j,P_2=\Delta p\), \(a=b-D_4\), and
\[
 C_N=(D_3+D_4 a)\Delta-P_2,\quad
 A=\Delta a^2+C_N,\quad B=-J_1+P_2a+D_2\Delta,\quad \Gamma=-P_0+J_1a .
\]
These last three are the numerators of \(\alpha,\beta,\gamma\). The two literal cleared cubics are
\[
\begin{aligned}
 \widehat F_2&=\Delta B^2+
     A\{\Delta(D_3P_2+D_4J_1-D_2b\Delta+P_0)-P_2^2\},\\
 \widehat F_1&=\Delta\Gamma B-D_4\Delta A\Gamma+
     A\{J_1 C_N-\Delta^2(D_0+aD_1)\}.
\end{aligned}
\]
On the actual paid chart these are exactly \(\Delta^3F_2,\Delta^3F_1\); off the pivot they are not substituted for the original line equations. As polynomials in \(b\) their coefficients have \(r\)-degree at most six (globally their coefficient bidegree would be \((33,6)\) in \(T,r\), not used here).

## 2. Fixed-degree projection and actual finite fibres

Form the padded \(6\) by \(6\) Sylvester determinant for the degree-\((3,3)\) profile in \(b\) over \(\mathbb F_{47}[r]\). All products/additions are fraction-free; no leading-coefficient normalization or cancellation occurs. A common finite \(b\) yields a null power vector even when one or both cubic leaders vanish. Its \(r\)-degree is at most \(6\cdot6=36\). If the determinant is identically zero, stop OPEN; padding or a leading drop can account for this, and no finite-support consequence is inferred. Otherwise normalize the raw determinant only by its field constant and remove every power of factors meeting \(\Delta r=0\). These are precisely the separate pivot guard and the older excluded physical pair at this fixed scale.

Factor the remaining \(r\) support exactly, verifying each irreducible and the full multiply-back; every irreducible degree is retained. In the actual field of each factor, without the padded-leader assumption, rebuild the two genuine inverse cubics from the three normalized low reads. Their coefficients are checked against the just-projected polynomials by independently multiplying by \(\Delta^3\). Take their exact common finite \(b\) factor and use the fixed-pencil proof's \(\alpha\) guard, full \(Lq-D(Z)(Z+a-S)\) constant check, reflected nonzero/distinct conditions, ordered reverse norm and direct original reverse comparison on any retained unit-leader part. Any unexpected simultaneous zero of the affine reverse coefficients is OPEN rather than silently removed. The candidate norm polynomial is not treated as a solution; finite root checks and all guards are necessary. If the true cubics both specialize identically zero or the surviving clock comparison remains, report the exact scope OPEN. Else a verified empty result excludes precisely this guarded fixed-scale branch, independently of \(F,M\). There is no whole-scale exclusion when \(\Delta=0\).

## 3. Cost and held run

This is one fixed-scale determinant with a degree-36 bound on \(r\) factors, followed by a \(b\)-algebra of degree at most three for each verified \(r\) factor. The reciprocal projection uses fewer rows per norm and handles pivot drops without dividing by \(\Delta\), but even the improved nonvertical cap would leave a degree-54 \(u\)-support and a reverse \(v\) completion. The present pilot compares the more direct pivot-guarded inverse route on one known scale; it does not reconstruct a global coefficient projection or suggest a scale sweep.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    timeout 25s python3 replay.py /path/to/ai-generated/research

One invocation, no scale selector or fallback. Python 3.10+; FLINT 0.9.0 is used only to factor/verify the one degree-at-most-36 ground-field \(r\) polynomial. The coefficient and extension arithmetic is otherwise stdlib. The program caps 20 seconds wall, 18 seconds CPU, 1 GiB address space, 16 KiB output file size and 256 KiB authenticated reads. The wrapper flushes after every mathematical check before exiting without FLINT teardown. Unexpected input/degrees, caps, and an all-zero projection are not exclusions. This artifact is held and unrun.
