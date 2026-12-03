# Original real DIRK14: exact scalar leakage in the pure grade-eight through thirteen flags

**Exact scope.** This is a structural result on the original real ordinary width-19 order-14 tableau with full \(E_{11}\), at any one of its four possible true double gains. We assume only the originals already bound by the [full-eleven dispatcher](../dirk14-width-nineteen-full-eleven-dispatch/README.md): literal zero first row, \(Ae_s=0\), and the true grade-seven terminal relation \(e_s=G(c)+F_7\), \(G=XD,\ D=L_7'/56\). Some of those branches have separate exclusions; this is a local flag theorem, not a new width bound. Its final specialization additionally uses original M6, \(k=z=2\), and the genuine escaping-square direction.

## 1. The scalar defect that is actually unavoidable

Write \(I p(X)=\int_0^X p(t)\,dt\), \(L=L_7\) for the fixed shifted Legendre polynomial, and \(H=(X-1)G\). Since \((C-I)e_s=0\), the original terminal identity gives \(H(c)\in F_8\) genuinely (by one clock advance). Also \(Ae_s=0\), and the advance of the grade-seven model has scalar part \(IG\); consequently \((IG)(c)\in F_8\). Both are genuine errors, not just vectors in \(E_8\). Subtract the common degree-eight leading part, defining
\[
 T(X)\coloneqq (IG)(X)-\tfrac18 H(X)
       =\frac{X}{56}\bigl(L(X)+(1-X)L'(X)/7\bigr)\in\mathcal P_7 .
 \tag{1}
\]
The equality follows by integration by parts and the exact shifted Legendre equation \((X(1-X)L')'=-56L\). In particular the nonzero scalar \(T(c)\) is a genuine pure \(F_8\) vector.

At every root \(r\ne0\) of \(H\) its value is \(rL(r)/56\): at \(1\) this is \(1/56\), and at the six fixed proper roots \(L'=0\) and \(L\ne0\). Nonvanishing of \(L\) at those proper roots follows either from the original Legendre orthogonality and simple roots or directly from the fixed coprime check in the replay. At \(0\), \(T(0)=0\).

## 2. All actual scalar leakage, exactly

For \(8\le j\le13\) put
\[
 T_i(X)\coloneqq \operatorname{rem}_H(X^iT(X)),
                  \qquad 0\le i\le j-8 .
 \tag{2}
\]
This is ordinary polynomial reduction before evaluation. Then on the original physical tableau
\[
    F_j\cap\mathcal P_7(c)
        =\operatorname{span}_{\mathbb R}\{T_i(c):0\le i\le j-8\},
                         \qquad \dim=j-7 .
 \tag{3}
\]

For the lower dimension, \(C^i T(c)\) is genuinely in \(F_{8+i}\). The multiple of \(H(c)\) removed in (2) is also genuine: the quotient has degree at most \(i-1\) for \(i\ge1\) and zero for \(i=0\), so multiplying the actual \(H(c)\in F_8\) by it is paid before or at the claimed grade. Thus all listed \(T_i(c)\) lie in \(F_j\). A polynomial dependence among the \(T_i\) would say \(H\mid T R\) for some \(R\in\mathcal P_{j-8}\). Since \(T\) is nonzero at the seven nonzero fixed roots of \(H\), \(R\) would vanish at all seven. Its degree is at most five, so \(R=0\). The original \(\mathcal P_7(c)\) injection (from the grade-seven scalar separation in the dispatcher) transfers this polynomial independence to the actual stage vectors.

For the upper dimension, any actual scalar \(p(c)\in F_j\), \(\deg p\le7\), satisfies \(p(0)=0\) by the literal origin, and all true ordinary tests
\[
                 \int_0^1 X^a p(X)\,dX=0,\qquad 0\le a\le13-j .
\]
These use stage grade \(a+j\le13\) for the pure test and ordinary degree \(a+7\le12\) for the scalar integral. The indicated \(14-j\) integral functionals and the origin evaluation are independent on \(\mathcal P_7\): in a possible linear relation write the integral part as pairing with \(q\in\mathcal P_{13-j}\), and evaluate it on \(Xq\). This test has degree at most six, vanishes at the origin, and gives the strictly positive \(\int_0^1 Xq(X)^2\,dX\) if \(q\ne0\). Then the coefficient of the remaining origin functional is also zero. Their common nullspace thus has dimension \(8-(14-j)-1=j-7\). This proves (3) over the real field without any unearned higher pure/terminal rank.

## 3. Genuine M6 escaping-square pure flags

In the original \(M_6\), \(k=z=2\) case, use the [actual numerical spaces \(B_8,B_9,B_{10}\)](../dirk14-m6-original-low-core-exits/README.md). Suppose \(v\in F_4\) is the actual normalized escape and its true square \(v^2\notin B_8\), for example when the second real reverse axis has \(e(v^2)\ne0\) as in the [escaping cube result](../dirk14-m6-two-two-live-bw-escaping-true-cube-unsaturated-transfer/README.md). In the latter description, \(e\) is in \(U_r\), so \(v^2\notin B_j\) for \(8\le j\le10\). In fact \(v^2\notin B_8\) alone also implies this throughout: \(B_8\) has codimension one in \(E_8\), \(M_5\cap U_r=\mathbb R d\) from the original noninvariant \(M_4\), and \(M_5=\operatorname{Ann}E_8\). Thus \(E_8\) is not contained in \(V=\operatorname{Ann}U_r\) and its one extra direction has a nonzero \(e\) read. True \(d\) kills \(v^2\) by grade eight.

Consequently the exact dimensions give \(E_j=B_j+\mathbb R v^2\) for \(j=8,9,10\). Its actual pure part is
\[
 F_j=\bigl(U_f\oplus w\mathcal P_{j-4}(c)\bigr)
            \oplus\mathbb R v^2
            \oplus\operatorname{span}\{T_i(c):0\le i\le j-8\}.
 \tag{4}
\]
Indeed the head/core summands are true pure vectors by shifts of the original \(F_7\); \(v^2\) is pure by its true grade-four product. The displayed scalar complement in (3) consists of genuine pure profiles. Conversely subtract the actual pure head/core and square terms from any vector in \(F_j\), using the true \(E_j\) expression and the numerical formula \(B_j=\mathcal P_7(c)\oplus U_f\oplus w\mathcal P_{j-4}(c)\). What remains is in \(F_j\cap\mathcal P_7(c)\), exactly (3). All sums are direct by those actual numerical and extra-axis ranks.

In particular \((f_8,f_9,f_{10})=(9,11,13)\) under this last genuine-square guard. At the literal terminal every head/core and square term in (4) vanishes. The explicit scalar leakage \(T(1)=1/56\) does not. One must therefore not treat the true \(F_8\) as only the numerical head/core strip and the square, even in this controlled escaping branch. At any one headless proper formal clock off the \(e\) support, multiplication by \(v\) preserves the local \(V\) by the genuine \(d(v E_6)=0\) argument, so its \(v^2\) term is local core; any local detector that kills the core still has the exact scalar leakage (1) to account for.

## 4. Replay

Both stdlib modes verify the three canonical inputs. The small exact arithmetic independently constructs (1), checks its fixed-root residues and all six claimed scalar-flag moment budgets, and verifies the independence of the reduced polynomials (2). The general proof is the original rooted advance, degree and real orthogonality argument above; no native Lean or unrestricted improvement is claimed.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~
