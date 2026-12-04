# The marked full-eleven C(2) rank has a two-dimensional forward core cap and a Lobatto edge

**Necessary conditions.** In a real ordinary lower triangular 20-stage order-14 tableau with actual
\[
              (e_6,e_7,e_{11})=(12,14,20),qquad \mathbf e_s\in E_7 ,
\]
let \(z\) be the maximal clock-invariant pure dimension inside \(F_6\) and \(k\) the maximal clock-invariant dimension of the signed \(M_6=\operatorname{Ann}E_7\). Then \(z\le2,k\le4\). The numerical head map induced by ordinary weight multiplication between their clock polynomial bands either vanishes or is injective, with multiplier degree at most \(1+z-k\). If \(k=4\), the original signed numerical weights pool exactly to the fixed eight-point Lobatto quadrature, with \(W_1=b_s>0\); in that case
\[
                        e_8\ge16,qquad e_9\ge17,qquad e_{10}\ge18.
\]
If \((e_8,e_9)=(16,17)\), the actual \(M_5=\operatorname{Ann}E_8\) is exactly the invariant adjoint core. None of these statements assumes individual ordinary weights positive, an imposed clock ordering, or nonzero diagonals. They are about this marked rank cell, not a new overall stage bound.

Use grade equal to tree order minus one, \(E_j,F_j\) for the actual numerical and pure spaces and \(C\) for the physical diagonal clock. The rank \(f_6=5\) forces \(C(2)\) by the paid genuine pure inequality \(f_6\ge f_3+4\); thus the initial physical row is zero and \(f_3=1\). The scalar relation with that initial origin gives \(f_7=6\), and outgoing Hermite at the true unit gain gives \(F_7=F_6+CF_6\). Full \(E_{11}\) means original \(D_1=D_2=0\); the actual terminal scalar equations with \(b_s\ne0\) give \(c_s=1,A\mathbf e_s=0\). There is no normalization here. The actual \(E_7\) mark now makes \(F_6,F_7\) terminal-zero by the grade-thirteen pure pairing. In contrast \(\mathbf e_s\notin E_6\): pairing a proposed scalar profile with \(b(1-c)\mathcal P_6(c)\) forces it zero by the real weighted Gram, and then the pure part cannot carry nonzero weight.

## 1. Forward cap and the actual one-exit bands

The outgoing three-detector bound caps any invariant \(U_f\subset F_6\) by three. Suppose it had dimension three; mod that core the actual grade-six space is two-dimensional. If \(f_5=4\), its image cannot already fill two dimensions: \(CF_5\subset F_6\) would then make all of \(F_6\) invariant. It must be a line, so \(F_5=U_f+w\), and the next two true unit gains give the impossible [invariant-core single-head bands](../dirk14-weighted-fifth-debut-invariant-core/README.md). If \(f_5=3\), the zero image is impossible by the incoming unit pure gain from \(f_4=2\); the full two-dimensional image is impossible as just seen. The resulting line cannot be invariant because that would extend the three-dimensional invariant pure core. Therefore \(CF_4\subset F_5\) forces the grade-four image zero and \(F_4=F_5\cap U_f\) invariant, contradicting the outgoing unit gain. This proves \(z\le2\).

In reflected coordinates let \(M_j^0\) denote the terminal-zero part of the actual \(M_j=\operatorname{Ann}E_{13-j}\). The two relevant signed spaces are \(M_6=M_6^0\), of dimension six, and \(M_7^0\), of dimension seven. The genuine clock and transpose advances preserve terminal zero. The invariant signed cap four is the three-detector requirement of at least three directions in \(M_7^0/U_r\), for an invariant \(U_r\subset M_6\). Neither signed space is clock invariant. For \(M_6\) the outgoing test contradicts its unit gain. If \(M_7^0\) were invariant then \(E_6+\mathbb R\mathbf e_s\) would be invariant. For \(f\in F_6\), write in that case \(Cf=H(c)+f'+\alpha\mathbf e_s\) with \(\deg H\le6\) and \(f'\in F_6\). At the true initial row, \(H(0)=0\). Testing against \(b(1-c)\mathcal P_5(c)\) has the actual grade-thirteen budget even for \(Cf\). It forces \(H=0\) by the positive \(x(1-x)\) Gram after dividing by \(x\), and then the terminal values give \(\alpha=0\). This would make \(F_6\) invariant, impossible.

The real one-exit argument now gives the actual bands
\[
\begin{aligned}
  F_6&=U_f+w\mathcal P_{4-z}, & F_7&=U_f+w\mathcal P_{5-z},\\
  M_6&=U_r+\eta\mathcal P_{5-k}, & M_7^0&=U_r+\eta\mathcal P_{6-k}.
\end{aligned}
\]
For example, after the Euclidean orthogonal split off the invariant core, requiring successive clock multiples of a vector to stay in the given grade costs at most one dimension per step, since that grade has a single exit. A nonzero such vector spans by its initial powers (earlier first dependence would generate a second invariant part). The genuine last step pays the next power. The effective numerical \(\eta\)-support has at least \(8-k\) labels, since otherwise its grade-seven band would be invariant. The head is taken perpendicular to \(U_r\) on each local clock.

## 2. Real weighted coupling and the fixed Lobatto branch

Ordinary multiplication by \(b\) sends the pure spaces \(F_6,F_7\) into the indicated signed spaces \(M_6,M_7^0\) by their true grade-thirteen pairings and terminal zero. It sends \(U_f\) into \(U_r\) because it commutes with the clock. Thus
\[
                         bw\equiv\eta P(c)\pmod{U_r}.
\]
Since all actual successive \(w\)-powers through exponent \(4-z\) already lie in \(F_6\), a nonzero \(P\) has degree at most \(1+z-k\): otherwise its first forbidden clock shift reaches degree \(6-k\) while still in \(M_6\), contradicted by comparison on at least \(8-k\) genuine \(\eta\)-labels. The nonzero map on a moving pure head is multiplication by this polynomial and is injective by the same dimension and root argument.

In particular \(k=4\) forces \(P=0\), and \(bF_7\subset U_r\). The genuine terminal axis has scalar lift
\[
                        \mathbf e_s=G(c)+f_s,qquad G=xD,quad D=L_7'/56,quad f_s\in F_7 .
\]
Indeed \(G(0)=0,G(1)=1\) by the true origin and terminal-zero pures, and the tests against \(b(1-c)\mathcal P_5\) make \(G/x\) the degree-six \(x(1-x)\)-orthogonal polynomial normalized at 1. Every local component of \(U_r\) separately kills summation. Thus, if \(W_a\) denotes the literal pool of ordinary weights at clock \(a\),
\[
                             W_aG(a)=b_s\mathbf1_{a=1}.
\]
The only possible nonzero pools are at the two endpoints and the six roots of \(D\). Interpolation together with division by \(x(1-x)D\) gives the fixed quadrature there, exact through degree thirteen. Its weights are positive by testing the endpoint polynomials \((1-x)D^2,xD^2\), and the interior polynomials \(x(1-x)(D/(x-a))^2\), respectively. This also gives \(W_1=b_s>0\). No individual sign among raw stages at the same clock is inferred. At any non-Lobatto clock, the full individual \(b\)-covector on that clock belongs to the local invariant adjoint core, by localizing the actual terminal profile weighted by \(b\).

## 3. The four-dimensional adjoint core cannot occur before the double rank exits

Assume \(k=4\), so \(M_6=U_r+\eta\mathcal P_1\) and \(M_7^0=U_r+\eta\mathcal P_2\). Earlier true ranks obey
\[
                      M_j\subset U_r+\eta\mathcal P_{j-1-k},
                                  \qquad 2\le j\le6.
\]
This is the exact earlier-grade cap by advancing clock powers through \(M_6\) and comparing numerator degrees at the actual head labels. All these spaces are terminal-zero by the earned \(E_7\) mark.

If \(M_5\) had dimension five, it would equal \(U_r+\mathbb R\eta\). The [weighted invariant-core refunded obstruction](../dirk14-weighted-fifth-debut-invariant-core/README.md) now applies to the actual **reversed linear test**, obtained by projecting off the same-clock invariant core \(U_r\). For the signed scalar base \(v=b\), genuine reflected primitive defects on \(vP\) lie in \(M_{m+1}\) at scalar degree \(m=5,6\); the marked \(\eta q\) with \(\deg q\le m-5\) has that same budget since \(\eta\in M_5\). The true degree-five scalar commutator lies in \(M_7^0\). The correction for the projected primitive is in \(\pi NU_r\subset\eta'\mathcal P_1\), for the commutator in \(\pi(NU_r+YNU_r+N^2U_r)\subset\eta'\mathcal P_2\). The induced scalar functional still has the exact moments because the removed core kills summation. These are precisely the genuine weighted fifth-debut inputs, contradiction.

Hence \(\dim M_5\le4\). From the actual nonzero cubic defect \(D_3\) the terminal-zero spaces cannot plateau through these grades (an invariant quotient would erase both \(D_2=0\) and \(D_3\), forcing incompatible first proper diagonals); thus \(\dim M_4\le3\), \(\dim M_3\le2\). These are the stated lower ranks on \(e_8,e_9,e_{10}\). If \(\dim M_5=4,\dim M_4=3\) and \(M_5\ne U_r\), then \(M_4=M_5\cap U_r\) by the earlier cap and dimensions. Its genuine clock advance stays in that intersection, making it invariant, impossible at a unit signed exit. Thus in the specified rank pair \(M_5=U_r\).

## Replay

Both exact paths check the forward cap, degree allocations and actual adjoint rank windows; they pin the weighted fifth-debut and terminal polynomial inputs. This is a mathematical proof, not a new whole-tableau Lean result or an unrestricted improvement to the real interval \(20\) to \(21\).
