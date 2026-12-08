# M6-double complete non-C(2) forward rank-two exclusion

**Theorem.** There is no original real ordinary lower triangular width-twenty order-fourteen tableau with rank tuple
\[
                    (e_6,e_7,e_8,e_9,e_{10},e_{11})=(13,15,17,18,19,20),
\]
zero reverse invariant core, live numerical \(q\)-pools, forward invariant rank two, and failure of \(C(2)\). In particular the possible nonliteral opposite-pool invariant pair is excluded, not assumed away. The same local pair argument below applies to an anchored visible-fourth \(C(2)\) cell whenever the ordinary-zero dirty fibre at the complementary reflected pole has exactly two physical rows and some genuine \(F_3\) component is nonzero on that fibre (with all other signed support of that component absent there or literal, as earned by cubic hiding).

Other forward ranks, a \(C(2)\) cubic supported on a larger nonliteral fibre, and nonzero reverse cores remain separate.

## 1. Exact transfer of the physical zero-row argument

Use the [common live rank dispatch](../dirk14-width-twenty-marked-full-eleven-m5-m6-corefree-live-rank-dispatch/README.md). The actual \(F_3\subset U\) follows from cubic hiding and \(f_3\ge2\) from failure of \(C(2)\), so \(F_3=U\). It is supported on literal \(K\) plus at most the genuine affine pole \(\rho\) of \(d=qL(C)\). The [common original zero-row proof](../dirk14-width-twenty-marked-full-eleven-m5-corefree-nonc2-rank-two-complete/README.md), §§1–2 and initial anchored part of §3, transfers to this M6 placement precisely as established in §6 of the [surplus-E8 coprime proof](../dirk14-width-twenty-marked-full-eleven-m6-corefree-live-coprime-full-refund/README.md). For clarity, its rank and physical-zero argument uses only \(M_5\subset q\mathcal P_3,\ q\perp E_7\), the genuine degree-ten \(d\) pairing and the original high bands
\[
 F_6=U+h\mathcal P_3,\quad F_7=(F_6+CF_6)+\delta\mathbb RL_7(\mathbf c),
                         \quad M_6=q\mathcal P_4.
\]
It gives \(f_4=3,f_5=4,\ U\subset F_4\subset F_5\); its scalar rank-one error and the genuine five sixth-layer generators give a zero **raw physical row** of \(A\), not just a projected zero. Consequently the tableau may be triangularly permuted to put its actual zero row first. The old subsequent equality \(E_8=E_7+CE_7\) is not transferred.

Now the high flag is anchored (\(\delta=0\)); there are exactly two nonterminal weighted cleans, the origin and one proper root \(r\) of \(D=L_7'/56\), along with the paid literal terminal \(c_s=1,b_s\ne0,Ae_s=0\). The visible fourth may be scaled to \(Lf=P\) on physical dirties, where \(P=D/[429(x-r)]\) is the fixed monic complementary quintic. Its ordinary weighted product is \(bf=qL T_1(C)\), \(\deg T_1\le1\).

The invariant alternatives were earned in that common rank-two proof from the genuine grade-six square of every \(F_3\)-vector: any local ordinary-zero dirty \(q\)-kernel that is a subspace of \(F_3=U\) must be totally isotropic for its nondegenerate signed diagonal form. For a block of \(n\) raw nonzero \(q\) values it has dimension \(n-1\), so \(n\le2\). For two coordinates the first and second signed moments force the kernel's generator to have equal amplitudes, and the two raw signed weights to be opposite. Since nonliteral cubic support is only at the one actual \(L\)-pole, the alternatives are
\[
                 U=K\quad\text{or}\quad
                 U=K+\mathbb R I_\rho,\quad \dim K=1,
\]
where \(I_\rho\) is the literal indicator on the two ordinary-zero dirty rows at the genuine \(L\)-pole \(\rho\), with raw opposite nonzero signed weights.

The first alternative is excluded for all \(L\) and forward factors \(R\) by the [complete anchored literal full-refund rank-two proof](../dirk14-width-twenty-marked-full-eleven-m6-corefree-live-rank-two-literal-full-refund/README.md). This includes active/shared poles and the actual M6 extra \(E_8\) direction. It remains to handle the actual nonliteral pair.

## 2. The two physical ordinary-zero peers exclude the complementary pole

Write the genuinely affine \(L=x-\rho\) after normalization. As its physical dirty pole exists, the undivided \(Lf=P\) forces \(P(\rho)=0\). The root is proper and simple, different from \(r\). Set \(Z=P/L\) of degree four, with \(Z(\rho)\ne0\).

The two nonliteral ordinary-zero dirty rows in \(I_\rho\) have opposite nonzero raw \(q\)-values. The actual local \(E_7\) trace at \(\rho\) is full: a localized annihilating row would belong to \(q\mathcal P_4\), whose polynomial would have too many other live dirty roots. On its dirty coordinates this trace is generated only by \(1,I_\rho,h\), since literal axes are not dirties. Thus at most three physical dirties occur there; any third is ordinary-weighted (there are exactly two ordinary-zero dirty coordinates, by the \(U\) dimension). Its \(f\)-value must be zero because \(bf=qL T_1\) and \(L(\rho)=0\).

The actual product \(I_\rho\odot f\) belongs to true grade seven (\(I_\rho\in F_3=U,\ f\in F_4\)); hence its signed sum is zero by \(q\perp E_7\). This gives
\[
                            \sum_{i\in \operatorname{supp} I_\rho}q_i f_i=0 .
\]
Off \(\rho\) the physical \(f\)-value on every dirty is \(Z(c_i)\). The actual \(qf\) sum and scalar \(qZ\) sum both vanish in the true low grades. At the two-member opposite pool the \(Z\) sum is zero, and their \(f\)-sum was just proved zero. Therefore a putative third ordinary-weighted dirty at \(\rho\) would give
\[
                             q_i Z(\rho)=0,
\]
which contradicts both nonzero factors. Consequently **every** dirty weight \(b_i\) at \(\rho\) is zero.

This remaining ordinary-invisible pole is impossible by the following original reverse first-current argument, which uses the physical anchor and proper clean, not \(C(2)\). The true contrast
\[
                             b Z-dT_1=b(Z-f)
\]
is supported on weighted cleans only: equality \(f=Z\) holds at dirties off the pole, and all weights are zero at that pole. Its scalar degree is four, its mark is in \(M_4=d\mathcal P_1\). Multiplying by \(1-c\) removes terminal and makes a true reflected grade-five input \(\theta\), with scalar model \((1-x)Z(x)\). Its marked part is in \(M_5=d\mathcal P_2\). In reflected chronology, \(N=A^{\mathsf T}\) with reversed physical order and \(Y=I-C\), both the genuine primitive error and commutator \(YN-NY-N^2\) lie in \(M_6=q\mathcal P_4\) and \(M_7^0=q\mathcal P_5\), respectively. This follows from the actual scalar integration-by-parts and two marked advances, using \(yJ-Jy=J^2\); all terminal coefficients are zero.

Its first nonzero reflected physical input is precisely the proper clean \(r\): the origin is physically first in forward order, terminal was killed, and \(b_r(1-r)Z(r)\ne0\). The actual first-current commutator there equals minus its squared physical diagonal times that input, while its \(M_7^0\) value is zero since \(q_r=0\). Hence that proper diagonal is zero. But its original forward diagonal is
\[
                      \frac{J(xP)(r)}{rP(r)}\ne0 ,
\]
the fixed nonzero primitive from the original clean column, proved in the common dispatch. This is a contradiction.

For the stated broader local corollary, if the genuine cubic component is nonzero on the exactly two ordinary-zero dirty coordinates at the single pole, its first and second signed moments (other support only literal by cubic hiding) make that component a nonzero multiple of their opposite-pool indicator. Its mixed moment with the visible fourth gives the same vanishing sum on the pair; literal contributions have zero \(q\). The local full trace gives at most one additional dirty weighted peer even if other invariant dimensions are supported at other clocks, so the identical reasoning rules out that actual configuration. No cubic component on a larger block is assumed to obey these two-amplitude formulas.

Both actual invariant alternatives for failure of \(C(2)\) are now excluded. This completes the stated real rank-two scoped theorem.

## Replay

The proof is the physical grade-seven mixed moment and the genuine reverse proper-clean first-current obstruction, combined with the exact literal full-refund endpoint. The direct inputs and their fixed arithmetic remain pinned. It makes no whole-tableau Lean or unrestricted stage-floor claim.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
