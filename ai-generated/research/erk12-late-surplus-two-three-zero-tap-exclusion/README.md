# Stage 11 must use stage 10 in the aligned two/three chart

**Theorem.** On the real nineteen-stage aligned full-spread, one-adjoint-escape ERK12 chart with primal and adjoint head lengths \((2,3)\), the original coefficient \(A_{11,10}\) is **nonzero**. In particular the alternative in which the two tenth-level rows are interchangeable is impossible. The [forward block theorem](../erk12-late-surplus-two-three-forward-barycentric-block/README.md) now gives, in the original numbering,
\[
 A_{12,11}=0,\qquad A_{12,10}\ne0,\qquad
 \det A_{\{13,14\},\{11,12\}}\ne0
\]
with **all four entries** of that block nonzero. Indeed 11 and 12 can now be interchanged, and the theorem again makes the new \(A_{11,10}\) nonzero. This does **not** exclude \(A_{11,10}\ne0\), other nineteen-stage charts, or change the unrestricted real stage interval. An integer eliminant below is used only to constrain a *projection*; an abscissa satisfying it is not a tableau.

## 1. Two known scalar polynomials give a single necessary equation, on both tap branches

Use the [genuine normalized inlet](../erk12-late-surplus-two-layer-q-first-both-fits-regular/README.md), with \(t=c_3,\ z=c_6/t,\ r=c_8/t,\ x=c_{10}/t,\ y=c_{11}/t\), and put \(Jq(Y)=\int_0^Yq(u)\,du\). In its notation write \(K=Y(Y-2)(Y-z)\), \(E_r=(Y-1)K\), \(E=(Y-r)E_r\), \(B_r=JE_r\), and \(p_\star=-KK'-5C_*E_r+5\tau B_r\). These involve **neither** new clock \(x,y\) **nor** the scale \(t\). In forming \(C_*,\tau\) one may use \(M_r=-B_*(r)/D(r)\); both \(D(r),M_r\) are nonzero. The scalar model of the original grade-five charge vanishing through the first ten stages is \(p_\star+(5\tau-\delta_x)E\).

Consider the two physical scalar polynomials
\[
 S_0(X)\coloneqq (Jp_\star)(X/t),\qquad S_1(X)\coloneqq (JE)(X/t).       \tag{1}
\]
They are linearly independent: \(E(2)=0\) while \(p_\star(2)=-4\tau/3\ne0\). Both have a double zero at the origin. Here grade is tree order minus one.

**Claim.** Some nonzero linear combination of (1) is the scalar model of a true grade-six formal tree column zero at physical stages 1 through 12.

* If \(A_{11,10}\ne0\), the [original commutator proof](../erk12-late-surplus-two-three-inlet-grid-dispatch/README.md) makes \(A/t\) applied to the charge adjusted at \(x\) zero through 12. Its model is the corresponding combination (1).
* If \(A_{11,10}=0\), the original stages 10 and 11 can be interchanged while preserving the earlier nine rows, all ordinary conditions and this chart. Construct the charges adjusted at \(x\) and at \(y\) on this same labelled tableau (undo the interchange of coordinates on the second). Both vanish through the first nine; their advances under \(A/t\) are zero through the first eleven because both receivers have only the first nine stages as possible donors. The two change-of-charge coefficients differ: the [nonzero original eleventh charge](../erk12-late-surplus-two-three-eleventh-grade-five-rank/README.md) gives \(E(y)(\delta_y-\delta_x)\ne0\). Their advances therefore have independent scalar models spanning exactly (1). One additional numerical coordinate (stage 12) has a nontrivial kernel on their two-dimensional span. Its nonzero member proves the claim without dividing by either of the two taps into stage 12.

By the [prefix Hermite law](../erk12-late-surplus-two-three-prefix-hermite-law/README.md) the space of scalar models in the claim lies in \(\operatorname{span}\{F,P\}\): here \(F=XD_5(X)\) has a *simple* zero at the origin, and \(P\) is the actual seven-point rational-data interpolant. The [nonzero primary moment](../erk12-late-surplus-two-three-primary-clock-recovery/README.md) and \(m_2(F)=0\) show that the nonzero double-zero model in the claim has nonzero \(m_2\); \(m_j(S)=\int_0^1(1-X)^jS(X)\,dX\). Its four scaled moments are proportional to \((1,d,d^2,d^3)\) for \(d=1-c_{17}\ne0\).

Compute the moment rows \(u,v\) of (1), dividing entries \(j=2,3,4,5\) respectively by \(1,3,8,20\). With indices 0 through 3 let \(w_{ij}=u_iv_j-u_jv_i\). The [line/cubic determinant](../erk12-late-surplus-two-three-two-clock-pole-filter/README.md) is the following necessary equation on \(z,r,t\) **alone**:
\[
 0=\det\begin{pmatrix}
 w_{23}&-w_{13}&w_{12}\\
 -w_{13}&w_{12}+w_{03}&-w_{02}\\
 w_{12}&-w_{02}&w_{01}
 \end{pmatrix}.                                                       \tag{2}
\]
It also vanishes if the two moment rows are dependent. This proves the gate independently of the elimination; no residue or unknown free matrix entry appears in it.

For every such pair (1), the [general two-dimensional moment-plane lemma](../erk12-two-dimensional-moment-plane-scale-finiteness/README.md) proves that after clearing scale powers and removing a common factor, (2) is a nonzero polynomial of degree at most eighteen in the scale. No generic choice of its coefficients is required.

## 2. Which integer equations does a hypothetical zero tap actually satisfy?

From now on suppose \(A_{11,10}=0\). The [two actual original tenth roots](../erk12-late-surplus-two-three-inlet-grid-dispatch/README.md) give \(f_r=s_0=s_1=0\) on \(z,r,t\), with respective multidegrees \((4,4,5),(20,11,5),(20,10,5)\). Here \(A_2=aY^2+bY+c\) has the distinct two roots \(x,y\), and \(s_0,s_1\) are the cleared remainder coefficients of \(Z_q\bmod A_2\), with separate integer contents and the common nonzero factor \(z-2\) removed. Thus \(a\ne0\). The [quartic leading-coefficient theorem](../erk12-late-surplus-two-three-simultaneous-leading-scale/README.md) gives \(H=[r^4]f_r\ne0\). Real \(z\) is not 0, 1 or 2, and [3, \(5/3\), 4 are already excluded](../erk12-late-surplus-two-three-nodal-moment-obstruction/README.md).

Use the [two regular primitive \(r\)-resultants](../erk12-late-surplus-two-three-one-free-clock/README.md), \(P_0(z,t),P_1(z,t)\), of bidegrees \((71,55),(73,60)\). The only factors removed from the raw resultants on real inlets are nonzero constants, excluded values of \(z\), the negative-discriminant \(9z^2-46z+60\), and \(H\); hence \(P_0=P_1=0\). Define three additional necessary hosts \(D_0,D_1,D_2\) by taking the primitive \(t\)-resultants of the pairs \((f_r,s_0),(f_r,s_1),(s_1,s_0)\). Removing factors \(z^{15}r^5,\ z^{10},\ z^{10}a^{10}\), respectively, leaves bidegrees \((105,55),(110,60),(110,55)\) in \(z,r\). The replay verifies these exact polynomial divisions against the original equations; the three hosts all vanish on the chart. The specialized implications are padded resultant implications, so further degree drops do not erase a true finite common root.

## 3. Prove characteristic-zero divisibility before using a finite prime

Let \(U=\mathrm{Res}_t(P_0,P_1)\in\mathbb Z[z]\) with primitive integer input normalizations. The Sylvester determinant is homogeneous of degrees 60 and 55 in the respective coefficient rows. **Before any evaluation** this gives \(\deg_z U\le 71\cdot60+73\cdot55=8275\). The polynomial is nonzero modulo 1009, where its degree is 8190.

Two further exact polynomials account for possible zero/infinite scale readings. For \(j=0,5\), take the \(t^j\) coefficients of each of \(f_r,s_0,s_1\), take the three pairwise \(r\)-resultants, and factor their characteristic-zero gcd. Let \(N_{16}\) be its unique degree-16 factor for \(j=0\); let \(N_8\) be its unique degree-8 factor for \(j=5\). Both are primitive and irreducible. With primitive integer factors, put
\[
\begin{split}
 D={}&z^{1316}(z-1)^{18}(z-2)^{204}(z-4)^{27}
      (3z^2-9z+4)^{10}(3z^2-15z+20)^{70}\\
    &{}\cdot(3z^2-6z-4)^{18}(9z^3-39z^2+50z-12)^{20}N_{16}N_8 .
\end{split}                                                           \tag{3}
\]
Crucially **in characteristic zero**, \(D\mid U\) and \(\deg(U/D)\le6345\). Here is a compact reproducible certificate, not a list of sampled remainders. Compute the exact integer determinant \(U(-i)\) for each \(1\le i\le8276\); the two specialized \(t\)-degrees stay 55 and 60 at each point. Every \(D(-i)\) is nonzero and divides \(U(-i)\) in the integers. For the 8276 exact quotients all order-6346 consecutive finite differences are identically zero. An exact integer polynomial convolution with the signed binomial coefficients checks them all. Thus one rational polynomial \(V\) of degree at most 6345 takes these quotient values. Since \(\deg D=1845\), \(U-DV\) has degree at most \(\max(8275,1845+6345)=8275\) and 8276 different rational zeros, proving the identity. Primitivity of \(D\) gives \(V\in\mathbb Z[z]\) by Gauss's lemma. The modular degree 8190 of \(U\), with \(D\) retaining degree 1845, proves equality in the quotient degree bound and a **unit leading coefficient for \(V\) at 1009**. The intermediate integer sample list and the expanded resultant are not needed as public data.

## 4. Non-boundary roots cannot lift

Suppose \(D(z)\ne0\). Then \(V(z)=0\), so \(z\) is algebraic and integral at every extension of the 1009-adic valuation, by the preceding unit-leading equation. Also \(D_0(z,r)=D_2(z,r)=0\). The modular gcd of \(\bar V\) and the padded \(r\)-resultant \(\mathrm{Res}_r(\bar D_0,\bar D_2)\) is squarefree of degree **514**. Its irreducible factor degrees, counting repeats, are
\[
             1,1,1,1,\ 2,\ 3,\ 5,\ 9,\ 11,\ 16,\ 55,\ 92,\ 112,\ 205.   \tag{4}
\]
This gcd is only a necessary residual constraint, not an assumed characteristic-zero factorization.

At each factor in (4), work in its *full* finite field. At least one original \(D_i\) retains its full \(r\)-degree. The common \(r\)-gcd is linear, so \(r\) is integral with its unique forced residue. Then at least one of \(f_r,s_0,s_1\) retains its full \(t\)-degree five; the common scale gcd is linear with **nonzero** residue. Thus \(t\) is also integral, and the scale and every denominator used in (1)–(2) are units at this place. The replay calculates (2) at all fourteen resulting original triples; every determinant is nonzero. This contradicts the characteristic-zero identity (2) on any lift. Neither a free tableau coefficient nor a residue for \(x\) or \(y\) is selected. In particular, collisions at a bad reduction are never silently removed.

## 5. Exhaust the boundary over the actual number fields

If \(D(z)=0\), the factors \(z,z-1,z-2,z-4\) are the already addressed clocks; \(3z^2-15z+20\) has negative discriminant. For each other small factor take the full field \(K=\mathbb Q[z]/(h)\). The exact \(r\)-gcd of all \(D_i\) over \(K\) gives:
* \(3z^2-9z+4\): gcd one.
* \(3z^2-6z-4\): gcd degree six, squarefree part degree three. After the original \(r\)-guards, the three-dimensional reduced algebra has no nonzero \(t\)-root of the three original scale equations. Division in this algebra splits a component on encountering a zero divisor.
* \(9z^3-39z^2+50z-12\): gcd degree ten, squarefree part degree one, excluded by the original \(r\)-guards.

For \(h=N_{16}\) or \(N_8\), take respectively the constant or leading scale coefficients in \(K[r]\). All three have a **literal linear gcd**, whose root \(r_*\in K\) also satisfies every \(D_i\) exactly. To check no other candidate \(r\) is omitted, use one good unramified 1009-adic place of this field: reduce using an irreducible simple factor of \(\bar h\) with a unit-leading \(D_i\). For each such residue used here the common \(r\)-gcd has degree one. Because \(D_i(z,R)\) has a unit leader at this place, the characteristic-zero monic gcd has integral coefficients there and degree at most one (a monic common divisor reduces with its degree). Hence the exhibited \(r_*\) is the **only** actual possibility in the algebraic closure, not merely the only residue. Over \(K\) itself, substituting \(r_*\) into all three original scale equations gives exactly \(t\) as their gcd for \(N_{16}\), and exactly \(u\) as the gcd of their degree-five homogenizations evaluated at \(t=1/u\) for \(N_8\). Thus only zero or infinity, respectively, is admitted. Neither is an actual nonzero finite scale.

These two fields have total degree 24 and account for the exceptional zero and infinite scale readings omitted from (4) *by proved integer division*, not by throwing away vanishing residues. The multiplicities in (3) are not counts of tableaux. This completes the contradiction and the theorem.

**Replay.** Run `python3 check.py` with SymPy and python-flint. It reconstructs the original inputs, certifies the integer resultant identity, evaluates the full residue fields, and recomputes the exact boundary-field gcds. No giant intermediate or private cache is required. The heavy integer part measured **537.2 s** in two recorded segments on the reference executor (269.44 s through point 4608; 267.75 s for restart, remaining points and exact convolution). To make interruptions harmless, use `python3 check.py --checkpoint-dir /path/to/your/scratch`. It stores completed 256-point blocks there, the last of length 84, and rechecks each against the committed 33-entry `integer-blocks.sha256` before any reuse. A complete validated-checkpoint replay, including source reconstruction and the full field work, took 65.0 s. A missing block is regenerated from the pinned integer inputs. Without the option it recomputes every block and writes no data; the canonical repository contains hashes rather than the large sample array. `--small-only` independently replays all fields, modular projections and scale gates but deliberately skips the integer interpolation; it is not a full proof replay. This is a written characteristic-zero proof and exact arithmetic replay, not a native Lean theorem.
