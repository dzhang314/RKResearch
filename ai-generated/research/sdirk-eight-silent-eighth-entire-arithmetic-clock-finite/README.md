# The entire arithmetic head has finitely many genuine clock and ratio quadruples

On the real strict ten-stage order-eight SDIRK mixed-quintic, quadratic-reverse, arithmetic-head, silent-eighth chart there are at most **35,570 actual pairs** \((\gamma,c_4/\gamma)\) and at most **284,560 quadruples** \((\gamma,c_4/\gamma,c_5/\gamma,z)\), for each fixed choice of the literal head and rear embedding. The statement works over every characteristic-zero field by passing to its algebraic closure. There are no omitted reduced ranks, fifth slopes, or flat terminal-ratio fibers. It is not a count of tableaux, a certificate that any quadruple is realizable, or a global ten-stage impossibility proof. The strict real interval stays 10–11.

## Physical domain and the unconditional necessary rows

Use the [true two-slope and three-head construction](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-regular-fifth-slope-closed/README.md), the [arithmetic cross/signed fifth theorem](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-arithmetic-fifth-cross-zero/README.md), the [nonzero fourth](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-mixed-quintic-silent8-hole4/README.md), and the [true terminal ratio](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-mixed-quintic-silent8-tail-loss/README.md). One physical row, first, has nonzero quadratic defect and is ordinarily and reversely silent; the nine later physical clocks are distinct. Of them only physical eighth is ordinarily silent, and its actual reverse weight is nonzero. The shape has \(S=(X-\rho)L_4+\eta L_3,\ \eta\ne0\), and \(T\) has exact degree two. A shared ordinary sixth or seventh root is allowed; the [arithmetic fifth hole](../sdirk-eight-silent-eighth-arithmetic-fifth-hole-closed/README.md) is independently closed. Neither coprimality nor the absence of an early or terminal Gauss contact is assumed.

Write \(K=\mathbb Q(t,u),\ 2t^2=1,\ u^3-4u^2-u+2=0\), \(A=2+2t,B=3+4t,\ a=\gamma A,b=\gamma B,q=\gamma s,q_5=\gamma y,x=1-\gamma,c=x-\gamma u\). The three physical early reads define \(F=\Delta T\); \(z=F(x)/S(x)\) is the true finite terminal ratio. The genuine linear shape rows \(W_0,W_1,W_2,W_3\) are the calibrated terminal ratios, cofactor and terminal derivative from the cited pencil. The fifth gives the separate necessary quadratic-in-\(y\) graph \(Q_5(\gamma,s,y)=0\). Write \(E_3=(y-A)(y-B)(y-s)\). On the actual arithmetic cross,
\[
 J h_5=M:=JH_4(y)-\kappa E_3(s+y-6-4t).
\]
Hence the further *static*, linear shape row \(W_4=M F(q_5)-J\Delta S(q_5)\) is necessary. This construction does not invert either fifth slope or \(J\). The physical projective shape vector \((1,\rho,\eta)\) is nonzero; consequently every one of the ten three-by-three minors of these five rows vanishes, regardless of which two rows are independent.

## Primary and companion, with correct grades at all fibers

Let \(h=m_{012}\), \(j=m_{013}\) after the following source divisions, in the order
\[
 U=(\gamma,s-A,s-B,x-a,x-b,c-a,c-b,x-q,c-q,H_4(s)).
\]
For \(h\) the exponents are \((4,2,2,1,1,1,1,1,1,0)\); for \(j\), \((4,1,1,1,1,0,0,1,0,0)\). Their \((\gamma,z,s)\)-degrees are \((20,3,17)\) and \((22,4,20)\). The exact fixed (3,4) terminal Sylvester is initially of \((\gamma,s)\)-degree \((122,68)\). Remove precisely \(U^{(15,12,12,1,1,1,1,1,1,6)}\), yielding the necessary parent \(R\) of **exact bidegree (101,24)**. Every division constructs and multiplies back the quotient in \(K[\gamma,s,z]\). The denominator norms in the implementation are only for computing exact polynomial division in this coefficient field; no norm is assumed nonzero at a physical clock.

Let \(L\) be the unweighted sum of **all ten raw** maximal minors. Its \((\gamma,z,s,y)\) degrees are \((41,4,34,6)\). The following *fixed-size* polynomials are necessary at any physical pair:
\[
 B=\operatorname{Res}^{(3,4)}_z(h,L),\qquad
 C=\operatorname{Res}^{(2,18)}_y(Q_5,B),\qquad R=C=0.
\]
Indeed the original finite \(z\) makes both \(h,L\) zero at the **same** actual \(y\), so \(B=0\) at that \(y\), which is also a root of \(Q_5\). Fixed-size Sylvesters retain this implication for degenerate leading coefficients or null parents. This proof does not invert a kernel minor or claim the nested cuts are sufficient.

For each eliminated coefficient of \(y\), compute a sparse degree upper bound by the maximum possible degree of a term of the first 7-by-7 determinant expansion, grouping terms by their \(y\)-degree. Use those bounds as entries for the second 20-by-20 determinant. The maximum-weight perfect matching bounds the degree of every such term; its exact integer assignment and dual feasibility/equality are verified. Thus \(\deg_{\gamma,s}C\le(430,250)\), and its \(\gamma\)-degree 430 is attained on the \(s=4\) slice. Both selected places attain all the inner elimination grades \((3,4),(2,18)\).

At \(\gamma=2\), the actual specialized \((R,C)\) degrees in \(s\) are (24,244), with gcd one. At \(s=4\) their degrees in \(\gamma\) are (101,430), again with gcd one. The exact leading coefficients for the two independent primes and the coefficient-packed Bézout certificates appear in `exact-replay.txt`. For the first cut the outer Sylvester may be constructed with fixed grades (24,250): its residue is the ordinary (24,244) resultant times the nonzero sixth power of \(\operatorname{lc}(R)\). The other cut uses fixed grades (101,430), both attained. Hence neither coordinate resultant is the zero polynomial in characteristic zero. No actual unknown clock is assumed to specialize to a particular slice.

There is no common affine curve. Use the proper closures of the two affine parent curves in \(\mathbb P^1\times\mathbb P^1\), homogenizing to each polynomial's **actual** bidegree. They have no shared boundary divisor, since each individual bidegree is achieved in each coordinate. The two rulings' intersection formula gives the simultaneous pair bound \(101\cdot250+24\cdot430=35,570\), with multiplicities and possible isolated boundary intersections only increasing this upper bound.

## No free ratio and no null fifth fiber

For the two deflated original terminal minors above, set
\[
 L_0=[z^4]j/\gamma,\quad
 U_0=[z^0]h/\{\gamma^7(s-A)^3(s-B)^3 H_4(s)^2D(\gamma,s)\},\quad
 V_0=[z^3]h.
\]
The nonzero actual fourth calibration \(D\) is proved by the two true fourth tap residuals with gcd one in the [original fourth/fifth graph](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-regular-fifth-slope-closed/README.md). All three quotients multiply back. Their exact \((\gamma,s)\) bidegrees are (13,0), (9,3), (14,2). The fixed (3,2) fourth-clock Sylvester of \(U_0,V_0\) has \(\gamma\)-degree 60. Its gcd with \(L_0\) is one at two degree-preserving places. No actual pair therefore makes both full ratio polynomials identically zero; there are at most four \(z\)'s per clock pair. The [independent full no-null fifth graph proof](../sdirk-eight-silent-eighth-single-hole-clocks-finite/README.md) uses only the arithmetic tap graph, not the shared-hole assumption, and proves at most two \(y\)'s for any \((\gamma,s)\). This gives the quadruple bound. Possible residual shape dimension for a fixed quadruple is not settled here.

Run `python3 clock.py` and `python3 direct.py` with python-flint 0.9.0. The former accepts `--graph DIR` for an out-of-tree original-graph location. The independent second method reconstructs the physical tap reads at trial fifth amplitudes zero and one, interpolates nine fifths for each of 46 clock values per slice, and reproduces both complete mod-1783 Bézout digests. The [portable Lean receipts](../../lean/RKCert/ReviewedNative/SDIRK8EntireArithmeticClockFinite.lean) check the two decisive reduced slice identities, the no-flat ratio identity and integer counts on all four stock versions. The geometry and source eliminations are source-level.
