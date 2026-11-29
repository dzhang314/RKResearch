# Finite diagonal for every remaining ordinary shared root on the silent-eighth mixed chart

Suppose a ten-stage strict SDIRK tableau of order at least eight has a sole quadratic-defective row at physical one, ordinarily and reversely silent; its later nine clocks are distinct, and the eighth is the only other ordinarily silent row and actually reverse-live. Suppose the true reverse numerator is quadratic and the genuine mixed quintic is \(S=(X-\rho)\ell_4+\eta\ell_3\), \(\eta\ne0\), in the usual common normalization. Over a characteristic-zero field, **if the two true numerators have a common root, the actual diagonal belongs to an explicit finite algebraic set**. Over the fixed front/gap coefficient field, the nonzero necessary polynomial has degree at most **9,774 on the star front and 55,380 on the arithmetic front**. Repetition of the remaining ordinary root in \(T\) is allowed. These are upper bounds, not counts of viable tableaux or of distinct roots.

The [common-root localization](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-mixed-quintic-silent8-hole4/COMMON-ROOT-LOCALIZATION.md), [two-hole eliminations](../sdirk-eight-silent-eighth-two-holes-arithmetic/README.md), and [actual fifth-hole exclusions](../sdirk-eight-silent-eighth-arithmetic-fifth-hole-closed/README.md) imply a unique ordinary shared root at physical sixth or seventh. The [complete cubic-star coverage ledger](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-star-cubic-regular/CUBIC-STAR-EXACT-COVERAGE.md) already excludes every cubic-star case with nonzero fifth, regardless of subsequent holes. Thus it suffices to cover **noncubic star and unrestricted arithmetic**; no assumption about an arithmetic fifth-slope, fifth cross, or the choice between physical six and seven is needed. Neither remaining single-hole placement nor the coprime chart is excluded here. The unrestricted real stage bound remains **10–11**.

## A signed read on the one remaining monic clock

Use the [calibrated single-hole shape and mass](../sdirk-eight-silent-eighth-arithmetic-fifth-hole-closed/README.md#the-reduced-shape-is-determined-by-three-real-physical-heads), now at \(z=gR\), the actual shared root late in the table, not the fifth. Write \(g=\gamma\ne0\), \(a=gA=c_2,b=gB=c_3,q=gs=c_4,q_5=gy=c_5\). The [physical fifth graph](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-regular-fifth-slope-closed/README.md) gives the true nonzero first three heads \(h_a,h_b,h_q=H_4(s)\), with \(2t^2=1\); \((A,B)=(2+2t,2-2t)\) or \((2+2t,3+4t)\). The [actual silent-eighth rear](../sdirk-eight-silent-one-eight-reverse-live-affine-coprime-quintic-pure8-closed/README.md#a-paid-physical-inverse-column-and-the-fixed-gap) gives \(x=c_{10}=1-g,\ c=c_9=x-gu,\ u^3-4u^2-u+2=0,\ k=1+2u-u^2\ne0\), \(b_9=b_{10}\ne0\) and \(2h_9=kh_{10}\).

Set \(\Phi_0=\ell_4,\quad \Phi_1=(\ell_4(z)\ell_3(X)-\ell_3(z)\ell_4(X))/(X-z)\). For either basis polynomial put
\[
 K_P=(b-X)P(a)/h_a+(X-a)P(b)/h_b,
 \qquad r_P=((b-a)P(q)-H_4(s)K_P(q))/(g(s-A)(s-B)).
\]
Write \(r_j=r_{\Phi_j}\), \(U=r_0\Phi_1-r_1\Phi_0\), \(V=K_U\); the exact head identity \(r_0=(B-A)D(s)\ne0\) is the [true pivot](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-regular-fifth-slope-closed/README.md#head-graph-pivot-and-the-true-literal-fifth). Thus \(U,V/(b-a)\) are a common nonzero multiple of the actual reduced \(S/(X-z),T/(X-z)\). At ordinary nonholes \((b-a)U(e)=V(e)h_e\). Neither this quotient relation nor a continued amplitude is read at \(z\). For ordinary integration \(I(X^n)=1/(n+1)\), \(I(U)=-r_0/2800\ne0\), and \(b_z U(z)=I(U)\) follows from scalar exactness and the true pure-amplitude quadrature tests, as in the [missing-mass proof](../sdirk-eight-silent-eighth-arithmetic-fifth-hole-closed/README.md#remove-precisely-the-ordinary-fifth-mass-a-monic-two-clock-test). That proof needs an actual ordinary zero-amplitude peg, not its physical ordinal. Consequently \(U(z)\ne0\) and
\[
 J(P)=U(z)I(P)-I(U)P(z)
\]
is \(U(z)\) times the seven remaining ordinary masses up to degree seven.

Their six known clocks have monic product \(P_6=P_4(X-c)(X-x)\), \(P_4=(X-a)(X-b)(X-q)(X-q_5)\). Let \(v\) be the remaining nonhole among physical six and seven. Thus \(D_7=P_6(X-v)\) and \(J(XP_6)-vJ(P_6)=0\). With \(D_8=(X-z)D_7\), the [actual signed ordinary weights](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-pure-quintic-silent8-closed/README.md#paid-ordinary-signed-cofactor) give \(b_i h_iD'_8(c_i)=\mu T(c_i)\), \(\mu\ne0\). At \(c,x\), cancel only their *true* differences from \(z\). Since their weights are equal and the head ratio is \(k/2\),
\[
 kV(x)D'_7(c)-2V(c)D'_7(x)=0.
\]
Set \(M_c=kV(x)P_4(c),\quad M_x=2V(c)P_4(x)\). Canceling \(c-x\ne0\) gives \(M_c(c-v)+M_x(x-v)=0\). Eliminating \(v\) without requiring any linear leading coefficient gives two necessary parents
\[
 N=\{J(XP_6)(M_c+M_x)-J(P_6)(cM_c+xM_x)\}/g^2,\qquad
 T_r=\{2U(c)V(x)-kU(x)V(c)\}/g.
\]
The latter comes from the separate true terminal amplitudes. Both divisions multiply back in the original field.

## Pair the two distinct arithmetic fifth comparison slopes

In the [physical fifth notation](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-regular-fifth-slope-closed/README.md#head-graph-pivot-and-the-true-literal-fifth), \(p=(y-A)(y-B)(y-s)\ne0\), \(\delta=h_5-H_4(y)\), and \(E_j\delta+pP_j=0\) for \(j=A,\tau\), with the true quadratic \(Q_5(s,y)=0\). Set
\[
 F_j=\{(b-a)E_j U(q_5)-(E_jH_4(y)-pP_j)V(q_5)\}/(g^2p r_0).
\]
The numerator is the actual fifth-profile row multiplied by the slope, so it vanishes **even when that particular slope is zero**. The displayed denominator consists only of strict diagonal, actual clock differences and true head pivot. Exact divisions are verified over the coefficient field; the computation does not invert \(E_A,E_\tau\), or the fifth cross. In particular, the \(J=0\) fifth cross chart is not lost. Choose different true rows in
\[
 B=\operatorname{Res}_R(F_A,T_r),\qquad Z=\operatorname{Res}_R(F_\tau,N),\qquad
 H=\operatorname{Res}_y(Q_5,B),\qquad L=\operatorname{Res}_y(Q_5,Z).
\]
Using just one slope twice introduces unnecessary algebraic components in the numerical probe.

For noncubic star the true \(y=(3s-1)/2\). The [explicit star comparison](../sdirk-eight-silent-one-eight-reverse-live-affine-coprime-quintic-silent8-star-noncubic-u0-closed/README.md#the-paid-rational-fifth-tap) has \(E=\ell(y)+4D(s)(5-s)/3\), \(E h_5=m=E H_4(y)+p[d_2(s+y)+d_1]\). Here \(D(Y)=d_2Y^2+d_1Y+d_0\), and \(\ell\) is the early affine interpolation of \(\ell_4(gY)/h\). The source checks that these are exactly four times the star \(A\)-comparison factors from the quadratic-reverse graph, independent of its affine antecedent. Use
\[
 F=\big[(b-a)EU(q_5)-mV(q_5)\big]/\big[g^2(s-1)(y-A)(y-B)r_0\big].
\]
The only additional-looking guard is \(s-1=2(y-s)\ne0\). Do **not** invert \(E\). Here simply take \(H=\operatorname{Res}_R(F,T_r),L=\operatorname{Res}_R(F,N)\) after the actual \(y\)-substitution.

## Fixed degrees and one nonzero diagonal probe

Throughout \(K=\mathbf Q(t,u)\); the genuine quadratic and cubic fields have coprime degrees. The true diagonal is a zero of the fixed Sylvester determinant \(\mathcal D(g)=\operatorname{Res}_s(H,L)\) over \(K\). At every stage two parents having a common **finite actual root** forces the fixed determinant to vanish, including on fibers with lower actual leading degrees. No arithmetic assertion about reduction of an unknown tableau or its parameters is required.

On star, exact \((g,s,R)\) degrees for \(F,T_r,N\) are \((9,3,3),(20,4,6),(30,8,10)\). The \(s\)-degree bounds of \(H,L\) are \(30,54\), and \(g\)-degree bounds are \(96,153\). The latter are bounds on the maximal possible sum over one determinant term using the exact \(g\)-degrees of individual \(R\)-coefficients, not degrees guessed from one characteristic. The source gives both a maximum matching and an integral dual bound. Thus \(\deg\mathcal D\le96\cdot54+153\cdot30=9774\).

On arithmetic, both \(F_j\) have \((g,s,y,R)\)-degrees \((9,2,2,3)\), \(T_r\) has \((20,4,0,6)\), \(N\) has \((30,6,2,10)\). The \(y\)-degrees of \(B,Z,Q_5\) are bounded by \(12,26,2\). For \(B\) the bounds in \(s\) and total \((s,y)\) degree are \(24,30\); for \(Z\) they are \(38,54\). These follow from the input bounds by homogeneity of the \(R\)-Sylvester determinant: the total \((s,y)\) bounds on \(F_j,T_r,N\) are \(3,4,8\). Consequently the \(y^j\)-coefficient of \(B\) has \(s\)-degree at most \(\min(24,30-j)\), and that of \(Z\) at most \(\min(38,54-j)\). The three coefficients of \(Q_5\), ascending in \(y\), have \(s\)-degree bounds \(2,2,1\). Maximizing the sum of these integer caps along one permutation of each \(y\)-Sylvester matrix gives \(\deg_s H\le66,\deg_s L\le118\), with a matching dual bound checked in the source. The \(g\)-degree bounds are \(240,410\), hence \(\deg\mathcal D\le 240\cdot118+410\cdot66=55380\).

At the simple place \((p,t,u)=(193,167,88)\) put \(g=1\) **only as a probe of the coefficient polynomial**, not as an assumption about a tableau. All inner \(R\) and (arithmetic) \(y\) degrees are preserved. Star's outer \(s\)-degrees are \(30,54\), with leading coefficients \(26,188\) and resultant \(79\). Arithmetic's are \(66,118\), with leading \(48,153\) and resultant \(135\). Both are nonzero; all fixed-size determinants therefore specialize to the displayed values, proving \(\mathcal D(g)\not\equiv0\) on both fronts. The second place \((1201,168,566)\), again at \(g=1\), gives \(1080,19\), respectively. **Finiteness is only asserted for the diagonal**, not the entire fiber or existence of a tableau at any root.

Run `python3 diagonals.py` with `python-flint==0.9.0` (or pass `--graph PATH` to the original fifth graph). Run `python3 independent.py` for a separate p=1201 reconstruction: literal three-predecessor moment tap solves at both trial amplitudes 0,1 recover the fifth parameters, without importing a head graph, source eliminant, or polynomial vector. Interpolation from additional fresh clock samples recovers both nested resultants with complete Bézout digests as in the [exact](exact-replay.txt) and [independent](independent-replay.txt) outputs. The [stock Lean finite receipt](../../lean/RKCert/ReviewedNative/SDIRK8SingleOrdinaryHoleFiniteDiagonal.lean) checks the two complete p=193 Bézout identities, leading terms and simple fixed place; regenerate its input with `--vectors`. The [four versions](portable-replay.txt) verify this finite component only. Neither the geometric bridge nor the symbolic elimination is claimed as an end-to-end Lean RK theorem.
