# A genuine sixth requires an earlier bank with coprime carrier polynomials

**Scope.** Consider the original real 19-stage, order-14 DIRK \(M_6(2,2)\) case with full \(E_{11}\), both numerical \(q,bw\) pools live, twelve actual heads and an escaping fourth, a unique proper formal headed mark, and a proper shared headed carrier with weighted inverse root at raw16. Assume the two genuine fifth zeros \(A_{13,13}=A_{15,13}=0\). Keep literal raw19 and compensate only the actual earlier inverse pivot18. The six distinct nonzero weighted clocks are \(1,x,y,u,v,z\), at physical raws 17 down to 12. The earlier polynomials \(I^2P/X^3\) and \(V_P\) are coprime. Consequently, for fixed earlier data, at most four sixth clocks can occur. This is a restriction on the candidates, not a width bound.

## Exclude entire earlier banks, rather than individual sixth values

Let \(I\) be integration with zero constant of integration and \(P=X(X-1)(X-y)(X-u)(X-v)\). Let \(f\) be the anchored polynomial of degree at most four fitting the physical ratios \(B_s\) at \(s=1,y,u,v\). The [earlier carrier proof](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-fifth-zero-y-sixth-zero-carrier-exclusion/README.md) shows that \(J_P=I^2P/X^3\) has degree four and constant leading coefficient \(1/42\). That proof ruled out a zero \(V_P(z)\) at the actual sixth \(z\). We now rule out a common root of \(J_P,V_P\) anywhere, including nonreal roots and roots other than \(z\).

If \(J_P,V_P\) share a root, the same earlier conditions \(F(x,\omega)=A_0(x,\omega)=0\) hold, where \(A_0\) is the cleared and saturated resultant of \(J_P\) and the cubic remainder of \(V_P\) modulo \(J_P\). The earlier proof gives complete support for this projection. Its small exceptional factors are excluded by earlier nonzero guards or by \(x^2-x+1>0\). The factors of degrees \(6,14,4\) each force an exact earlier \(\omega\) leading to \(v=x\), \(v=1\), or \(u=y\), respectively. These contradictions do not depend on the actual sixth.

In the remaining irreducible \(x\) fields of degrees \(48,51,59,60,233\), reuse the same two tame places from that proof. At each, the chosen \(x\) residue is simple, \(F\) retains its full degree eight, and \(\overline F,\overline{A_0}\) have linear gcd. Thus any actual \(\omega\) is integral and reduces to the specified residue. The coefficient denominators in the following original polynomial quotients are units at both places:
\[
 \begin{aligned}
 C_{PW}&=\frac{(I^2P)W_f-(I^2 f)V_P}{X^2P},\\
 C_{PV}&=\frac{(I^2P)V_f-(I^3 f)V_P}{X^2P},\\
 C_{WV}&=\frac{(I^2 f)V_f-(I^3 f)W_f}{X^2P}.
 \end{aligned}
\]
The [original primitive-differences argument](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-fifth-zero-y-sixth-primitive-differences/README.md) proves these exact monic divisions and that all three vanish at the actual \(z\), with no assumption on which bracket vanishes. At both places \(C_{PW}\) keeps its full degree four, so an actual root \(z\) would be integral. In the fields of degrees \(48,51,59,60\), the reductions of \(C_{PW},C_{PV}\) are coprime. In degree \(233\) their residue gcd is linear and coprime to \(C_{WV}\). In either case there can be no common residue root, even over an algebraic extension. This excludes every bank with \(A_0=0\); it does not require the hypothetical common root of \(J_P,V_P\) to be the sixth.

For a remaining bank \(C_{PW}\) is not identically zero. Otherwise \(J_P W_f=(I^2f/X^3)V_P\), so coprimality forces the degree-four \(J_P\) to divide \(I^2f/X^3\). The latter is nonzero of degree at most three because the measured \(f\ne0\). The actual sixth must therefore be a root of the nonzero polynomial \(C_{PW}\) of degree at most four.

## A separate degree-seven test of the actual diagonal

The two distinct guards \(V_P(z)\ne0\) and \(f(z)-B_z\ne0\) are established by the [carrier](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-fifth-zero-y-sixth-zero-carrier-exclusion/README.md) and [quartic-deviation](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-fifth-zero-y-sixth-quartic-deviation/README.md) proofs. Use the cubic \(\Psi_U\) from the [paid ingress](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-fifth-zero-y-consecutive-sixth-ingress/README.md) and \(\Psi_1\) from the \(Q=1\) primitive. Define
\[
 \begin{aligned}
 D&\coloneqq(fV_P-I^2P)/P,\\
 M&\coloneqq((If)V_P+(I^2P)\Psi_1)/(XP),\\
 N_0&\coloneqq((IP)V_P-(I^2P)\Psi_U)/(XP).
 \end{aligned}                                                    \tag{1}
\]
At each \(s=1,y,u,v\), the numerators vanish by \(B_s=f(s)\), \(B_s V_P(s)=I^2P(s)\), \(B_s\Psi_1(s)=-If(s)\), and \(B_s\Psi_U(s)=IP(s)\). At zero the first numerator is anchored and the other two are doubly anchored. Thus (1) consists of ordinary monic polynomial divisions with degrees at most \(3,4,4\), respectively.

The carrier identity gives \(B_z=I^2P(z)/V_P(z)\), so \(f(z)-B_z=P(z)D(z)/V_P(z)\) and \(D(z)\ne0\). The two paid diagonal reads now give
\[
                \nu=\frac{zN_0(z)}{V_P(z)}=\frac{zM(z)}{D(z)}.    \tag{2}
\]
The first equality uses \(IP(z)-B_z\Psi_U(z)=\nu P(z)\), and the second uses \(If(z)+B_z\Psi_1(z)=\nu(f(z)-B_z)\). The denominators are the ones already guarded; \(\nu\) is the literal physical diagonal.

The polynomial \(MV_P-N_0D\) has a forced origin factor. Indeed \(P'(0)\ne0\), and the lowest coefficients in (1) give \(D(0)=f'(0)V_P(0)/P'(0)\), \(M(0)=D(0)/2\), and \(N_0(0)=V_P(0)/2\). This includes the cases \(V_P(0)=0\) and \(f'(0)=0\). Hence (2) gives the additional sixth equation
\[
                     \left.\frac{MV_P-N_0D}{X}\right|_{X=z}=0 .
\]
The quotient is a polynomial of degree at most seven, and the actual \(z\) is nonzero. This checks the uncanceled \(Q=1\) information on the degree-four clock list; it does not assert every such list is empty.

## Replay

Both modes pin the exact dependencies, reconstruct \(F,A_0\), verify their two tame places in each field, and recompute the original sixth polynomials and the quotients (1). Standard uses cardinal interpolation and computes the carrier bracket as a primitive difference. Direct uses Newton interpolation and the carrier's interpolated values and leading coefficient. The full outer support and exact earlier forbidden roots are used as proved in the pinned carrier certificate. These are mathematical arguments with exact arithmetic replays, not Lean proofs.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
