# The first of the two earlier moving pole peers is at most physical stage six

**Exact scope.** Take the original real ordinary width-twenty DIRK14 tuple
\((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\), \(\dim U=0\),
\(f_5=3\), hidden cubic, strict support \(R\), and an actual affine
\(M_2\) zero at a live signed pole triple. Use the moving
weighted-literal-origin, late weighted-pole chart of the
[stage window](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-active-live-pool-triple-weighted-origin-moving-stage-window/README.md):
\(\Lambda\ne0\), nominal \(a,t,\rho\ne1\), \(O,a,t\) the actual
ordinarily weighted exterior cleans, \(a<t<\omega\), where \(\omega\)
is the only ordinarily weighted pole raw. By the
[two-earlier-peer theorem](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-active-live-pool-triple-weighted-origin-moving-both-pole-peers-before-first-clean/README.md),
write the two other pole raws \(i<j<a\). Then the **physical index of
\(i\) is at most six**, whether or not the actual \(A_{aa}\) is zero.
Neither earlier pole is removed in this proof.

## 1. The original first four off-pole raws would all be live

The true cubic is supported on \(s\), the first nonzero raw clock, and
\(O\) is the true first zero row. As in [the original clone check](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-active-live-pool-triple-weighted-origin-moving-stage-window/README.md#3-the-real-lower-floor-and-the-physical-stage-eight-diagonal),
\(s=2\): otherwise row 2 has clock zero and taps only into \(O\) and
itself. Its elementary value equals that of \(O\) for each tree by
induction on children and its zero row sum. Pool its column into
the earlier \(O\) column, pool its ordinary output weight, and remove
its row. Triangularity and all output elementary weights are preserved;
the [unrestricted real width-nineteen exclusion](../dirk14-width-nineteen-original-complete-audit/README.md)
does not demand that the old flags survive this deletion.

Suppose \(i\ge7\). Raws \(3,4,5,6\) are distinct-clock off-pole \(R\)
singletons: both true pole peers and all of \(a,t,\omega\) are later.
At each, \(v=P(c)\), with \(P(0)\ne0\), and the actual \(F_7\) is
\(\mathbb R e_s+\mathbb R z_\rho+v\mathcal P_3(C)\), with
\(z_\rho\) supported exactly on \(i,j\).
If \(v_k=0\) at one of these raws, then \(c_k\ne0\) and all \(F_\ell\)
for \(\ell\le7\) vanish at \(k\). On the inclusive original prefix
\(I=\{1,\ldots,k\}\) take \(A_{I,I}/c_k\), with output \(A_{k,I}/c_k\).
For every tree of size \(d\le7\), the original grade-\((d-1)\) input
restricts by triangularity, and its advance at \(k\) is its exact
scalar primitive because the true \(F_d\) defect there is zero.
The tree scales by \(c_k^{-(d-1)}\), and the output contributes
the remaining \(c_k^{-1}\); hence every rooted condition through
order seven holds on this real ordinary DIRK prefix. This contradicts
the pinned [native order-seven floor](../../lean/RKCert/UniformDIRK.lean),
\(\mathrm{RKCert.dirkRingFloor\_le\_stages}\) at \(p=7\): the ledger is \(7+\lfloor6/2\rfloor-3=7\),
with only lower triangularity and full tree order required. Thus all four heads are live, without an implicit
hypothesis on \(a\) or any output-weight sign assumption.

## 2. The genuine omission and origin floor

Omit only \(s\) in the principal array \(T\), keeping the original
clocks, and write \(\nu=(Ae_s)|_{\rm ret}\), \(Jp(X)=\int_0^X p\).
This is a device for actual prefix reads, not a new tableau.
At the first retained nonzero clock \(r\), the true \(C(2)\) and zero
cubic defect give
\(\sigma(\sigma-r)A_{rs}=-r^3/6\), with \(\sigma=c_s\ne0\).
Indeed the only earlier nonzero clock is \(s\) and the own-clock
diagonal cancels on subtraction. Thus \(r\ne\sigma\) and \(\nu\)
is a nonzero multiple of \(v|_{\rm ret}\) by \(Ae_s\in F_4\);
it is nonzero at all four marked raws. Here \(r\) in \(A_{rs}\)
means the actual row at that first retained proper clock.

An off-pole zero peer \(o\) cannot be before \(r\), for original
\(C(2)\) would give \(\sigma A_{os}=0\). It cannot follow just one
proper retained raw \(r\): subtracting \(r\) times its original
\(C(2)\) from the zero cubic-defect condition at \(o\) gives
\(\sigma(\sigma-r)A_{os}=0\). Both conflict with
\(A_{os}=\nu_o\ne0\).

For a cubic or quartic scalar \(p\) of degree at most \(d=3\) or
\(4\), respectively, the ordinary error is in \(F_{d+1}\), and the
omission subtracts just \(p(\sigma)\nu\), already in that band.
Thus the discrepancy is constant times \(\nu\) for the cubic
cap and affine times \(\nu\) for the quartic cap.
With the first two distinct proper clocks \(r,e\), define
\(q_0=X(X-r)(X-e)\), \(S=Jq_0\), and \(Tq_0=S-\Delta\nu\).
At these two raws the advance is zero because each input
through its own row is zero, even if considering a putative
prior origin. The two values \(S(r)=r^3(2e-r)/12\) and
\(S(e)=e^3(2r-e)/12\) cannot both vanish for distinct nonzero
\(r,e\), so \(\Delta\ne0\).
A zero peer after these two and before the third proper raw
would also have actual \(Tq_0=0\) by its zero input prefix,
but \(S(0)-\Delta\nu_o\ne0\). Therefore raws \(3,4,5\) really
are proper, at \(r,e,y\) respectively; raw 6 may still be origin.

Write \(K_T=CT-TC-T^2\), \(K=CA-AC-A^2\). If an actual retained
field \(f\) is restricted from any full lift \(\widetilde f\), then
\[
 K_T f=(K\widetilde f)|_{\rm ret}
 -\widetilde f_s(C-\sigma I)\nu
 +(A\widetilde f)_s\nu+\widetilde f_s T\nu .
\]
Here \(C\nu,T\nu\) are in retained \(F_5\); the latter follows by
advancing the true \(Ae_s\in F_4\) and subtracting its actual
omitted \(s\) term. For a lift of grade \(d\), \(K\widetilde f\in
F_{d+2}\): advancing and multiplying by the clock use the actual
grades, and the scalar models cancel by \(XJp-J(Xp)-J^2p=0\).
In particular \(K_Tq_0\) is affine times \(\nu\); its two zero
reads at \(r,e\), on live distinct heads, make it zero globally.

## 3. The fourth off-pole raw is impossible

Put \(q_1=(X-y)q_0\), \(G=\Delta\nu-S=-Tq_0\). Both are
actual retained grade-at-most-four fields: \(G\) lifts as
\(\Delta Ae_s-S(c)\). The literal origin row and raws \(3,4\)
have \(q_1=G=0\). At raw 5 the first nonzero \(q_0\) input
and the zero commutator give
\(-A_{55}^2 q_0(y)=0\); thus \(A_{55}=0\), and \(G_5=-Tq_0(5)=0\)
as well. (Also \(q_1(y)=0\).)

The genuine \(K_Tq_1,K_T G\) belong to retained \(F_6\), namely
\(\nu\mathcal P_2(C)+\mathbb R z_\rho\). Their zero reads at
\(r,e,y\) kill their quadratic moving parts, because these are
three distinct live **off-pole** raws. Therefore both commutators
vanish at the actual off-pole 6. If 6 is proper,
\(q_1(c_6)\ne0\); if 6 is origin, \(G_6=\Delta\nu_6\ne0\).
In either case a true first-support diagonal read of the indicated
field gives \(A_{66}=0\). Consequently \(Tq_1=TG=0\) there.
The equality \(K_Tq_0=-(C-yI)G-Tq_1+TG=0\) now gives \(G_6=0\),
since \(c_6\ne y\). This rules out a zero clock at 6.

At the four distinct nonzero clocks of raws \(3,4,5,6\) we now
have \(Tq_1=0\) and \(S=\Delta\nu\ne0\).
The true quartic omission rule \(Tq_1=Jq_1-\nu L(C)\), with \(L\)
affine, and \(Jq_1=(X-y)S-JS\) make \(JS/S\) agree with the affine
polynomial \(X-y-L/\Delta\) at those four clocks. Divide the
cleared difference by \(X^2\): since \(S\) and \(JS\) are divisible
by \(X^2\), its degree is at most three. Four distinct nonzero
roots force it to vanish identically. But \(\operatorname{ord}_0 S=2\)
forces any affine ratio \(JS/S\) to have zero constant and linear
coefficient \(1/3\); \(\deg S=4\) forces its leading ratio to be
\(X/5\). These are incompatible. Hence \(i\le6\).

This is a physical first-peer cut within the stated \(n=2\) chart
only, not a claim excluding all two-earlier-peer tableaux. No
arithmetic replay or new order conditions are invoked.
