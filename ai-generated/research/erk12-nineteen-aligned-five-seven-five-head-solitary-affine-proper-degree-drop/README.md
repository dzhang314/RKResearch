# Exclusion of the numerator degree drop in the real proper affine pole

**Scope.** Keep all hypotheses of the protected real width-19
[proper affine zero-tap chart](../erk12-nineteen-aligned-five-seven-five-head-solitary-affine-proper-tap-zero/README.md).
In its notation \(g=\gamma H/R,\ R=X-\eta,\ f=X^2(p-X)/t^3,\ p=2t\), with \(H\)
monic of degree four and \(H(0)\ne0\).
Then the actual contact numerator \(N=\gamma H-Rf\) cannot have degree below
four. Equivalently this excludes the proper-pole subcase \(\gamma t^3=-1\).
The case \(\gamma t^3\ne-1\), including a possible degree drop of a *different*
polynomial in §2, is outside this exclusion. So are other protected and
unprotected width-19 flags. This is a written proof with checkable scalar
arithmetic, not a native tableau theorem or a change in the global bound.

## 1. Literal setup and the degree-three numerator

Use the original first-seven active numerical clocks
\(t,p,x,y,z,w,c_{10}\) (physical 3, the active 4/5 peer, and physical 6–10).
They are distinct and nonzero, with nonzero \(\gamma,H,R,\omega=\gamma H/R^2\)
in their active reads. The original raw axes are 2 and the other 4/5 peer
\(j\); its physical clock is \(p\), while the actual clock \(c_2\) is
unrestricted. In particular no raw stage is identified with a live one.

The zero-tap lemma supplies \(A_{9,8}=0\), \(g(t)=f(t)=1\),
\(g(x)=f(x),g(y)=f(y)\), the distinct first three roots of \(N\), and its
true affine \(L^\#\) from \(V^\#=D_3 L^\#\), where
\(D_3=(X-t)(X-x)(X-y)\). Since the leading coefficient of \(N\) in degree
four is \(\gamma+1/t^3\), the degree-drop hypothesis gives
\(\gamma=-1/t^3\). Its constant coefficient \(\gamma H(0)\ne0\) and three
distinct roots imply it has *exactly* degree three. Set \(U_*=t^3\),
\(H_t=H(t),\,H_p=H(p)\), and
\[
 R^\flat=U_*(X-t)-H_t=U_*R,\qquad
 D^\flat=U_*H+R^\flat X^2(p-X)=-U_*^2 N=s_0D_3,\quad s_0\ne0.
\]
Here the stated expression for \(R\) follows from \(R(t)=\gamma H_t\).
In particular \(N(z),N(w)\ne0\) independently of the physical location
or support of the first honest receiver. The actual grade-four \(Q\)
of the zero-tap lemma has \(Q_8,Q_9\ne0\), because its active value at
\(s=z,w\) is \((s-p)N(s)/R(s)\).

## 2. An affine recalibration and an exact double root

Write \(\lambda=\alpha+(X-p)\beta\), where
\[
 \alpha=tH_pR^\flat(p),\qquad
 \beta=U_*tH_p-R^\flat(p)(H_p+tH'(p)).
\]
Then \(\lambda\) is a nonzero scalar multiple of \(L^\#\).
In fact \(V^\#(p)=t^3R(p)/3\). The actual \(M/R\) at the active
\(p\)-peer is \(-4t^2(1+R(p)/(\gamma H_p))/3\), for either orientation
of that peer. Differentiating the definition of \(V^\#\) gives
\[
 (V^\#)'(p)=t^3/3-t^2R(p)/3+4t^2 R(p)^2/(3\gamma H_p).
\]
Also \(N(p)=\gamma H_p,\ N'(p)=\gamma H'(p)+4R(p)/t\). Hence
\((V^\#)'(p)-(N'/N)(p)V^\#(p)=t^2[tH_p-R(p)(H_p+tH'(p))]/(3H_p)\).
As \(N=nD_3,\ n=-s_0/U_*^2\ne0\), the matching value and derivative of
the two affine polynomials give
\(L^\#=n t^2\lambda/(3\gamma H_p^2 U_*)\).
Only nonzero factors have been divided out.

On the original physical rows 8 and 9 the true compensated
row-eight formula in the zero-tap proof gives
\[
 V^\#(s)=\frac{R(s)sR_+(s)N(s)}{12\gamma H(s)},\qquad
 R_+=3X^2-15tX+20t^2,\quad s=z,w.
\]
Both abscissae therefore annul
\[
 E(X)=4U_*H\lambda-tH_p^2 R^\flat X R_+ .
\]
The identities \(pR_+(p)=4t^3\) and
\((XR_+)'(p)=-4t^2\), together with the displayed value and
slope of \(\lambda\), give \(E(p)=E'(p)=0\). The replay checks both
synthetic divisions exactly. Write
\[
 E_3=E/(X-p)^2=e_0+e_1X+e_2X^2+\ell X^3,\qquad \ell=4U_*\beta .
\]
Its value before deflation at zero is \(4U_*H(0)\alpha\ne0\).
For \(\beta=0\) the deflation is of degree at most two and has both
distinct roots \(z,w\), so is of degree exactly two. It is then itself
a nonzero multiple of their true quadratic \(Q_2=(X-z)(X-w)\).

The six-site marked-moment identity from the zero-tap lemma is
\[
 \Phi(q)=t(6\alpha+8t\beta)(5tq_2+q_1)
               +(\alpha+t\beta)(3q_0-20t^2q_2)=0
\]
for the coefficients of any \(q=q_0+q_1X+q_2X^2\) proportional
to \(Q_2\). In the low-slope case the two necessary polynomials in
\(p\) are thus \(\beta,\Phi(E_3)\), using the three low coefficients
of \(E_3\). This does not prescribe an order between \(z\) and \(w\).

## 3. Genuine seventh-site contact in the nonzero-slope case

For \(\ell\ne0\), let \(\kappa\) be the third root of \(E_3\) after
removing \(z,w\) (multiplicity allowed). Then \(v=\ell\kappa\)
satisfies a monic equation and its quadratic factor has the true scaling
\[
 v^3+e_2v^2+\ell e_1v+\ell^2e_0=0,\qquad
 q=\ell^2Q_2=(v^2+e_2v+\ell e_1)+\ell(v+e_2)X+\ell^2X^2 .
\]
The [seventh-site contact](../erk12-nineteen-aligned-five-seven-five-head-solitary-affine-proper-through-tenth-contact/README.md)
applies because \(Q_8,Q_9\ne0\) were earned in §1. In particular the
support-through-ten hypothesis used there as one way to pay those reads
is not needed here. Its actual grade-five input
\(X(X-p)D_3(c)-[X(X-p)D_3](c_2)e_2\) vanishes on both literal raw axes.
The correction by an affine mark of \(Q\) then also kills the actual
8/9 coordinates; the grade-six advance is zero through actual row 10.
The second true grade-six comparison is \(A^2Q+K_*(c)\), where
\(H_5=J[(X-p)f],\ K_*=JH_5,\ J=\int_0^X\).

In this degree-three subcase the contact line interpolates \(sR(s)/n\)
at \(z,w\), so equals \(\ell_{\rm in}=-(U_*^2/s_0)(XR-Q_2)\) as an
affine polynomial (the monic quadratic terms cancel).
Set \(K^\flat=J[X(X-p)D^\flat]\), \(H_5^\flat=U_*H_5,\ K_*^\flat=U_*K_*\).
With the true \(q\) just defined, put
\[
 A^\flat=q_2K^\flat-(q_2 X R^\flat-U_*q)H_5^\flat.
\]
This is exactly \(s_0q_2\bigl(J[X(X-p)D_3]+\ell_{\rm in}H_5\bigr)\).
The true seventh-site condition therefore says that the determinant of
\(A^\flat,XA^\flat,K_*^\flat,XK_*^\flat\) in the basis \(1,X,X^2,X^3\)
of the quotient by \(H\) is zero. All scalars used here are nonzero
at a candidate; no missing stage tap or root at a silent axis is assumed.

## 4. Exact resultant certificate and completeness for the actual \(p\)

For each fixed omitted node \(\xi\),
\(H=D/[132(X-\xi)]\), \(D=(2X-1)D_4\),
\(D_4=66X^4-132X^3+84X^2-18X+1\).
The two coefficient fields are \(\mathbb Q\) with \(\xi=1/2\), and
\(\mathbb Q[\xi]\) with minimal polynomial \(D_4/66\).
Indeed \(8D_4((Z+1)/2)=33Z^4-30Z^2+5\) is Eisenstein at 5.
Thus the latter field covers all four other real embeddings
of the omitted node, not just the specialization used below.

In the nonzero-slope case take the multiplication determinant (norm)
in the free rank-three polynomial algebra on \(v\) above, separately
of the shape and the seventh-site determinant. Evaluation at the actual
\(v\) makes each multiplication map non-surjective when its tested
quantity is zero, since the corresponding evaluation of its whole
image is zero. This argument permits a repeated third root and does
not assume irreducibility after specializing \(p\).
For the shape norm only, the replay verifies the original polynomial
identity \(\operatorname{Norm}\Phi(q)=\ell^4 h_1\) with an explicit
ten-term polynomial \(h_1\); \(\ell\ne0\) is the current guard.
The second norm is taken without this division. In the zero-slope
case there is no norm and the necessary pair is \(\beta,\Phi(E_3)\).

The replay constructs these four polynomials over the two exact
coefficient fields. Their original respective degrees in \(p\) are
\(55,174,8,23\), *before* stripping powers of \(p\).
It verifies the exact divisions by \(p^8,p^{52},1,p^3\) by multiplying
back. None discards an actual candidate, because \(p=2t\ne0\).
The resulting full degrees are \(47,122,8,20\) in **both** original
coefficient fields. All rational denominators in the reduced power
basis are checked invertible modulo 43. At the two good places
\(\xi=22\) for the midpoint and \(\xi=9\) for \(D_4\), the latter
places an actual coefficient-field order in \(\mathbb F_{43}\)
by the displayed relation. The leading residues are respectively
\((9,20,35,25)\) and \((9,14,35,25)\), so both pairs preserve full
original degrees. A Bézout identity is verified for each pair at
each place. Thus both full-degree original Sylvester determinants
reduce to nonzero elements and are nonzero in their coefficient
fields. Field embedding in \(\mathbb R\) does not change this.
Consequently no actual real \(p\) (whether previously known algebraic
or not) can be a common zero. This excludes each slope branch.
The old midpoint mod-479 sample has nonconstant gcds and is included
as a diagnostic only, not as evidence.

Run the following with python-flint and the public sibling exact_poly.py:

    python -B replay.py mid
    python -B replay.py quartic

The command python -B emit_lean.py regenerates ProperDegreeDropGates.lean.
The module verifies the good places, leading-coefficient units,
and every coefficient of all four modular Bézout identities with
stock Lean (4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1).
The exact pre-reduction polynomial constructions and degree checks
are Python; the tableau argument above is written mathematics.
