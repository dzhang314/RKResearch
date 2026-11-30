# The two living masks cannot complete the dormant-origin alternative

**Result.** A strict real eighteen-stage order-twelve ERK tableau with exactly
two zero output weights, noninvariant \(F_6\) of rank six, and
\[
\dim(F_5\cap\ker B)=1,\qquad \dim(E_6\cap\ker B)=2
\]
does not exist. The
[fixed Gauss origin-marker analysis](../erk12-eighteen-two-ghost-f6six-q2-origin/README.md)
leaves only full nonaligned backward rank, forward \(r=2,f_4=4\). This
companion excludes that residual. It does not exclude a one-dimensional
\(E_6\) ghost intersection, change the noninvariant forward hypothesis,
or improve the unrestricted stage floor.

Use the cited packet's notation, with grade equal to rooted size minus
one. We first work with backward rows \(L_j\) and \(b\). Put
\(\ell_1=bA-bY\), \(Y=I-C\), \(\beta=bA\). The true numerical ranks
\(\dim E_8=15,\ \dim E_9=16\) are tight and
\(L_2=\operatorname{Ann}(E_9)=BU\) is precisely the span of the
two actual living pair contrasts. Each contrast has opposite coefficients
on a same-clock pair with opposite ordinary weights. Both actual ghost
axes are in \(E_6\), and the numerical living pair indicators are in
\(U\subset F_4\). The head \(w\) is genuinely of grade four, is zero on
both masks and on both ghosts, and has twelve living offmask features
\((c_i,w_i)\), all distinct as features (not necessarily as clocks).
The two tested relations on these twelve rows are
\[
        L_6(c_i)=Q(c_i)w_i,\qquad
        w_i^2=H(c_i)+T(c_i)w_i,
\]
where \(L_6\) is the normalized shifted Legendre polynomial of degree six,
\(L_6(1)=1\), \(\deg Q\le2\), and the square leakage \(H\ne0\).
For \(Q=0\) there are two distinct actual amplitudes at each Gauss
clock. For \(Q\ne0\), the degree-twelve count is saturated: each
common root of \(L_6,Q\) has two different amplitudes, every other
clock has only one actual feature, and there are no further repetitions.

## 1. Two actual final masks and a nonzero third backward read

The terminal is in one living mask with reflected clock
\(a=1-c_{18}\ne0\), and \(\ell_{1,18}=-a b_{18}\).
The genuinely paid \(\ell_1 A\in L_2\) has zero terminal read.
But at physical row 17 strictness gives
\[
          (\ell_1 A)_{17}=-a b_{18} A_{18,17}=-a\beta_{17}\ne0.
\]
Here \(\beta_{17}\ne0\) is the
[weighted order-eleven last-position bound](../../lower-bounds/paid-beta/08-ORDER-ELEVEN-THRESHOLD.md)
applied to the actual \(\beta\). Thus physical 17 is the other
mask's later member, independently of whether the two mask clocks agree.
The rows \(\ell_1,\ell_1 A\) span \(L_2\), with
\(\ell_1 A\) a nonzero multiple of the second pair contrast.

The next row \(\ell_1 A^2\) is not in \(L_2\). Otherwise \(L_2\)
would be invariant under both right \(A\) and right \(Y\).
The true quadratic backward discrepancy
\(2bYA-bY^2\in L_2\) would make \(bY\), modulo \(L_2\), a fixed row
of the nilpotent operator \(2AY^\dagger\), where the diagonal
\(Y^\dagger\) is a polynomial in \(Y\) that inverts each nonzero
diagonal value and fixes zero at zero. Indeed \(bY^2Y^\dagger=bY\),
and \(AY^\dagger\) is strict triangular. This would put \(bY\) in
\(L_2\), contrary to its mass \(1/2\) since \(1\in E_9\).
Consequently \(L_3=L_2+\mathbb R\ell_1 A^2=\operatorname{Ann}(E_8)\).
The new row vanishes at both ghosts as well as at physical 17 and
18; because it kills each genuine mask indicator, it also vanishes
at both earlier mask peers. Its nonzero support therefore lies
entirely on the twelve offmask living coordinates.

## 2. The first two actual offmask reverse rows

Now reverse chronology and transpose: \(N\) is strict lower
triangular, \(y=1-c\) the reflected clock, \(v\) the ordinary weight
column, and \(u,q,r\) the reversals of
\(\ell_1,\ell_1 A,\ell_1 A^2\), respectively. Thus \(Nu=q\) and
\(Nq=r\). Let \(s_T,s_P\) be signed unit pair contrasts, with
positive coordinate at physical 18 or 17, respectively. For some
constants \(\alpha\ne0,\ \gamma\ne0,\ \mu\),
\[
           u=\alpha s_T+\mu s_P,\qquad q=\gamma s_P.
\]
On the offmask living rows, \(N s_P=r/\gamma\) and
\(N s_T=-\mu r/(\alpha\gamma)\) **exactly**. On the mask support,
each of \(v,yv,y^2v\) is a linear combination of those same
two signed contrasts, by the actual clock and weight equalities.
Both raw ghost inputs to these three vectors are zero.
Thus after retaining just the twelve actual offmask living rows
in their original reverse order, all omitted donor contributions
for these three inputs are constant multiples of \(r\).

The original scalar integration-by-parts discrepancies
\[
      N v-yv\in L_1,\quad N(yv)-y^2v/2\in L_2,\quad
      N(y^2v)-y^3v/3\in L_3
\]
are genuinely paid (flags understood in reverse orientation).
The first two are zero offmask; the third is a constant multiple
of \(r\) there. Divide the retained submatrix by actual weights,
i.e. write \(M=D_v^{-1}N_{OO}D_v\) on these twelve rows and
\(z=D_v^{-1}r|_O\). The rows and all clock repetitions are retained.
There are constants \(A_0,A_1,A_2\) such that
\[
    M1=y+A_0z,\qquad My=y^2/2+A_1z,\qquad My^2=y^3/3+A_2z.
\]
This is not a reverse-order assertion for an autonomous tableau:
only these three actual paid inputs are used.

If the first offmask reverse clock is \(t\ne0\), strictness
calibrates \(z\) up to nonzero scaling so that the three
relations are
\[
    M1=y-z,\qquad My=y^2/2-tz/2,\qquad My^2=y^3/3-t^2z/3,
        \qquad z_{\rm first}=t.
\]
At the second actual offmask row, let its clock be \(s\), and
let \(m\) be its sole earlier retained tap. The three reads are
\[
       m=s-z,\qquad 2tm=s^2-tz,\qquad 3t^2m=s^3-t^2z.
\]
Eliminating \(m,z\) gives \(s(s-t)^2=0\). If \(s=t\), then
\(z_{\rm second}=t\) and the two actual ratios \(r_i/v_i\)
are equal and nonzero. If \(s=0\), then \(z_{\rm second}=0\).
If instead the first offmask reverse clock is zero, a nonzero
\(r\) at that row would force \(A_0=A_1=A_2=0\).
The strict second row would then have \(My=0\) despite its
nonzero clock, which is impossible. This last argument applies
when an offmask zero exists, as it is unique: \(L_6(1)=1\)
forces \(Q(1)\ne0\), hence a single amplitude at actual \(c=1\).
We next exclude any nonzero first-clock repeat and show that
an offmask zero cannot have \(r=0\).

## 3. A repeat cannot have two equal nonzero response ratios

For \(Q=0\), the six offmask Gauss label pools are the
ordinary six-node Gauss quadrature weights, all positive:
the squared degree-five cardinal at a label integrates
strictly positively and picks precisely that pool.
The actual \(r\) kills all six cardinals and is zero off
the retained rows, so its coefficient pool at each Gauss
label is zero. Equal nonzero \(r_i/v_i\) within its two
peers is therefore impossible. No Gauss node equals 1,
so the first two rows of section 2 already exclude \(Q=0\).

For \(Q\ne0\), let \(K=\gcd(L_6,Q)\) monic,
\(R=Q/K\), \(S=L_6/K\). All roots of \(K\) are simple Gauss
roots. For a repeated offmask clock \(c=x\), the actual input
\[
                            (Rw-S)\frac{K}{X-x}
\]
is supported on that repeated fibre among the offmask
living coordinates. This is genuinely paid for \(r\):
the scalar degree is five, and the coefficient of \(w\)
has degree at most one, with \(w,Cw\in F_5\).
Off the retained coordinates \(r\) is zero.
Its ordinary weighted sum equals the offmask sum: both real
ghost weights are zero, and each ordinary mask pools to zero
with \(w=0\) there. By the paid ordinary first head moments,
the sum equals \(-\int_0^1 L_6(X)/(X-x)\,dX\).
This is nonzero: evaluation in the exact Gauss quadrature
gives the nonzero derivative \(L_6'(x)\) times its positive
Gauss weight. Thus on that two-feature fibre, \(r\) and \(v\)
cannot have equal nonzero ratios. In either case the repeat
in section 2 is impossible.

## 4. The unique offmask zero is impossible

Now \(Q\ne0\) and section 2 forces an actual retained \(c=1\)
in the first two reverse positions, with \(r=0\) at that
row. In fact \(r\) is nonzero there, as follows.

Let \(m=\deg K\) so \(0\le m\le2\), and let \(D\) be the product
of \(X-x\) over the \(n=12-m\) distinct retained clocks.
The two pooled rows
\[
        a_x=\sum_{i:c_i=x}r_i,\qquad
        d_x=\sum_{i:c_i=x}r_iw_i
\]
annihilate all polynomial marks through degrees eight
and four, respectively: \(r\) kills the true \(P_8(c)\) and
\(wP_4(c)\) in \(E_8\). Hence
\[
           a_x=U_0(x)/D'(x),\qquad d_x=V_0(x)/D'(x),
              \quad \deg U_0\le2-m,\quad \deg V_0\le6-m.
\]
For clarity, this barycentric representation follows by taking
the degree-\(n-1\) coefficient of the usual Lagrange
interpolation of any degree-at-most-\(n-2\) polynomial.
Thus every numerator with the displayed bound annihilates the
right powers, and the Vandermonde dimension proves equality.

At every unshared clock the actual relation is \(Rw=S\).
At a shared clock \(x\), the genuinely paid input from section 3
gives \(R(x)d_x=S(x)a_x\), since \((K/(X-x))(x)\ne0\).
Consequently \(RV_0-SU_0\) has all \(n\) roots but degree at most
\(8-2m<n\). It vanishes identically.
Because \(R,S\) are coprime and \(\deg S=6-m\), the degree bound
on \(V_0\) forces \(U_0=\kappa R,\ V_0=\kappa S\) for a constant
\(\kappa\). It is nonzero: zero pools \(a,d\) would kill the
row individually at every singleton and at both members of every
two-amplitude fibre, contradicting \(r\ne0\).
The single retained feature at \(c=1\) has
\(r=a_1=\kappa R(1)/D'(1)\ne0\), since neither \(Q\) nor \(K\)
vanishes there. This contradicts the actual first-two-row result,
and completes the claimed dormant-origin branch.

Reality enters through the inherited origin-marker square geometry and
the ordinary Gauss positivity used in the repeated-clock tests. No
sign of an individual Runge--Kutta weight was assumed. The companion
Lean module kernel-checks the cleared scalar elimination, its two
degenerate cases, and the two-amplitude pool gate; the full rank
and chronology deductions are mathematical.
