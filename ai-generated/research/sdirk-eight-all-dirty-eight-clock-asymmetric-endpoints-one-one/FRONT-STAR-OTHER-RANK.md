# Asymmetric endpoints: a front-star graph rank-loss exclusion

**Result (2026-11-28).** Over any characteristic-zero field, an all-dirty strict ten-stage SDIRK of rooted-tree order eight with eight distinct clock labels cannot have a doubled front endpoint, singleton rear endpoint, one doubled label visible in each literal end triple with the two visible doubled labels different, a true front star, and graph rank loss as defined below. The three true reflected phases are covered. No oddness or nonzero linear coefficient is assumed for the affine reverse-fit profile. Rank regularity is a separate branch.

## Physical and algebraic ingress

Use the eight-label rank chart and trace identities in the stage-census ledger. Here \(a=-h\) is the front endpoint's doubled label, \(d\) the other doubled label, \(b=h\) the physically final singleton label, and \(m=h+1\ne0\). All three are distinct, \(h\ne0\), and \(L_4(a)L_4(d)\ne0\), where
\[
L_3(t)=t^3-3m^2t/5,\qquad L_4(t)=t^4-6m^2t^2/7+3m^4/35.
\]
Let \(f=F/B\), the affine interpolation of \(L_3/L_4\) at \(a,d\), \(D=(t-a)(t-d)\), \(N=(L_3-fL_4)/D\), and \(D_3=f A_2+DM\) with \(\deg M\le1\). The graph gives \(gM(t)=N(t)\) at each singleton; the physical residual \(g\) and both graph evaluations there are nonzero. The two copies of each doubled label have distinct physical residuals. The rear scale is \(\lambda\ne0\), with \(g^\star=g/\lambda\) the reflected residual. The coefficient \(J=B\lambda\) is nonzero but not observed directly, since neither doubled label is read by both opening triples.

Let the two actual front-star offsets from \(a\) be \(w,2-w\) in either order, with \(U=w(2-w)\) and \(\chi=1+U\). The star distinctness and dirt guards are \(U(U-1)\chi\ne0\), and both singleton residuals equal \(\chi/2\). Write
\[
P(t)=(t-a)^2-2(t-a)+U,\quad T(t)=\bigl(1+2(t-a)-(t-a)^2\bigr)/2,\quad
\widehat M=2(N\bmod P)=\chi M.
\]
The quadratic \(\widehat F\) is the remainder \(2L_4\bmod P\) plus the unique multiple of \(P\) setting its value at \(a\) to \(2\chi L_4(a)\); the only extra denominator in this fit is \(P(a)=U\). Thus \(\widehat F/\chi\) interpolates \(L_4/g\) at the three literal front labels and \(T\) interpolates \(g\). Put \(M_b=\widehat M(b)\) and \(L=2N(b)\), both nonzero. The actual endpoint \(g_b^\star=1/2\) gives \(\lambda=L\chi/M_b\), hence
\[
M_b\bar A_2=L\widehat F-JM_bT,\qquad M_b\bar M=L\widehat M,\qquad
\bar A_2=\lambda A_2,\quad \bar M=\lambda M.
\]

Put \(v=b-d\), \(\kappa(z)=1+2z-z^2\), \(D_0(z)=-2+z+4z^2-z^3\), and \(q_{\rm tap}(z)=-\kappa(z)(4z^3-12z^2+3z+2)/D_0(z)\). The opposite reflected triple has an interior singleton \(y\), reflected residual \(r_d\) at \(d\), and reflected residual \(r_y\) at \(y\):

| Physical reflected phase | \(y\) | \(r_d\) | \(r_y\) |
|---|---:|---:|---:|
| arithmetic, \(d\) second | \(2d-h\) | \(\kappa(v)/2\) | \(q_{\rm tap}(v)/2\) |
| arithmetic, \(d\) third | \((h+d)/2\) | \(q_{\rm tap}(v/2)/2\) | \(\kappa(v/2)/2\) |
| star, either true \(d\) placement | \(2h-d-2\) | \(\kappa(v)/2\) | \(\kappa(v)/2\) |

The star formula follows from the two actual offsets \(v,2-v\) and their common residual, whichever comes first in the actual order. It does not permute stages. The arithmetic guards are the true nonzero gap, \(3z-2\), \(D_0(z)\), and both nonzero residuals. The star guards include \(v\notin\{0,1,2\}\) and the nonzero residual. The distinct S and D labels and nonzero graph evaluations supply the remaining guards.

The rear singleton graph gives the affine polynomial equation in \(U\)
\[
G(U)=Lr_y\widehat M(y)-N(y)M_b=0.
\]
In the replay, \(G\) denotes the normalized numerator after removal solely of true guard factors. At each actual rear label \(s=b,y,d\), with \(r_s=1/2,r_y,r_d\), the paid quartic row gives
\[
L\widehat F(s)-M_bL_4(s)/r_s
  +J\bigl[L\chi r_s-M_bT(s)\bigr]=0.
\]
The normalized trace yields one further affine row in \(J\) using \(\bar D_3=f\bar A_2+D\bar M\). With \(d_i=[t^i]\bar D_3\), \(a_i=[t^i]\bar A_2\), it reads
\[
0=(10-5m/3)d_3+(10-10m/9)d_1/m^2
  -35\bigl((6-m)a_0+m^2(6-5m/3)a_2\bigr)/(12m^4).
\]
All six pairwise affine minors of the three quartic rows and the trace vanish without any rank condition on their \(J\)-coefficients. Their normalized polynomials have degree at most two in \(U\). The replay checks denominator support before normalization.

## Exhaustive projection of graph rank loss

If \([U]G=0\) on an actual point, then also \([1]G=0\). The replay removes only \(U\)-independent true guards from the two coefficient equations and takes their exact \(d\)-resultant. The remaining \(h\)-projection degrees are \(183,96,92\) in the three phases above. Every irreducible factor is treated, without a real-ordering assumption. Most are removed by exact coefficient-field gcds and true guards, or by a degree-one upper cap at a good place with an explicitly checked exact homogeneous linear factor in the guard. No gcd of two-variable polynomials alone is used to exclude isolated points.

The remaining respective irreducible degrees \(78,33,30\) use these finite places:

| Phase | \((p,\bar h,\bar d)\) | Coefficient row degrees in \(d\) | Six original affine-minor degrees in \(U\) |
|---|---|---|---|
| A2 | \((17,0,15)\) | \((11,10)\) | \((1,-1,1,2,2,2)\) |
| A3 | \((11,0,7)\) | \((8,7)\) | \((-1,1,1,2,2,2)\) |
| star | \((23,9,12)\) | \((8,7)\) | \((1,1,1,2,2,2)\) |

Here \(-1\) denotes the zero polynomial. Each factor has the displayed simple root \(\bar h\) at preserved degree, and at least one original coefficient equation keeps full nominal \(d\)-degree. Their common residue root is uniquely the listed \(\bar d\), even over an algebraic closure. At this pair at least one original \(U\)-minor keeps full nominal degree, and their joint finite-field gcd is one. This excludes roots in every extension of the residue field. Indeed, a putative characteristic-zero solution is algebraic in \(h\), then in \(d\), then in \(U\), as nonvanishing of each full-degree row follows from the retained leading coefficient at the chosen place. Embed its successive algebraic fields into a \(p\)-adic algebraic closure through the simple \(h\) place. Normalizing each stable row to monic over the valuation ring makes \(d\), then \(U\), integral. A residue solution then contradicts the final gcd. The argument never inverts a true guard in the residue field, including \(h\) in the first two places.

## Replay

From this packet directory, with Python 3, SymPy 1.14 and python-flint 0.8, run

    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python check_other_star_rank.py

The interpolation uses the existing `star_core.py`; the exact guard caps use `phase_core.py` in the adjacent `sdirk-eight-all-dirty-eight-clock-asymmetric-endpoints-two-one` packet. No numerical root scan or unrestricted ten-stage result is used. This is a paper plus exact arithmetic certificate, not a kernel formalization of the full rank/chart ingress.
