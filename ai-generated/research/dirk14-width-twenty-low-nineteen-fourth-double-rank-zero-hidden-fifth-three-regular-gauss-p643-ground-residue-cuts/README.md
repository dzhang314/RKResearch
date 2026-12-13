# All four ground w residues fail the fixed (69,101) Gauss tie

**Result.** In the genuine two-clean regular Gauss tie of the
[pinned p643 ingress](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-gauss-paired-resultant-p643-ingress/README.md),
the fixed residue role \((69,101)\) cannot lift any of the four
ground \(w\) residues \(1,215,460,515\) retained by the
[pinned exact probe](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-gauss-paired-resultant-p643-probe/README.md).
These are exact cuts on actual valuation extensions, not deletion
of factors from a raw modular gcd. The non-ground quartic of this
probe remains wholly open. The other 41 ordered residue pairs
are not tested.

Use the notation and original profile identities of the ingress,
with \(v(643)=1\) and bars denoting reductions at the fixed split
place extended to the actual coefficient field. In particular
\(w,z,s,b,r,e\) are integral, the exact \(g,1-w\) are nonzero,
and
\[
     V(x)=\eta(x-\rho)S(x)\quad (x=r,e,y),\qquad
     V(w)=\eta(w-\rho)F_w
\tag{1}
\]
have one common nonzero scale \(\eta\).
The values \(V(0),V(1)\) are units at this place. All valuations
below compare actual field elements; there is no discrete-value
hypothesis.

## 1. The \(g\)-drop at \(w\equiv5/7\)

Put \(d=v(g)>0\), finite. The quadratic \(Q\) reduces to
\((6/7)(2z+3)(z+2)\): at this \(w\) one has
\(h=-1/7,\ k=4/7,\ j=-3/7,\ g=0\) in the residue field.
These are exactly the two ground \(z\) labels in the receipt.
In each case \(v(s)=d\), since \(s=gz\) and \(\bar z\ne0\).

**If \(\bar z=-2\).** The true formulas \(p=P/h\) and \(b=b_N/D\)
give \(\bar p=6,\ v(b)=d\): \(3-14hz\) reduces to \(-1\)
and \(D\) is a unit. Hence \(v(y)=d\) and both \(r,e\)
have valuation \(d/2\). Indeed unequal valuations with sum
\(v(re)=d\) would force \(v(r+e)<d/2\).
Since \(s/r\) has positive valuation, \(e/r\equiv-1\);
therefore \(v(r-e)=d/2\).
The identity \(S(r)=r^3(2e-r)/12\), and its counterpart at \(e\),
give \(v(S(r))=v(S(e))=2d\). At \(y\) the term \(by^2/2\)
has valuation \(3d\), strictly below the other two terms,
so \(v(S(y))=3d\). All three nominal values in (1) reduce to
the unit \(V(0)\). Consequently
\[
        v(r-\rho)=v(e-\rho)=d+v(y-\rho).
\]
If \(v(\rho)<d/2\), all three differences have that same
valuation, a contradiction. If \(v(\rho)>d/2\), the first
two have valuation \(d/2\) while the third has valuation
strictly larger. If \(v(\rho)=d/2\), the third has valuation
\(d/2\), so the first two have valuation \(3d/2\), contradicting
\(v(r-e)=d/2\). This includes an exactly zero \(\rho\) in the
middle argument \(v(\rho)>d/2\).

**If \(\bar z=-3/2\).** Now \(\bar p=3\). Rescale the actual
clocks \(r,e,y\) by \(g\), writing \(x'=x/g\);
the rescaled sum, product and fifth clock have residues
\[
        \bar s'=-3/2,\qquad
        \bar b'=\overline{b/g^2}=\bar z^2/(6-\bar p)=3/4,\qquad
        \bar y'=\bar z/\bar p=-1/2 .
\]
The rescaled pair is integral, unit, and separated in reduction
by discriminant \(-3/4\); this uses its monic quadratic and
the unit product, not a labeling of its two roots.
Write \(S(gX)=g^4 S_0(X)\). The reduced \(S_0\) values at
\(r',e'\) are both nonzero: a zero on the unit proper pair
would force a ratio \(2\) or \(1/2\), hence
\((s')^2/b'=9/2\) in reduction, instead of \(3\).
Also \(\overline{S_0(y')}=3/64\ne0\).
The reduced remainder of \(12S_0\) modulo the pair hull
has coefficients \(L=-9/8,\ C=0\), from
\(L=s'(4b'-(s')^2)\), \(C=b'((s')^2-3b')\).

If \(v(\rho)<d\), scaling each \(x-\rho\) by \(-\rho\)
makes its residue 1. Equation (1) at \(r,e\) then gives
the same reduced \(S_0\) value at two distinct roots, impossible
since \(L\ne0\). If \(v(\rho)\ge d\), write \(\rho'=\rho/g\).
At least one rescaled proper pair member differs from \(\rho'\)
in reduction, so (1) at that member gives that \(\eta g^5\)
is a unit. The three \((x'-\rho')S_0(x')\) therefore have the
same reduction, because the three \(V(x)\) reduce to \(V(0)\).
At \(r',e'\) this forces a zero linear coefficient in the
remainder of \(12(X-\rho')S_0\), namely
\((\overline{s'}-\overline{\rho'})L+C=0\).
Thus \(\overline{\rho'}=-3/2\), and its constant remainder
at both pair members is \(-\bar b'L-\overline{\rho'}C=27/32\).
But the actual reduced \(12(y'-\rho')S_0(y')\) is \(9/16\).
The difference \(9/32\) is a unit, again a contradiction.

## 2. The retained \(w\equiv1\) branch

For \(w\equiv1\) the receipt keeps only \(z\equiv367=-3/7\).
Hence \(\bar s=6/7,\bar b=1/7,\bar p=6/7\) from the original
formulas. We make no assertion on the other quadratic branch
\(z\equiv-3/8\), which was not retained by this probe.

Put \(\varepsilon=w-1\ne0\), \(d=v(\varepsilon)>0\),
\(p_0=6/7\), and \(B=3(1-w)-hp\). The exact equation
\(2js=gB\), together with \(s^2=(6-p)b\) in the mask
\(14hs+21kb=3g\), gives the polynomial identity
\[
 \mathcal H(w,p)=(6-p)(28hjB-12j^2)+21kgB^2=0.
\tag{2}
\]
For this derivation multiply the latter mask by \(6-p\)
and then by \(4j^2/g\), which is a unit here.
To verify the exact drift and its derivative, at \(p_0\)
write \(B=(3/7)(2-\varepsilon)\),
\(hj=1+5\varepsilon+6\varepsilon^2\),
\(j^2=1+4\varepsilon+4\varepsilon^2\), and
\(kg=-4-24\varepsilon-35\varepsilon^2\). Then
\[
 \begin{split}
 (7/27)\mathcal H(w,p_0)
   &=16[1+5\varepsilon+3\varepsilon^2-6\varepsilon^3]
       +(-4-24\varepsilon-35\varepsilon^2)(4-4\varepsilon+\varepsilon^2)\\
   &=5\varepsilon^3(4-7\varepsilon).
 \end{split}
\]
Also \(\mathcal H(1,p)=180p-72-112p^2\), so
\(\mathcal H_p(1,p_0)=-12\) is a unit. The polynomial
divided difference in \(p,p_0\) reduces to this derivative.
Since \(4-7\varepsilon\) is a unit, (2) gives exactly
\(v(p-p_0)=3d\).

The second original comparison gives
\(p(2j y+gh)=3g(1-w)\).
Here \(p,p_0,j\) are units, and replacing \(p^{-1}\) by
\(p_0^{-1}\) on its right after division changes
\(3g(1-w)/p\) by valuation at least \(4d\).
By multiplying out \(g,h,j,w\),
\[
 2j(y-w)=3g(1-w)/p-gh-2jw
        =(15/2)\varepsilon^2+O_{\ge4d}.
\]
In particular \(1-3w+2y=(1-w)+2(y-w)\) has valuation \(d\)
and \(R_*=(1-w)/(1-3w+2y)\) reduces to 1.
The term \(R_*q(w)\) has positive valuation since the
actual \(w-y\) does and the other labels are integral.
The reduced \(S(w)\) is \(S(1)=1/28\). Thus \(v(F_w)=0\).
From
\[
       3\theta+2=(7p-6)/(2p-3),\qquad
       \rho-w=\frac{(3\theta+2)F_w}{(1-w)^2 w(1/4+R_*)},
\]
the numerator of the correction has valuation \(3d\) and
its denominator has valuation \(2d\): \(2p-3\) and
\(1/4+R_*\) reduce to \(-9/7\) and \(5/4\), respectively.
Therefore \(v(\rho-w)=d\), so \(\bar\rho=1\).
The actual \(V(w)\) reduces to the unit \(V(1)\) in (1).
It follows that \(v(\eta)=-d\).

Finally **both** original pair members reduce to roots of
\(X^2-(6/7)X+1/7\), whose value at 1 is \(2/7\ne0\), and
they are units by their product. Thus each difference from
\(\rho\) is a unit. Both \(S(r),S(e)\) are units as well:
a zero would give a reduced ratio \(2\) or \(1/2\) by
\(S(r)=r^3(2e-r)/12\) and its counterpart, whereas
\(s^2/b\) reduces to \(36/7\ne9/2\). Equation (1) would
force both \(V(r),V(e)\) to have valuation \(-d\),
contradicting their integrality.

## 3. Stable lifts of the two remaining ground residues

All fractions below describe elements of the residue field. We
obtain them by reducing **unit-denominator original formulas**
from the actual chart, not by setting a characteristic-zero
denominator equal to zero. In particular neither of the following
uses the singular polynomial clearing to read \(\rho\).

* At \(w\equiv215=2/3\) the receipt has \(z\equiv320=-3/2\).
  Here \(h\equiv0\) but \(g,D=21k\) are units. The original
  \(s=gz,\ b=b_N/D\) give \(s=-1/2,\ b=1/7\). Instead of
  reducing \(P/h\), use \(p=6-s^2/b=17/4\), with \(b\) a
  unit. Then \(y=s/p=-2/17\) and
  \(R_*=(1-w)/(1-3w+2y)=-17/63\), since \(1-3w+2y=-21/17\).
  The ordinary \(S(w)+R_*q(w)\) gives \(F_w=22/35721\);
  for example \(S(w)=74/567\) and \(R_*q(w)=-4640/35721\).
  Now \(2p-3=11/2\) and \(1/4+R_*=-5/252\) are units.
  With \(w,1-w\) units, the actual affine-root equation gives
  \(\rho=-8/7\).
* At \(w\equiv515=3/5\), the receipt keeps \(z\equiv0\) or
  \(47=15/14\). The \(z\equiv0\) residue is already impossible
  under the original \(k\)-nonunit argument of ingress §2;
  that argument uses \(k\ne0\) exactly and is not a residue
  inversion. At \(z\equiv15/14\), use the unit \(h=1/5\)
  in \(p=P/h=57/7\), which together with \(s=gz=6/7\)
  gives \(b=s^2/(6-p)=-12/35\) since \(6-p=-15/7\) is a
  unit. Thus the original formula for \(b\) is recovered
  without inverting the reduced \(D=0\).
  Now \(y=2/19,\ 1-3w+2y=-56/95,\ R_*=-19/28\).
  In \(S(w)+R_*q(w)\) use \(w^2-sw+b=-87/175\) and
  \(R_*(w-y)=-47/140\); this gives \(F_w=279/30625\).
  Since \(2p-3=93/7,\ 1/4+R_*=-3/7\) and \(w,1-w\)
  are units, the original root formula gives \(\rho=-1/4\).

In both rows \(H_w=(w-\rho)F_w\) is a unit. Eliminating the
common multiplier in the actual \(w,y\) instances of (1)
requires
\[
        P_{\rm G}(69y)\,J_{\rm den}
             =P_{\rm G}(69w)\,J_{\rm num},
 \qquad J_{\rm num}/J_{\rm den}=H_y/H_w,\qquad
        H_y=(y-\rho)S(y),
\tag{3}
\]
where the common \(a_0^{-5}\) normalization of \(V\) cancels.
The exact ratios at the two literal rational residue models are
\[
 \frac{H_y}{H_w}\Big|_{h=0}=\frac{61^2 3^6 7}{19\cdot17^5},
 \qquad
 \frac{H_y}{H_w}\Big|_{k=0}=
                  -\frac{4\cdot3^5 5^4\cdot7}{17\cdot19^5}.
\]
For instance \(S(y)=1342/(21\cdot17^4)\) in the first row and
\(-10044/(35\cdot19^4)\) in the second. Using the five
complementary roots \(265,322,379,543,575\), direct five-factor
multiplication gives the following *residues*:
| row | \(69w,69y\) | \(P_{\rm G}(69w),P_{\rm G}(69y)\) | \(J_{\rm num},J_{\rm den}\) | left, right of (3) |
|---|---|---|---|---|
| \(h=0\) | \(46,181\) | \(416,450\) | \(473,218\) | \(364,10\) |
| \(k=0\) | \(170,278\) | \(294,338\) | \(302,331\) | \(639,54\) |

Both crossed pairs are unequal. This is a single use of the same
paid profile comparison at two finite residue models; no norm
or candidate arithmetic is repeated.

## Verification

The residue support is from the byte-pinned single-role receipt,
not a replay. The \(g\)-drop and unit-clock arguments and the
two \(h/k\) crossed inequalities are given in exact written
algebra. The optional \(\mathtt{check_hk.py}\) independently
checks just those two fixed products via rational arithmetic
and reduction, with one standard-library process and a
five-second external cap, no other prime or input. It was not
run in preparing this packet. The retained non-ground
quartic, ascending \((168,81,563,641,1)\), is not analyzed here.
