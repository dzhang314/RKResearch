# The zero-fifth-weight exception is a linear low profile

Keep the original retained first-four lower calibration and the actually separated zero-self fifth of the [primitive uniqueness proof](../dirk14-diffuse-d2-direct-signed-zero-fifth-primitive-uniqueness/README.md). Neither nonzero guard on its two scalar or primitive coefficients is imposed here. Any separated sixth seeing only those first four donors and itself forces a linear height profile on all six sites. In particular this excludes a zero fifth individual weight with a live sixth wherever the genuine six-donor leading fifth coefficient of $g$ is required to be nonzero. A separate exact rational local fixture shows that the linear exception itself is genuine.

## No separated sixth in the nonzero primitive branch

Retain its notation: $Jr=\ell r+kL_4$, $r_1=Yr-c_3L_4$, $V=S-P(r_1)$. The undivided primitive transfer gives $d^2\Delta=0$ and
$$
 d\Delta=\ell(t)\Delta-kL_4(t),\qquad \Delta=g_t-r(t)
$$
at a candidate seeing the first four and its own separated coordinate. These identities used no division by $k$, $1+\ell'$, or a candidate height. If $k\ne0$, separation forces $\Delta\ne0$, hence $d=0$.

Use both compatibility polynomials
$$
 C_0=\ell\,JL_4+(Jr)P(L_4),\qquad
 C_1=V Jr-\ell Jr_1 .
$$
The actual scalar and marks imply that each vanishes at each of the three proper prior clocks. The primitive inputs vanish at the origin, so both polynomials have a double origin zero. The actual zero-self fifth $v$ is a zero of both, as is any candidate with $d=0$. Each degree is at most six, so each is a constant times $YL_4(Y)(Y-v)$, possibly with zero constant.

They cannot **both** be identically zero. If they were, the primitive $Jr_1=YJr-J^2r-c_3JL_4$ would give $Jr\mid\ell\,J^2r$ by substitution. Since $k\ne0$ and $L_4$ is simple at the origin, differentiating $Jr=\ell r+kL_4$ at zero shows $\ell(0)r'(0)\ne0$. Also $c_3\ne0$. Thus $Jr$ has degree four with an exact double origin zero, and $J^2r$ has degree five with an exact triple origin zero. There is a nonzero root $z$ of $Jr$, in the complex numbers if necessary, at which $J^2r(z)\ne0$: otherwise every nonzero root of the derivative $Jr$ would produce multiplicity one higher in $J^2r$, exceeding degree five. The divisibility gives $\ell(z)=0$, and the primitive identity gives $L_4(z)=0$. Hence $z$ is an actual nonorigin old donor with $r(z)=g(z)\ne0$. Differentiating that same identity at $z$ gives $(1-\ell')r(z)=kL_4'(z)\ne0$.

Now differentiate $C_0$ and $C_1$ at $z$. By the original old scalar and marked values their derivatives are respectively
$$
 (\ell'-1)JL_4(z),\qquad (1-\ell')Jr_1(z).
$$
Since $\ell'\ne1$, both primitives vanish at $z$. The identity for $Jr_1$ now gives $J^2r(z)=0$, a contradiction. Thus a nonzero compatibility polynomial has only the known fifth as an additional separated root. No separated sixth is possible in this branch, even when the scalar polynomial $C_0$ alone vanishes.

## The zero primitive branch is linear

If $k=0$, then $Jr=\ell r$. The nonzero polynomial $r$ has degree $m\in\{1,2,3\}$ and $r(0)=0$. Leading terms give $\ell'=1/(m+1)$; differentiation gives $(Y-z_0)r'=m r$, where $z_0$ is the root of $\ell$. Comparing coefficients around $z_0$ gives $r=\gamma(Y-z_0)^m$, and the origin forces $z_0=0$. Thus $r=\gamma Y^m$ and $\ell=Y/(m+1)$.

For any separated candidate retaining the original marks, the identities $d^2\Delta=0$ and $(d-\ell(t))\Delta=0$ now imply $\Delta=0$, since $\ell(t)\ne0$. Apply this both to the existing fifth and to a hypothetical sixth with zero effective fifth tap. For the zero-self fifth the scalar read on $L_4$ therefore requires a zero of
$$
 JL_4+\gamma Y^m P(L_4)
$$
away from the first four sites. This polynomial has degree at most five and is divisible by $L_4$. For $m=2,3$ it has a double origin zero, forcing a multiple of $YL_4$. This multiple is not zero: for $m=2$ its degree-five leading coefficient is that of $JL_4$, and for $m=3$ its quadratic origin coefficient is that of $JL_4$, nonzero by the simple origin. Thus $m=2,3$ cannot supply the actual separated fifth. For $m=1$, compare the degree-five and degree-four coefficients, using $\deg(Y P(L_4))\le3$. The only additional root is
$$
 v=(y_1+y_2+y_3)/4 .
$$
Any separated sixth seeing no fifth has the same linear profile.

For the physical implication use only the live receiver division $M_{6j}w_j/(\eta w_6)$ as in the predecessor: a zero fifth individual weight forces a zero effective fifth tap without deleting its row. In the linear exception, the actual polynomial interpolating $g$ across all six rows has degree one, so $[Y^5]r_0=0$. The direct signed mixed-donor normalization genuinely uses this coefficient in defining $\rho$; the zero-weight escape therefore changes that rank, not just a sign. Repeated clocks, a dead sixth, changed lower profiles, and unweighted raw marked axes that do not have the stipulated weighted form remain outside.

## Exact local counterprofile

The executable constructs a rational linear case with first four normalized clocks $0,1,2/3,3/4$, fifth $29/48$, and sixth $5/4$ with self $31/240$. Its effective fifth tap is zero. It uses a zero individual fifth weight with live signed other weights and a deliberately nonzero raw sixth-to-fifth coefficient; all 42 normalized and 42 weighted original local comparisons hold. Thus the exception is nonvacuous even though the genuine mixed-donor leading coefficient fails. The weights are not asserted to be the actual scalar quadrature of an ordinary method. No width or full-order result is claimed.

Use Python and SymPy:

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python -B replay.py | diff -u expected.txt -
