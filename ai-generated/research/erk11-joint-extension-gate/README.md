# The grade-nine bush and its unary sibling exclude every final clock of the sharp fourteen-row triple

The [positive first-/second-/third-Beta precursor](../erk11-fourteen-joint-positive-shifts/README.md) has a free last clock $v$. Fix its rigorously isolated six earlier parameters, leave $v$ free, and append a completely arbitrary fifteenth explicit stage. **No counts, clocks, incoming coefficients or potential output weights on that new stage can realize both $\ell_1,\ell_2$ through size nine.** Thus no continuation of the resulting first fourteen can be ordinary order eleven in 17 stages, by the general positive-shift cutoff. This is an exclusion of a specific ancestry, not an ordinary minimum. Even the physically duplicated limits at collisions cannot repair it. It leaves the positive joint fourteen-row result intact.

The two-tree identity below is also necessary for the whole regular compensated eight-site architecture when the same full physical rank and live-moment guards hold. We certify those guards on the isolated earlier fibre; exceptional ranks and zero-moment geometries in other fibres are not silently excluded.

## A uniform actual physical rank

Write $S_7=(0,\xi,s_1,s_2,s_3,t,u)$, $H=\prod_{x\in S_7}(X-x)$ and $G=H/(X-u)$. The first thirteen physical rows do not depend on $v$. Every coefficient in the last physical incoming row is polynomial of degree at most seven in $v$: each high entry is a constant times $G_j(v)P_j(v)$ of this degree or smaller; the low entries are linear combinations of primitives through degree five and these same high entries. At any $v\in S_7$ the incoming row duplicates its actual previous donor, including the origin and the low-prefix merge at $\xi$. Indeed $G_j$ vanishes at each earlier donor through $j$, and at any later donor the same formula was its actual tap. The compensated low formula then agrees as well.

For a tree through size eight, its last derivative profile is therefore polynomial in $v$ of degree at most seven if it is flat (all children of size at most five) or unary. The only possible missing shape is a size-six child accompanied by a leaf. The [checker](verify.py) selects fourteen actual leaf-grown trees without that shape and rigorously puts their physical determinant at $v=9/10$ between $-1.02\,10^{-5}$ and $-1.00\,10^{-5}$. Only one column varies with $v$, and this determinant vanishes at every one of the seven distinct clock collisions. It is thus a nonzero constant times $H(v)$. The first fourteen have full numerical rank through size eight **at every noncolliding $v$**, not just on the sample tableau.

## Two actual next trees

Let $\Delta_{k,a}$ denote physical output minus $\ell_k$ on the normalized size-nine bush, and $\Delta_{k,b}$ on the unary parent of the size-eight bush. Degree-seven scalar cardinal exactness gives
$$\Delta_{k,a}(v)=-\ell_k((X-v)H).$$
The low discrepancy for the size-eight bush is $D=X^7-\Pi c_{\rm low}^7=H+f$ with $f\in X(X-\xi)\mathcal P_4$: both $D$ and $H$ vanish at the origin and at the honest merged evaluation. Every donor of the high strict block is a zero of $H$ except the final slot, which cannot feed any later high row. Thus $BEH=0$. The first group of the triple's exact payments gives $q_kBEf=\ell_{k+1}f$. Degree-seven cardinal exactness also pays $Jf$. Since $JH$ has leading coefficient $1/8$, its cardinal quadrature discrepancy is exactly $\Delta_{k,a}/8$. Therefore
$$\Delta_{k,b}=\Delta_{k,a}+8q_k(BE-EJ)D=-8\ell_{k+1}H,$$
independent of $v$.

At the penultimate donor $u$, $G$ vanishes on all earlier scalar sites and only the final high stage can use its nonzero value at $u$. Consequently the common first reverse payments for $k=1,2,3$ force $\ell_kH=c\ell_{k+1}G$ with a single scalar $c$ on the regular branch. All six moments involved are verified nonzero here. The identity $H=(X-u)G$ gives
$$(1-u)\ell_kH=(c+k+2)\ell_{k+1}H\quad(k=1,2).$$
In particular $\ell_k((X-u)H)=(c+1)\ell_{k+1}H$. Substituting the bush and unary expressions into the two-output error determinant yields exactly
$$
\det\begin{pmatrix}\Delta_{1,a}&\Delta_{2,a}\\\Delta_{1,b}&\Delta_{2,b}\end{pmatrix}
  = -8(v-u)\{\ell_1(H)\ell_3(H)-\ell_2(H)^2\}.
$$
If $u\ne1$ and all these moments are live, the bracket cannot vanish: a common ratio $\ell_{k+1}H/\ell_kH$ at the two successive $k$ would obey both recurrence equations with consecutive distinct coefficients and nonzero right side. At the recorded real root, the interval certificate puts the full slope (including $-8$) between $2.98\,10^{-12}$ and $3.00\,10^{-12}$. So for all noncolliding $v$ the two directions are independent.

Since the fourteen columns of actual stage coordinates already have rank fourteen through size eight and both target columns equal their known paid rows there, the two size-nine residuals increase the augmented rank to sixteen. Adding any one physical stage to fourteen gives at most fifteen physical coordinate columns. The rank obstruction needs neither an assumed honest incoming row nor any assumed functional identity for its new outputs. For colliding $v\in S_7$, the fourteenth duplicates an earlier physical row. At any one noncolliding reference (for example $9/10$) the preceding rank sixteen implies after deleting its last physical column that the common first thirteen augmented with the two size-nine targets already have rank fifteen. After a duplicate and only one additional stage there are at most fourteen independent actual columns. Thus even these duplicated physical limits cannot work.

Run **python3 -B verify.py** and **sha256sum -c manifest.sha256**. The checker uses only the adjacent frozen positive packet and the Python standard library. It proves the nonzero interval statements exactly. The invariance, factorization, graft identities and linear rank implication are mathematical, not conditional on a numerical search.
