# A true degree-seven old rank-four bank, with the dirty row first

Here is a literal **eleven-old causal tableau** for the degree-seven 11+9 search, with five old evaluation copies and an actual unweighted dirty row **before** the fourth quiet copy. It attains true old five-functional rank **four**, unlike a dirty stage after that copy. This is an old-only existence result. It does not impose the separate old origin/common-kernel-root condition, attach a scalar rule, construct any of the nine new rows, or establish ordinary order fourteen.

## The first independent high control occurs at the fourth quiet copy

Retain the original first eight rows at $r=17/100$. Their actual low features and through-seven grade expressions are from the [five-copy/dirty bank](../dirk14-degree-seven-five-copy-dirty-old-bank/README.md). Write $h$ for their true cubic defect, and define the two literal size-seven deviations
\[
                           d_1=c^3h,\qquad d_2=h^2 .
\]
Put $\rho_6=A_o c^6-c^7/7$. On the two original nonzero quiet copies $1,r$, the actual reads $A_o d_1,A_o d_2$ are independent. The unique combination of these and $\rho_6$ that vanishes at both, with coefficient of $\rho_6$ one, is the output of
\[
       v=-\frac{65012853}{17178875}\,d_1
          -\frac{92424402}{12270625}\,d_2+c^6
\]
minus $c^7/7$. On the original eight rows this corrected output vanishes on the three quiet copies. Its values on the five dirty rows uniquely interpolate a literal $W\in hP_3+\mathbb R h^2$. To reduce the *actual* rank, we require $A_o v-c^7/7=W$ on each added physical row. This is a true unpadded high output, not an assigned defect polynomial without row taps.

The new ninth physical row is dirty, at normalized $c=-1/2$ with height $h_9$ selected below. It must read the nine original low features $P_5+hP_2$, prescribing the actual graded outputs at its own $(c,h)$. Its nine chronological source coordinates are precisely the first eight and its own self. Let $\theta$ be any low-feature solution matching the eight existing inputs of $v$, and $\nu$ the one-dimensional null relation of those eight input rows. With $L(\theta)$ the feature evaluation at the new $(c,h)$ and $U(\theta)$ its stipulated output, the true read of $v$ on this physical row is
\[
       U(\theta)+\frac{v_9-L(\theta)}{L(\nu)}\,U(\nu).
\]
Thus the required $W(c,h)+c^7/7$ yields the original undivided equation after multiplying by the feature pivot $L(\nu)$. At $c=-1/2$ its monic polynomial is
\[
 \begin{aligned}
 h^4
 &-\frac{1074987389499}{1223333949040}h^3
 -\frac{13314453811919641}{104991412842408960}h^2\\
 &-\frac{65509834167826327}{17638557357524705280}h
 +\frac{7767344078056369}{338660301264474341376}.
 \end{aligned}
\]
It is irreducible with four simple real roots, and coprime to the original feature pivot. Choose the unique root in $(.0052,.0053)$. Exact Sturm isolation and arithmetic in its real algebraic field certify the physical ninth row, including its nonzero actual cubic defect and the original high read.

After this dirty stage, place the fourth and fifth quiet copies at normalized $2/5,3/5$. Each has access to the first nine *plus its own* source, not to a later row. Its new ten-by-ten feature system uses the original nine low columns **and the actual input $v$**. The extra pivot is $x^6-P_v(x)$, where $P_v$ is the scalar part of $v$ recovered from the first nine low input coefficients. Both pivots are checked nonzero with the actual algebraic $h_9$. This pays the new high output $A_o v=x^7/7$ on the fourth/fifth quiet copies ($W$ vanishes there), with exact original low primitive and nuisance reads. In particular the fourth quiet row now has ten sources rather than the nine-source hypothesis of [the earlier cap](../dirk14-degree-seven-early-quiet-causal-rank-cap/README.md).

## Actual old decoder, ranks and remaining high freedom

Use physical dilation $a=4/5$. The full square on $P_7+hP_2$ is live and its first eight inverse rows define $D$. Its arbitrary-vector evaluation identities hold at all five quiet copies. The dirty row is intended to receive zero output weight, but does not act as an evaluation copy. The replay checks the true row sums, triangularity, all **85** original old stage profiles through size seven and exact deviation ranks $3,5$. The two-plane $\mathcal E=D(F_7)$ has a live degree-seven direction and lies in the five-measured-site hull times $P_2$. The two quotients have gcd one; there is no common sixth old zero.

The genuine original vector relation $A_o v-c^7/7=W$ belongs to the actual $F_7$ on all eleven old rows, after physical scaling. Hence the space $F_7+\mathbb R\rho_6+A_o F_7$ has dimension at most seven; the two original inherited clean reads show equality, verified directly by exact rank. The [intrinsic density identity](../dirk14-degree-seven-early-quiet-causal-rank-cap/README.md) gives rank $7-3=4$ for the true five old functionals. This is the genuine old rank condition, not just vanishing of a surrogate determinant.

One actual high direction remains at the last quiet row: add a multiple of $f_7(v) f_6-f_6(v) f_7$ to its physical row, where $f_s$ are the two decoder coefficient functionals. This is nonzero, annihilates all original lower inputs and $v$, and no causality is lost on the last old row. It preserves the existing rooted profiles and true old rank four. A separate compatibility is needed for the old moment kernel to vanish at the intended future reverse origin. Neither that compatibility nor any future rank-five realized mark space is claimed by this fixture.

## Replay

With Python and SymPy:

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -

The exact rational calibrated input is the five-copy/dirty bank's original eight-row source. The height isolation, literal matrix inversion, 85 rooted comparisons, high relation and intrinsic rank then use exact arithmetic in the designated real quartic field.
