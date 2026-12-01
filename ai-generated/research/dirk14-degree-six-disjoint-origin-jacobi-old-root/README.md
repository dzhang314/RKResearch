# A changed-scale real old bank on the Jacobi rank locus, disjoint from origin

This is a **literal real ten-old causal bank** for a different degree-six $10+10$ search. It changes the actual physical scale of the [earlier Jacobi bank](../dirk14-moving-old-jacobi-ten/README.md) to $a=103/100$, putting all five old evaluation copies **away** from the future reflected origin $X=0$. Its two actual old moment-kernel polynomials have common factor **exactly $X$**. This is the old rank condition relevant to a grade-eight independent direction that vanishes at a future true reverse origin. No choice of scalar late weights, late-row attachment, or whole width-twenty DIRK14 tableau is asserted.

## The same exact Jacobi criterion, without an old site at zero

Let $B$ be the monic hull of the five **actual** old evaluation clocks in the reflected coordinate $X=1-c$. It always has $B(1)=0$ because the old physical origin is $c=0$. On $p\in P_6$ use the five original moment functionals
\[
              \int_0^1 Bp P_2,\qquad \int_0^1 B Jp P_1,\quad
                       Jp(X)=\int_0^X p(t)\,dt .
\]
Restrict to $p\in X P_5$. Integration by parts against a prospective dependence $\int B(qp+r Jp)=0$ gives $Br-(Bq)'$ orthogonal to $X^2 P_5$, where $q\in P_2,r\in P_1$. **The boundary at zero vanishes because $Jp(0)=0$, not because $B(0)=0$**. The boundary at one uses $B(1)=0$. The degree-six polynomial is a multiple of the monic $X^2\,dX$ Jacobi polynomial $J_6$, and the multiple cannot vanish for a nontrivial dependence: at the five simple roots of $B$, $B'q=0$ would make $q=0$, then $r=0$.

At an old root $\beta$, $q(\beta)$ divided by that multiple is $-J_6(\beta)/B'(\beta)$. The interpolation onto the five sites has degree at most two exactly when its two top cardinal coefficients vanish. Thus the rank is at most four on $X P_5$ exactly when both old Jacobi sums
\[
         \sum_\beta \frac{J_6(\beta)}{B'(\beta)^2}=0,\qquad
         \sum_\beta \frac{\beta J_6(\beta)}{B'(\beta)^2}=0
\]
vanish. This is the same criterion as in the earlier coordinate chart, now with **no old zero**. The same exact cubic reduction for the fifth reflected label $Y$ works with first four sites $\{1-a,1,1-ar,1-ax\}$.

## A new exact real box and the literal old rows

Set $a=103/100$. Solve the actual normalized ninth-copy compatibility $S(r,x)=0$ and the two Jacobi equations above in $r,x,Y$. The exact common real point lies near
\[
 (r,x,Y)=(.17073084504793578,\ .36913265217395285,\ .43045477145345059).
\]
The replay supplies a rational center and fixed rational preconditioner $P$ with radius $10^{-65}$, and computes all values and derivatives by 768-bit outward arithmetic. It proves
$\|P f(\mathrm{center})\|_\infty<10^{-115}$ and
$\sup\|I-P Df\|_\infty<10^{-55}$.
Thus $\mathrm{id}-P f$ contracts the closed box strictly into itself, and $P$ is invertible by the derivative bound. This is an independent changed-scale common root, not a continuity claim extrapolated from the old root. All five relevant old sites are mutually separated by more than $.17$ and by more than $.029$ from the proposed new origin, with $|B(0)|>.006$.

The original rational-function eight-row builder is replayed independently. Its two feature-null polynomials and exact ninth primitive compatibility are those of the original normalized $r$ bank. Append its normalized ninth copy $x$ and its normalized tenth copy $(1-Y)/a$. The square degree-six feature system is live by the actual two-by-two null-extension determinant verified on the new box. The ninth row's tap into the tenth is exactly zero by the original $S(r,x)=0$ compatibility. Thus the two appended rows are literal causal primitive/integration copies. The subspace of earlier deviations through size six is killed by the feature inverse; the five measured evaluation copies are scalar through size seven, and the actual decoded residual band at rooted size seven is $B P_1$ by the original rank-five old deviations and three-dimensional decoder kernel. These use the true old first eight and the two actual primitive rows, not a collocation row installed at the old numerical sites. Physical row scaling multiplies the degree-six integration defects by $a^7$; their exact original nonzero sites and values remain guarded.

The recovered original old moment matrix has live pivot on degrees $0,\ldots,4$ on $P_6$, of absolute determinant in $(1.8,1.9)\cdot10^{-24}$. Its first four rows on degrees $1,\ldots,4$ give a live minor on $X P_5$. Together with the exact Jacobi root this gives exact ranks five and four. The true old kernel therefore has dimension two with both constant coefficients zero, and its unique normalized basis $(p_1,p_2)$ has free leading pairs $(1,0),(0,1)$ in degrees five and six. Exact outward Euclidean remainder pivots show $p_1/X,p_2/X$ are coprime. Thus the common polynomial root is precisely the designated **disjoint** future origin. Also the original unpadded scalar moment $e_2=\int_0^1 B X^3p_1$ lies in $(3.80,3.81)\cdot10^{-9}$.

The motivation for the rank drop is genuine: if a candidate distinct late block has an actual initial zero self under $D_0=D_1=0$, the real $H=D_2$ and any newly used grade-eight direction $U$ can both vanish at that history. Six scalar input powers plus the two high directions then give actual relations $p+hq+u\,U/w=0$ with $p(0)=0$. The true old moment kernel must allow this common root, unlike the [coprime old bank](../dirk14-degree-six-live-d1-disjoint-complete-cap/README.md). The present leaf only supplies the old-side compatibility, not those actual new rows.

## Replay

With Python, SymPy and python-flint:

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -

The replay has no numerical solver or derivative extrapolation, and reruns the pinned exact original old input identities.
