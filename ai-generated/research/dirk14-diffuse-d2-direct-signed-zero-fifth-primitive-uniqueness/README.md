# A primitive uniqueness test for the first separated zero-self row

This is a structural version of the [fixed first-five obstruction](../dirk14-diffuse-d2-direct-signed-zero-fifth-weight-cap/README.md). For the stated actual lower profiles, two simple nonzero guards make the next separated zero-self row unique in its numerical clock. They exclude a live sixth with zero effective fifth donor tap, even if those first-five clocks move while still paying the original low reads. The result is not a whole-tableau impossibility.

## The actual lower calibration

Let the first four normalized chronological clocks be $0,y_1,y_2,y_3$, distinct real numbers, with height $g=0$ at the origin and nonzero heights at the three other clocks. Let $L_4$ be their monic hull. Use the actual first-four scalar reads $Jp+gP(p)$ for all $p\in P_4$, where $J$ is integration from zero, and actual marked reads $gH,gS$ on the inputs $g,Yg$. The fixed linear polynomial map satisfies $P(P_3)\subseteq P_1$ and $P(P_4)\subseteq P_2$, and $H\in P_1$, $S\in P_2$. Suppose there is an actual fifth at a separated clock $v$, carrying the same lower reads with self tap exactly zero. No weight or sign hypothesis is needed for this normalized statement.

Let $r\in P_3$ be the first-four interpolant of $g$, let $c_3=[Y^3]r$, and put
$$
 r_1=Yr-c_3L_4,\qquad \ell=H-P(r),\qquad V=S-P(r_1).
$$
Thus $r_1$ interpolates $Yg$ on those same clocks, $\ell\in P_1$ and $V\in P_2$. On all four original clocks $Jr=\ell r$ by the actual marked and scalar actions. Comparing the leading coefficient gives the exact polynomial identity
$$
 Jr=\ell r+kL_4,\qquad k=c_3(1/4-\ell'),\qquad \kappa=1+\ell'.
$$
The first guard is $k\ne0$.

## Force the true candidate self to zero without dividing by a height

Integrating the primitive identity once more and using $J(Yr)=YJr-J^2r$ gives
$$
 \kappa Jr_1=(Y-\ell(0))Jr-\tfrac54 c_3JL_4 .
$$
The actual input $L_4$ is zero on each of the first four rows, so $JL_4=-gP(L_4)$ at each of those clocks. At the three nonorigin clocks, the known marked equations also give $Jr=g\ell$ and $Jr_1=gV$. Divide by these three **already-live old heights**. Both resulting polynomial sides have degree at most two, so
$$
 \kappa V=(Y-\ell(0))\ell+\tfrac54 c_3P(L_4)
$$
identically, with no division by $\kappa$.

Now let a separated candidate at $t$ see only the first four donors and its own coordinate. Keep the same original lower demands at arbitrary true height $g_t$ and self $d$. Put $\Delta=g_t-r(t)$. By its actual scalar and marked actions,
$$
 g_t\ell(t)-Jr(t)=d\Delta,\quad
 g_t V(t)-Jr_1(t)=d\bigl(t\Delta+c_3L_4(t)\bigr),\quad
 JL_4(t)+g_tP(L_4)(t)=dL_4(t).
$$
Substitute these three exact equations into the two primitive identities. The common coefficient is
$$
 d\bigl(\ell(t)\Delta-kL_4(t)\bigr)=d^2\Delta=0 .
$$
If $\Delta=0$ then its first original mark gives $kL_4(t)=0$, contrary to separation and the first guard. Hence $d=0$. This includes the case of an actual zero candidate height and uses no assumed marked rank at the candidate.

## Identify the only separated clock

Putting $d=0$ in the first and third candidate equalities gives the necessary scalar compatibility
$$
 C(t)=0,\qquad C=\ell\,JL_4+(Jr)P(L_4)\in P_6 .
$$
The second guard is that $C$ is not identically zero. At the three nonorigin old clocks it vanishes by the actual old reads. There is a double zero at the origin because both primitive inputs vanish there. Thus $YL_4$ divides $C$. The actual fifth with zero self also obeys the same two equations, so $C(v)=0$. Its degree bound and nonzero guard give
$$
 C=\text{nonzero constant}\cdot YL_4(Y)(Y-v).
$$
There is no other separated clock. This does not claim a unique stage row at the same numerical clock.

In particular, let a finite literal sixth weighted row have nonzero individual sixth weight, zero individual fifth weight, nonzero physical scale, and the stated retained weighted scalar and marked demands. Normalize that row by its **live receiver** weight and scale. Its effective fifth donor coefficient is zero, so it sees only the first four and itself. The two guards force its clock to coincide with the fifth, contradicting actual separation. The fifth physical stage was not deleted and its weight was not divided through.

The exact replay checks all 35 original first-five comparisons, the literal zero fifth self, the two primitive identities, and both guards in the original field. In any genuine nearby first-five family preserving the stated reads, the guards stay live by continuity of the distinct-site interpolants. The resonant case $k=0$, the zero polynomial $C=0$, repetitions, and changed lower reads remain separate. No unrestricted 20-stage or zero-weight claim is made.

Use Python FLINT 0.9.0 and SymPy:

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
