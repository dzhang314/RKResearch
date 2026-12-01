# Moving the earlier dirty seventh still fails the true inherited rank at the quiet eighth

Retain the first six physical rows of the original causal old bank, then put one genuine live-height dirty seventh before a third literal quiet old copy in row eight. In the degree-seven $P_7+hP_2$ feature framework this chronology cannot make the **true inherited high read projection rank one**. There is a unique exact real nonpolar candidate for two selected high marks; it is a literal positive eight-row prefix, but its first previously unaccounted through-seven rooted deviation forces rank two. This is not a general bound or an exclusion of putting two genuinely dirty rows before the third quiet copy.

## Exact five-column reduction before selecting any later rows

Work at normalized clocks. The first six are inherited, with quiet copies at $0,1$; the four others have original nonzero actual $h=A c^2-c^3/3$ at $1/4,1/2,3/4,1$. The true through-six nuisance rank is already three there. A full degree-seven decoder with eleven old rows has kernel of dimension three, so this inherited $hP_2$ is the whole through-six deviation space in the claimed fold. The original calibrated through-six reads on $P_4+hP_1$ are thus forced on any new dirty seventh in this framework.

Let the seventh have clock $z$ and live actual height $h(z)$, and let the eighth be a literal quiet evaluation/corrected integration at a numerical clock $r\ne0,1$. To be literal it must integrate $P_5$ and kill $hP_2$ with its actual chronological donors. The true inherited two-output projection on quiet $1,r$ includes $A_o(c^3h)$, $A_o(h^2)$ and $\rho_6=A_o c^6-c^7/7$. At $1$, the actual $\rho_6$ is $1/2688$. Hence rank one requires the two actual high inputs
\[
     v_1=c^3h+\tfrac7{30}c^6,\qquad
     v_2=h^2-\tfrac14 c^6
\]
to read respectively $(7/30)r^7/7$ and $-(1/4)r^7/7$ at the literal quiet eighth. These constants are measured from the original quiet row, not chosen freely.

Modulo the first six eligible donor coordinates, the low feature relations have three explicit generators: the five-site scalar hull, and two scalar interpolants paired with nuisance coefficients $c-1,c^2-1$ (the inherited dirty/quiet pair at $1$ enforces those nuisance zeros). Add the two original high inputs after subtracting low interpolants matching their first-six values. These five inputs all vanish on the first six chronological sources. Let $D(z,h)$ be their actual values at the dirty seventh. The required outputs on the quiet eighth are a five-vector $C(r)$, and their own values at the quiet eighth are $C'(r)$ because all nonzero scalar outputs are true primitives. Therefore with real dirty tap $t$ and self $s$ the exact **undivided** equations are
\[
                       t D(z,h)+s C'(r)=C(r).
\]
Each $C$ component has double zeros at $0,1$ by the original evaluation and action identities, and degree at most seven. Their quotient by $r^2(r-1)^2$ gives a full rank-four cubic coefficient matrix, checked exactly. Hence $C$ and $C'$ are independent at every separated $r$ (the monomial vector $1,r,r^2,r^3$ and its derivative are independent). In particular the dirty tap cannot be zero. The one common coefficient null of $C,C'$ gives the **true height lock**
\[
             h(z)=L_3(z)=-\frac{90z^3-170z^2+96z-15}{84}
\]
from $h(h-L_3(z))=0$. The zero-height case is outside the asserted live-height dirty seventh. At any repeated inherited dirty clock this height is exactly the original dirty height, hence the full $P_7+hP_2$ feature square would have duplicate rows. Those repeated collisions cannot pass as genuine new inputs.

## Original polar cases and the unique cubic

With the locked value, the five-vector $D$ lies in the cubic coefficient row span. In that basis, discard the nonzero common inherited dirty hull factor, leaving coordinates
\[
 d_0=\frac{10(9z-8)}7,\quad d_1=\frac{15(6z-5)}{14},\quad
 d_2=\frac{3(7z-5)}7,\quad d_3=-\frac{11z^2-36z+15}{14}.
\]
Membership in the true span of the output and its derivative is exactly the two undivided equations
\[
           d_2-2r d_1+r^2d_0=0,\qquad
           d_3-3r^2d_1+2r^3d_0=0 .
\]
Their resultant is a nonzero constant times
\[
         (9z-8)(90z^3-170z^2+96z-15)
                    (1089z^3-3443z^2+3630z-1275).
\]
The middle factor has $h=0$, not a live dirty row. At the **degree-loss polar** $z=8/9$, the first original equation is linear and forces $r=11/15$; that value fails the second original equation exactly. The independent linear combination of the two undivided equations forces
\[
            2(d_1^2-d_0d_2)r=d_1d_2-d_0d_3 .
\]
Its slope and constant are coprime in $z$, so a zero slope is also excluded without division. The remaining cubic is irreducible with exactly one real simple root, isolated near $.953545009225$. Its actual height is nonzero and the forced $r$ is near $.902200979705$, distinct from all the other numerical sites. These approximations describe the branch only; the replay selects the exact isolated real algebraic root.

## Literal candidate and what its true rooted profiles disprove

On that root the actual seventh solves its live seven-column $P_4+hP_1$ feature system using the first six and its own self. The genuine quiet eighth solves its live rank-eight lower input system and pays *all nine* $P_5+hP_2$ reads. Both original $v_1,v_2$ high equalities are verified exactly; its tap into the new seventh is live. The row sums, actual heights and chronological zeros are also verified. This is a literal eight-row prefix, not a surrogate realization of just the quotient equations.

But the height lock makes $h^2=h L_3(c)$ on the actual dirty support, so $c^3h,h^2$ no longer provide two independent extra through-seven deviations modulo $F_6$. The program enumerates all **85** true physical stage profiles through size seven. Their true deviation ranks remain $3,5$, and the first independent extra test is the zero-based rooted address 65: the unary root above the five-leaf bush, with deviation
\[
                             d=A_o c^5-c^6/6 .
\]
On the two actual inherited quiet rows, the determinant of the original reads of $A_o d$ and $\rho_6$ is strictly between $-7.36\cdot10^{-11}$ and $-7.34\cdot10^{-11}$. This is a live original high read, not an unweighted surrogate. The true projected rank is therefore already two, contradicting the needed drop. No later physical row can change those inherited causal reads.

The cap retains arbitrary real clocks and nonzero physical common scaling in the stated first-six-retained chart. It does not exclude zero-height rows that are genuinely dirty only at a higher grade, a changed first-six geometry, or a different placement of two proper dirty rows before the next quiet copy.

## Replay

With Python, SymPy and python-flint:

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -

The rational symbolic eliminants, exact real cubic-field matrix and true rooted vectors are reconstructed. The final small value is checked by an outward enclosure of the original algebraic determinant.
