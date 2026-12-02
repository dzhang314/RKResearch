# Two exact nonpolar old pairs with a degree-five paired input

There are exactly **two unordered real pairs** of distinct clocks $a,b$ (neither equal to $1$) with live $J_6(a),J_6(b)$ that satisfy the two old conditions below. They give degree-five, not degree-six, paired primitive inputs. This is a different old rank stratum from the [live degree-six projection](../dirk14-diffuse-d2-direct-signed-four-control-ledger/README.md). The assertion is about old anchors only, not the existence of signed scalar nodes, causal rows, or a complete tableau.

## The original two old conditions

Let $J_j$ be monic Jacobi for $X(1-X)\,dX$ on $[0,1]$, $B_3=(X-1)(X-a)(X-b)$, and $F=B_3^2$. In the distinct-site direct signed frame, a paired scalar input $p_\star\in P_5$ must vanish at the reverse origin. Its condition $\int p_\star B_3P_4=0$ is the signed-cardinal annihilator condition. The original degree-thirteen scalar exactness pays these tests; the old weighted sites and last anchor are roots of $B_3$. Equivalently
$$
Q=(X-a)(X-b)p_\star/X\in\langle J_5,J_6\rangle,
\qquad Q(a)=Q(b)=0.
$$
Thus the old degree-five case requires
$$
\Delta_{56}=J_5(a)J_6(b)-J_5(b)J_6(a)=0.
$$
On the nonpolar pairs below both $J_5$ evaluations are also live, and the unique monic $Q$ really has degree six. Thus $p_\star$ really has degree five.

The primitive must annihilate the original $U'=\langle F',XF',F\rangle$. Write $Jf(X)=\int_0^X f$, $J_1 f(X)=\int_1^X f$. The first two primitive tests reduce by parts to the single remaining $\int (Jp_\star)F=0$, since the actual annihilator pays $\int p_\star F$ and $\int Xp_\star F$. This orientation can be proved **without** dividing by $\Delta_{56}$. Indeed $G=Jp_\star/X^2\in P_5$. The polynomial space $(B_3P_4)'$ inside $P_6$ is exactly the common kernel of $J_1U(a),J_1U(b)$, since integrating from $1$ recovers the three required zeros. In the positive $X^2$ pairing, $G$ annihilates this space by integration by parts and the actual paired condition. Thus its functional has the form
$$
U\longmapsto\int_0^1 X^2 G U=A\,J_1U(a)+C\,J_1U(b)
$$
with $(A,C)\ne(0,0)$. Since $G\in P_5$, it kills the monic degree-six polynomial orthogonal for $X^2$. That polynomial is $K'$ where $K=-(1-X)J_6/7$, by integration by parts and the original Jacobi orthogonality. Hence $A K(a)+C K(b)=0$. At live $K(a),K(b)$ the last orientation test is therefore equivalent to
$$
\chi=K(b)J_1F(a)-K(a)J_1F(b)=0.
$$
This is a true paired orientation on the degree-drop stratum, not a limit of the old live determinant proof.

## Exhaustive exact symmetric elimination

Divide $\Delta_{56}$ by $a-b$ and $\chi$ by $(a-b)(a-1)(b-1)$, all earned nonzero factors for this scope. In $\sigma=a+b,\pi=ab$ the resulting symmetric equations both have degree five in $\pi$. Their exact resultant is a nonzero constant times $(\sigma-1)^3 R_{12}R_{20}$ with irreducibles of the indicated degrees. The script reconstructs each $\pi$ from a true linear subresultant and verifies the original divided equations in the exact quotient.

The $\sigma=1$ common-root gcd is exactly the corresponding Jacobi polar gcd. The $R_{12}$ quotient likewise gives zero constant and linear remainders of $J_6$ modulo $X^2-\sigma X+\pi$, so neither provides a nonpolar branch. Conversely the resultant of those two polar remainders is the $(\sigma-1)^3R_{12}$ part only. All leading coefficients needed to reconstruct $\pi$ are tested as units on their exact factors.

Exact real isolation gives **two** real roots of $R_{20}$. Both have $\sigma^2-4\pi>0$ and individually live $J_5,J_6$ values at the two resulting clocks. The exhaustive pairs, approximately, are
$$
(-.04987657834,\ .76014705595),\qquad
(.20665006004,\ .60846843302).
$$
Each can be labeled $(a,b)$ in either order at this scalar stage. One pair has an exterior clock, and the other is wholly inside $(0,1)$. The replay also builds each actual degree-five polynomial $p_\star$ and verifies its paired primitive cancellation.

If a later signed scalar attachment realizes one of these pairs, the unique pre-anchor overlap moves into $wP_5$. This changes which input comparison is redundant: the scalar degree-six input can no longer be dropped using that line. Whether the paired polynomial's numerator lies in the **three already paid lower marked** numerators, or instead determines one of the high targets, needs the actual signed scalar geometry and chronology. No extra causal freedom is asserted here without those tests.

Run `PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py` with SymPy and Python FLINT 0.9.0 and compare with `expected.txt`. The exact SymPy polynomial/real-root arithmetic and Arb guard checks use no external staged coefficients.
