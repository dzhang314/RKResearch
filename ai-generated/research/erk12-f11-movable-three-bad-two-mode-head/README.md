# A movable eleven-row dense-six head with three bad primitive sites

This constructs an exact real strict eleven-row forward bank
with **five** literal evaluation sites but only **two**
truthful primitive sites among those five. Three distinct
sites have genuine primitive discrepancies, which together
act in **two** independent physical contrast directions.
The first new site \(x\) still evaluates every stage vector
through size six exactly. Its primitive applied to a
size-six child is nevertheless wrong, so its original
unary size-seven stage value fails. This one-order difference
is the premise change from the
[older three-truthful-contact heads](../erk12-f11-real-dense-six-three-contacts).
There is no claimed completed Runge–Kutta method or
order-twelve upper bound in this packet.

## Exact open head construction

Use the guarded projected dense-five \(D_9\) and its
two-dimensional true size-six discrepancy space
\(H=\operatorname{span}(h_A,h_B)\) from the previous heads,
but do not require a common primitive zero at \(x\).
At the normalized old sites \(0,1,\sigma\), evaluation
and the primitive are literal in \(D_9\), as in the
[original projected nine-row bank](../erk12-f9-two-independent-sixth-means).

Fix \(\Theta=83/40\) and \(y=89/100\). Put
\[
 h_*=(I_yh_B)h_A-(I_yh_A)h_B,\qquad I_z h=\int_0^z h(X)\,dX .
\]
Then \(I_yh_*=0\).
The exact polynomial \(h_*/(X(X-1)(X-\sigma))\) is a
quadratic with positive discriminant. Choose the displayed
positive-radical algebraic root \(x\in(1.21,1.22)\);
the old projected scalar \(\sigma=27491050520/64450089383\).
The physical evaluation frame on \(H\) at \(x,y\)
is invertible. Thus the basis \(h_x,h_y\) with
cardinal evaluations at \(x,y\) exists and \(I_yh_y=0\).
In fact \(h_y\) is proportional to \(h_*\), since its
value at \(x\) is zero and its value at \(y\) nonzero.

Append the two original chronological rows and decoder
\[
 \begin{split}
 A_{10}&=I_xD_9,\qquad
 A_{11}=I_yD_9+(I_yh_x)q_x,\\
 q_z&=e_z^{\mathsf T}-\operatorname{ev}_zD_9
                       \quad(z=x,y),\\
 D_{11}&=D_9+h_x q_x+h_y q_y.
 \end{split}
\]
Here \(e_x,e_y\) pick the tenth and eleventh physical
coordinate, respectively. Short rows are padded by zeros,
so the tenth row does not read either new coordinate and the
eleventh reads only the earlier new row.
For all children through size five, \(D_9\) is the true
decoder. The tenth row integrates those exactly; hence
its original stage value on every tree through size six
is nominal. Thus its extra contrast in row eleven
vanishes on input children through five, and the
eleventh stage value is nominal through six too.
On each of those true size-six inputs, the actual \(q_x,q_y\)
are the evaluations of the true \(H\) discrepancy.
The two cardinal corrections therefore give the true
dense-six decoder on all original inputs. None of this
uses the tenth row as a true primitive on a size-six child.

Algebra on arbitrary stage columns gives literal evaluations at
\(0,1,\sigma,x,y\). The primitive is likewise literal at
\(0,y\), using \(I_yh_y=0\). At each of \(s=1,\sigma,x\),
the discrepancy is the *actual physical row*
\[
             R_s=I_sD_{11}-A_s
                    =(I_sh_x)q_x+(I_sh_y)q_y .
\]
No third independent primitive mode is inferred from the
three distinct locations. All three vectors
\((I_sh_x,I_sh_y)\) are nonzero and pairwise linearly
independent. The original contrast reads on the twenty
size-six shapes have rank two. Their exact primitive
discrepancies at each bad site are nonzero on **all twenty**
of those inputs. In contrast they vanish through five.
The original forward physical ranks through five and six
are respectively 8 and 11. The true safe size-seven sources,
with immediate children of size at most five, have rank
two in \(K_5P_1\), where \(K_5\) is the polynomial of the
five evaluation sites.

The equations permit \(\Theta,y\) to vary independently
near the displayed rational choices: the radical branch
is simple, the original denominators, cardinal evaluation
minor, pairwise bad-response minors, and input ranks are
open conditions. The exact definition of \(x\) continues
to impose \(I_yh_y=0\) throughout. In particular the
first new site is not pinned by a common primitive zero
of the two discrepancy modes.

## Exact independent replays

Use Python 3, SymPy and python-flint. Set RK_RESEARCH_DIR
for an out-of-tree replay. The exact number-field builder
pins the previous head and its original opening,
enumerates true trees by child multisets, and checks
all literal ranks and rows. The separate leaf-graft
replay builds its own tree census and independently
checks all the original low reads and the first genuine
unary failures at \(x\).

    sha256sum -c MANIFEST.sha256
    python3 -B head.py | cmp - head.log
    python3 -B independent.py | cmp - independent.log
