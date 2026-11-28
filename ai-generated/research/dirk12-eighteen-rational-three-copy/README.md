# Exact ordinary DIRK12 with 18 stages over the rationals

This literal lower-triangular tableau improves the ordinary rational
DIRK12 upper from 19 to **18**. The first two diagonal entries are
\(0\) and \(1/60\), so this is genuinely implicit and has nonconstant
diagonal. The same exact order holds over every nontrivial
commutative ring inverting its coefficient denominator
\[
D=349241073553308482762149533600000000000
 =2^{14}3^{10}5^{11}7^{10}11^2\cdot13\cdot17\cdot19\cdot29\cdot43\cdot101\cdot409 .
\]
In particular the upper applies to every characteristic-zero field.
The extra primes mean it does not improve the \(12!\)-only upper.

## How the extra stage is saved

Keep the ten-row old bank and the seven nontraps
\[
C=\{1/18,1/6,1/4,1/3,1/2,2/3,5/6\}.
\]
Keep the three full forward copies at \(1/3,1/2,2/3\), but use
only three proper reverse heads instead of four. The twelve scalar
sites are \(0,1,C\) and the proper heads \(3/4,6/7,9/10\).
Take the unique degree-11 rule on these distinct sites. Its terminal
weight is \(17587/785400\).

The first two reverse nontraps are \(1/4,5/6\), followed by
\(1/18,1/6\). On the paid degree-six old residual space, the two
mixed top equations require one first-two compatibility. The
three reciprocal head distances sum to the required value:
\[
\frac1{1-3/4}+\frac1{1-6/7}+\frac1{1-9/10}=4+7+10=21 .
\]
The separate fixed-clock arithmetic proof explains this literal
chronological constraint. The same proof excludes this chart with
only \(12!\) inverted, not the rational tableau here.

The reverse block first uses literal trapezoids on the proper
heads, then solves its four low power actions using the four
available head donors and the forced offset diagonal. Its two
top directions act on \((\mathbf W_4,\mathbf x\odot\boldsymbol\Delta)\).
The second nontrap has a direction of second response \(1\).
At the third nontrap, subtraction of the earlier direction
gives pure \(\mathbf W_4\) response \(44/15\). Four actual
evaluation rows pay the second component. Three later rows pay
the pure fourth-power component on the remaining quotient;
the reciprocal-sum equation is exactly the needed compatibility.
The constructor checks both literal top pairings and the low
actions.

Transposition gives twenty-one raw rows. The first three suffix
rows differ from the old rows at \(1/3,1/2,2/3\) only by
the displayed copy-coordinate differences checked in the script.
Three causal redirects give eighteen physical rows, with no
nonzero entry added above the diagonal.

## Exact arithmetic and coefficient scope

The constructor \(\mathtt{construct.py}\) regenerates
\(\mathtt{tableau18.json}\) byte-for-byte (its default parameters
are the ones listed here). The independent command
\(\mathtt{python3\ -B\ verify.py\ tableau18.json}\) is an integer
rooted-tree replay, not a replay of the mixed construction.
It checks all **7,813** conditions through order 12 and the
density-normalized order-13 defects
\[
\text{bush}=\frac{67}{246343680},\qquad
\text{tall}=\frac{-27817442027}{43016085504000},\qquad
\text{mixed}=\frac{-1003}{1034643456}.
\]
The mixed tree is obtained by grafting the size-ten bush to
the root of the size-three bush; its density is \(130\).
The checker verifies the scalar numerators have the Bézout
identity
\[
-494\cdot67-33\cdot(-1003)=1 .
\]
All scale denominators divide powers of \(D\). The integer
tree identities therefore transfer under the inverse of \(D\)
in any commutative ring, and both these next defects cannot
vanish in a nontrivial target. This proves exact order there,
not just order at least twelve.

This construction changes the earlier 19-stage stability
function: the tall defect already changes its \(z^{13}\)
coefficient. It is not a fixed-function quotient. This
arithmetic packet is separate from any native Lean certificate.
