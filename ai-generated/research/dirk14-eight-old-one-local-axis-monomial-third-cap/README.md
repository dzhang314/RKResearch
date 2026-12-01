# One-local S: the monomial third is impossible

Use the actual one-axis flag in the
[regular third-branch cap](../dirk14-eight-old-one-local-axis-regular-third-cap/README.md),
in the restored eight-old/twelve-live-late frame
with true $H=D_2$ supported only at the unique old
overlap $a$ and actual $S=N^\top H$ supported on
at least four different numerical labels off that
axis. The true $D_0=D_1=0$ is retained.
Here handle its remaining first-mark quotient
$k=0$, with no later-repeat assumptions.
The first three distinct proper nonaxis heights
are live and all earlier waiting repeats flat by
the original scalar/marked argument in that packet.
There must be such a third clock by the original
degree-13 scalar square test.

Normalize the first distinct proper nonaxis
clock and its height to $1$, and let $r,z$
be the next two distinct proper nonaxis clocks.
The scalar rules force the actual second
normalized height $r^3(2-r)/(2r-1)$, with
$r\ne0,1,1/2,2$.
Let $L\in tP_2$ be the cubic interpolant of the
actual first three proper heights and zero at
origin. The true first-mark quotient is
$JL+LF=kC=0$ with $F$ affine and
$C=t(t-1)(t-r)(t-z)$, $JP(x)=\int_0^x P(t)\,dt$.
The lowest term of $L$ forces $F(0)=0$, and
comparing coefficients in $JL=-[t]F\,tL$
forces $L=t^m$ for just one $m\in\{1,2,3\}$
using $L(1)=1$.

The scalar second height requires

$$
            r^{3-m}(2-r)-(2r-1)=0 .
$$

For $m=1,2,3$ the exact factorizations are
$-(r-1)(r^2-r+1)$, $-(r-1)(r+1)$, and
$-3(r-1)$, respectively. The quadratic
$r^2-r+1=(r-1/2)^2+3/4$ has no real roots.
Thus only $m=2,r=-1$ is allowed by separation.

Now the true scalar execution on the four-site
off hull $C=t(t^2-1)(t-z)$ gives $JC+LQ=0$
at the proper clocks $1,-1,z$, where $Q=K(C)$
is one affine polynomial by the **actual** grade
$K(P_4)\subseteq P_1$. With $L=t^2$ and all
three proper clocks nonzero, $JC/t^2$ must
agree with $-Q$ on those three distinct sites.
Its exact remainder modulo $(t^2-1)(t-z)$ is

$$
                  -\frac{z}{20} t^2-\frac{2}{15}t+\frac{3z}{10}.
$$

Equality with an affine polynomial at three distinct
sites makes the degree-two coefficient vanish, so
$z=0$, contradicting a separated proper third.
Thus no later-origin change can be reached in this
monomial branch. The result uses the genuine
degree-four scalar action, no unsupported high
mark or next-row condition.

## Replay

Run python3 -B replay.py with SymPy, compare
expected.txt, and run sha256sum -c SHA256SUMS.
The finite arithmetic checks all real monomial
factors and the original scalar remainder.
