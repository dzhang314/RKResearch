# Five actual reverse rows in the scaled proper-overlap chart

This is a positive **five-row reverse prefix** and degree-thirteen
scalar rule, not an order-fourteen tableau. It retains the
[proper-overlap low rank and genuine early chronology](../dirk14-degree-seven-half-trapezoid-scaled-jacobi-overlap/README.md)
but uses the second increasing reflected $J_6$ root instead of
the third, and a different actual old row-eleven contact. Here
the first reverse physical rows are

$$
                  0,\qquad q=1,\qquad r=1/7,\qquad s=3/7,\qquad u=6/7 .
$$

The nonzero label $q$ is the one shared old/new measured label.
All six proper off clocks are distinct, and both physical
weights at $q$ are nonzero. The matrix rows are verified on
actual available inputs, not just moment or flag surrogates.

## Original third-off gate

Let $\boldsymbol{\theta}$ be the six-site cofactor of the
preceding construction, zero at the actual origin and shared
coordinates. Normalize the scalar mark $h_i=\theta_i/w_i$
by its live first off value so that $h_r=1$. The first off
row is the literal primitive on $P_2$ and fixes both the
shared tap $k$ and the cubic coefficient $a$. The second
off row pays the real $P_3$ action with its fixed cubic
direction and the same shared tap. Its height ratio is
$h_s=-27/5$, forced by the original cardinal relation.
Their actual quartic defects and first marked unaries
calibrate affine polynomials $K_4,R_0$ after division by
their live heights.

At a prospective distinct off clock $t$, let $h$ be its
unknown height and write $Jf(t)=\int_0^t f(x)\,dx$.
The scalar $P_4$ action at this row is

$$
                 Jf(t)+h\big(a[x^3]f+K_4(t)[x^4]f\big).
$$

For the shared donor use $P=x(x-r)(x-s)(x-t)$, which
vanishes on every other available physical input. The
literal shared tap condition is $U=Vh$, with

$$
 U=-t^3(147t^2-140t+30)/2940,\qquad
 V=-(7t+12)/1008420.
$$

There is no scalar polar: the original $U,V$ are coprime.
For the actual first marked input, let $G$ interpolate
the four prior values $(0,0,1,-27/5)$ on $(0,q,r,s)$,
and put $C=x(x-q)(x-r)(x-s)$.
On the five actual inputs (including the new self) its
representation is $G+(h-G(t))C/C(t)$. The desired true
read is $hR_0(t)$. Multiplying out by the earned $C(t)$
and substituting the scalar height gives exactly

$$
 -\frac{12(t-1)(7t-6)^2(7t-3)^2(7t-1)^2t^4}
         {5(7t+12)^2}=0 .
$$

Thus the regular distinctly placed third off row must
have $t=u=6/7$ and $h_u=216$. The source verifies the
actual shared and first marked reads on the literal
$P_4$ row with those data. The large signed ratio is
real and guarded, not a zero-mass stage.

## Real scalar attachment with the altered old contact

Choose the second increasing root of the original
shifted $J_6^{(1,1)}$ and scale by its complement.
Choose the real old normalized row-eleven contact
in $(.74,.75)$ by the same original undivided primitive
equation; its divisor and separations are guarded.
Let $B_4$ be the reflected hull of the first four
measured old labels. Combine the still free fifth
old measured label $v$ and the three remaining proper
off labels into one monic quartic $R_4$. In the measure
$X B_4(X)R_4(X)\,dX$ put

$$
 \Lambda_i=\int_0^1 X B_4(X)R_4(X)
                      \prod_{j\in\{r,s,u\}\setminus\{i\}}(X-j)\,dX .
$$

The four affine scalar equations for $R_4$ are the
two hull identities
$\int_0^1 X^{1+k} B_4 R_4(X-r)(X-s)(X-u)=0$ for $k=0,1$,
and the two original height ratios,
$h_i\,r\Lambda_i=i\Lambda_r$ for $i=s,u$.
Indeed the true cardinal masses make $h_i/h_r$
equal to $i\Lambda_r/(r\Lambda_i)$.
All resulting proper masses and denominators are live.
The four coefficient equations have a strict pivot
and four separated simple real roots, one per bracket
shown in the replay. Choose the second root
$v\approx .613247$ as the actual fifth old label.
The physical twelfth old row is in the real square
$P_6+F_7$ on all its available physical donors.
It kills $F_6$, integrates $P_6$ and pays the prescribed
original $A_o\mathbf d=S(v)$ with live degree-seven decoder.
The preceding four measured old rows are unchanged.

The scalar hull now pays degree thirteen on twelve
distinct labels, and weight at $q$ is split between the
two genuinely different physical rows. With these real
weights the first five reverse rows reproduce their
original $P_2$, $P_3$, $P_4$, shared and marked actions.
The actual old profile replay covers 200 original trees.
No remaining reverse rows, higher weighted tests, or
ordinary order are claimed.

## Replay

Requires Python, SymPy, python-flint, and the pinned
proper-overlap predecessor and its upstream old banks.

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py | diff -u expected.txt -
```
