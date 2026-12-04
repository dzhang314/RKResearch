# Four marked rough sites before the first measured site

This is an exact classification on a **specific regular seven-row prefix**, and a construction of a real scalar quadrature compatible with one such prefix. It is not a complete tableau and gives no new bound on the minimum number of DIRK stages.

Normalize the first rough clock to 1. The seven clocks in order are $0,r,1,x,y,z,e$. The stage at $r$ is the two-point trapezoidal row; the four stages at $1,x,y,z$ are rough and the stage at $e$ is measured. Write $\mathbf h=A\mathbf c^2-\mathbf c^3/3$ and $\mathbf f=A\mathbf h$, with powers entrywise. Require $A\mathbf 1=\mathbf c$, $A\mathbf c=\mathbf c^2/2$, $\mathbf h$ supported on the hidden stage $r$, and, on the four rough coordinates,
$$
 (A\mathbf c^3-\mathbf c^4/4)_i=k f_i,\quad (A\mathbf c^4-\mathbf c^5/5)_i=f_i B(c_i),\quad (A\mathbf f)_i=f_i L(c_i).
$$
for a constant $k$ and affine polynomials $B,L$. The clean stage must integrate monomials of degrees zero through five exactly, and its row must annihilate $h,f,cf$. Restrict to nonzero distinct clock inputs including the measured endpoint, nonzero rough marks, nonzero interpolation pivots and denominators in the program, and nonzero measured-row quadrature coefficient at the fourth rough $z$. The classification does not treat singular failures of these hypotheses.

**Shape theorem.** The normalized third rough clock is $y=-x(x+1)/(x^2-4x+1)$. The fourth rough clock $z$ is rational in $x,e$, and the measured row has **zero diagonal**. The normalized marks $f_i/f(1)$ do not depend on the hidden clock $r$: moving it only rescales them. Outside the indicated exceptional denominators the remaining clean shape equation is the single quartic in $e$ computed in `sevengatesfinal.py`.

Here is the elimination. The first two rough rows determine $k,B,L$. With $H(X)=X(X-1)(X-x)(X-y)$, taking the moment of $H$ determines
$$
 f_y = \frac{\int_0^y H(X)\,dX}{H(r)/h_r - B(y) + (1+x+y)k}.
$$
Interpolate the available mark $f$ on $0,r,1,x,y$ and apply the prescribed moments of degrees 0 through 4. The numerator of the requirement $Af(y)=f_yL(y)$ is, up to a nonzero rational constant,
$$
 r^2 y^3(y-1)(x-y)\big((x^2-4x+1)y+x^2+x\big)^2.
$$
For the sixth row, interpolate $f$ on $0,1,x,y,z$ and restore its exceptional value at $r$ using the known tap $f_z/h_r$. Its last constraint is a quadratic in the normalized fourth mark $F=f_z/f(1)$. The two measured-row constraints first determine $F$ from the clean quadrature weights, then determine $z$ from a linear polynomial over the field of rational functions in $x,e$. Substitute this $z$ in the sixth row's quadratic. Its numerator factors into the four aliases $z=0,1,x,y$, a zero-endpoint factor, and **the clean-row diagonal numerator squared**. Each step and all cancellations are verified as identities of multivariate rational functions over the rationals; no floating fitting or generic-rank inference is used. In particular, the apparent numerical freedom from two nearly singular directions is not evidence of two scalar shape parameters.

**Independent real scalar geometry.** Take $r=2/3$, normalize the measured clock to $s$, and impose a monic quartic $P$ whose four actual rough values are proportional to the four actual marks. Require the monic nine-node polynomial
$$
 X(X-1)(X-s)(X-n)(X-m)P(X)
$$
to be orthogonal to degrees 0 through 4 on $[0,1]$. The clean quartic and these five equations admit a regular real solution, with $s=1.72820192983$, $n=0.0763453132227$, $m=0.242189130080$. All four virtual roots are real and disjoint from the physical rough and five scalar sites. The nine-node interpolatory quadrature is consequently exact through degree 13 (one weight is negative; the real DIRK problem imposes no positivity). This is a different scalar geometry, not a continuous motion of the scalar nodes by the hidden clock.

`sevencert.py` proves existence by a six-variable contraction on a box of radius $10^{-130}$; the derivative is obtained by differentiating the exact rational formulas, and the Krawczyk row-sum bound plus center displacement is strictly less than the box radius. The nonzero Jacobian gives an isolated solution for these shape and quadrature constraints. It also computes all 85 original rooted-tree weight vectors through size seven. To see why the tested identities are exact, through size three the profiles are scalar, through size four their residual is in the hidden line, through five it is in the hidden line plus $f$, and through six in the hidden line plus $f,cf$ by the three defining row requirements and entrywise multiplication. At size seven every residual still vanishes at the initial and measured stages: the clean row integrates through degree five and annihilates $h,f,cf$. Its four rough values can be interpolated by a cubic times $f_i/(c_i+2)$ in normalized inlet clocks. The script confirms the uncompressed original vectors satisfy each successive model and that the needed minors do not meet zero.

Replay with Python 3 and python-flint 0.9.0: `python -B sevengatesfinal.py` and `python -B sevencert.py`; compare with the two text transcripts. There is no downstream eight-row or twenty-row completion in this packet.
