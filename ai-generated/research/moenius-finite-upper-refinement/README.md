# A finite upper constant 2 for the ERK stage problem

**Status.** Written proof relying on the local-block and endpoint-correction
lemmas of Marlon Moenius, *Explicit Runge–Kutta methods of order p need
Θ(p³⁄²) stages*, December 2026, Section 5. The finite arithmetic is
independently reproduced by check.py. This is not a Lean formalization
of those construction lemmas.

For every positive integer p, a rational explicit order-p method exists
with at most 2 p^(3/2) stages. The sharper asymptotic upper coefficient
4/3 in Moenius's paper is unchanged by this argument.

## Reduced polynomial degree

In a dense lift from order k to n=k+R, the predictor and exact solution
are graded: the coefficient of h^i is a polynomial of degree at most i.
Therefore the correction W is graded as well. For M=h Df(Y), the
coefficient of MW at h^i has degree at most i−1. In particular the
desired part of MW, through grade n, has degree below n. Use the local
word circuit on polynomials modulo t^n (rather than t^(n+R)),
with f=JF reduced in that quotient. The formal integral operator
preserves the ideal (t^n), so the reduction of f has no effect on the
desired truncated MW. The circuit calculates this product through its
required h-order; no term of degree ≥n is needed. Restore the entire
f in W=f+J(MW). The same grading argument applies to the linear
propagator lifts used in the endpoint adjoint correction. This is
the only degree-budget change.

A lift costs n forcing calls plus one stage per action in the local
circuit, as in Moenius's sharp construction. For R=1 no action is
needed. For R≥2 choose the single local word circuit with

    N=n, w=R−1, a=ceil(sqrt(k))+1   (k is a perfect square here).

It realizes words through length R−2, exactly the required length.
The explicit action count from Moenius's local-block lemma is

    m=floor((N−1+w)/a),
    c(N,w,a)=aw+w(w−1)/2
              +(2a+w−1)floor(m/2)+a(m mod 2).

For a square-to-square lift k=j², n=(j+1)², we have w=2j,
a=j+1 and m≤j+2. By bounding the paired-digit term by
(2a+w−1)m/2, its total cost (including n forcing calls) is at most

    7j² + (15/2)j + 2.

The same bound holds if the lift is shortened to stop before the
next square: all terms of the cost are nondecreasing in n and w for
fixed a. Every square-to-square lift also satisfies R≤k+2, since 2j+1≤j²+2; this is precisely sufficient for the nonlinear Taylor remainder to start at h^(n+1). The first order costs one stage. Summing the stated bound
from j=1 to m−1 gives

    F(m)=(7/3)m³+(1/4)m²−(7/12)m−1, m≥1.

Thus either the dense predictor or linear propagator of order n costs
at most F(ceil(sqrt(n))). The latter costs zero at n=0.

## Endpoint correction and exact count

For p≥2 apply Moenius's endpoint-correction lemma to the dense
predictor of order floor(p/2) and linear adjoint of order
p−floor(p/2)−1, adding p forcing calls. In particular for p≥800
write t=sqrt(p/2)≥20 and m=ceil(t)≤21t/20. The count satisfies

    p+2F(m)
      ≤ [(14/3)(21/20)^3 + (2+(1/2)(21/20)^2)/20] t³
      = (88477/16000) t³
      < 4 sqrt(2) t³
      = 2p^(3/2).

The strict inequality is a rational integer comparison after squaring.
For p<800 the exact count uses the shortened last lift. The
independent Euler extrapolation bound 1+p(p−1)/2 is also available
(shared initial stage). The minimum of these two counts satisfies
count²≤4p³ for every positive p<800, by the finite integer check.
At p=1 Euler uses one stage.

All sites can be chosen rational and all construction operations are
fixed scalar linear operations. The endpoint construction therefore
has rational coefficients, not merely real coefficients.

## A stronger finite constant: 5/3

Use the same degree reduction N=n, but permit two joined local blocks.
If their widths are w1,w2, they realize words through length
(w1−1)+(w2−1)+1=w1+w2−1. The pair therefore gives a lift of width
R when w1+w2=R−1. Sites of different blocks are chosen disjoint.

For the infinite part of the estimate, lift from k=3j² to n=3(j+1)²
for integers j≥3. Take two equal widths w=3j+1 and a=j+1. Then
R=6j+3≤k+2 and each block has
m=floor((N−1+w)/a)≤3j+5. Its cost is at most

    (j+1)(3j+1)+(3j+1)3j/2+(5j+2)(3j+5)/2
      =15j²+21j+6.

Adding the n forcing calls gives 33j²+48j+15. A partial final
lift costs no more than the full lift, by taking the full construction
and truncating the dense output to the requested order if necessary.
Starting with the exact constructive count D(27)=296, the cumulative
bound at 3m² is

    U(m)=11m³+(15/2)m²−(7/2)m−9, m≥3,

because U(3)=345≥296 and U(j+1)−U(j) is exactly the cost above.

For p≥9600 put t=sqrt(p/6)≥40 and m=ceil(t)≤41t/40. Both half-order
programs are bounded by U(m). The endpoint construction therefore
gives

    p+2U(m) ≤ [22(41/40)^3+(6+15(41/40)^2)/40]t³
            = (1551077/64000)t³
            < 10sqrt(6)t³ = (5/3)p^(3/2).

For smaller p the finite recurrence chooses valid previous orders and
one or two local blocks. For a lift k→n, w=n−k−1 and
a=max(1,floor(sqrt(floor(n/2)))). Its cost is

    n + min(c(n,w,a), c(n,floor(w/2),a)+c(n,ceil(w/2),a)),

with c(n,0,a)=0. For n≤256, take the minimum over all
max(1,floor((n−1)/2))≤k<n. For n>256 take k=3 floor(sqrt(floor((n−1)/3)))².
Every selected lift satisfies n≤2k+2. The exact script checks
9[p+D(floor(p/2))+D(p−floor(p/2)−1)]²≤25p³ for 2≤p<9600.
The worst ratio in this finite range occurs at p=605, with count
24425 and ratio approximately 1.64135. This proves the uniform
finite bound a(p)≤(5/3)p^(3/2) for every p≥1.

There is no claim that the resulting finite bound is attained, or that
this changes Moenius's better asymptotic coefficient 4/3.
