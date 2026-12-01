# A real two-anchor C(2) seven-row bank with a separated proper quiet clock

This is a **partial old bank**, not a weighted Runge–Kutta method or a stage
bound. There are seven physical lower-triangular rows and no stage-merging or
diagonal conjugation. Their clocks, in physical order, are
[
0,quad a=-1,quad b=2,quad r=1/4,quad
z=4/5-sqrt2/10,quad v=4/5+sqrt2/10,quad 1 .
]
All seven are distinct. The first proper row pure through rooted size seven
is the last row; its diagonal is zero. The last row is not pure through
size eight.

For each unlabelled nonplane rooted tree (T), write (Phi_T) for its
usual stage derivative vector, with a leaf equal to ({f1}). Subtract
(c^{|T|-1}|T|/gamma(T)) to get its stage discrepancy, where the density
is (gamma(T)=|T|prod_{	au	ext{ child}}gamma(	au)). Let (F_j) be
the span of these discrepancies through size (j). For this actual bank,
(A{f1}=c), (Ac=c^2/2), and
[
egin{array}{c|ccccc}
j&3&4&5&6&7\hline
F_j&0&mathbb Rh&hP_1+mathbb R f&hP_1+fP_1&hP_1+fP_2\
dim F_j&0&1&3&4&5
end{array}
]
where (P_d) denotes coefficient polynomials of degree at most (d)
evaluated on physical clocks, (h=Ac^2-c^3/3) is live precisely on
the two anchors, and (f) is (Ah) with its two anchor components removed.
It is live precisely on (r,z,v). All statements use original rows, not
pooled surrogates. The replay computes all 85 ordinary stage profiles
for sizes one through seven and verifies the displayed spaces by exact rank.

## Coefficients, not a numerical fit

Use (J p(u)=int_0^u p(t),dt). Set
(C_3=t(t-r)(t-z)), (C_4=C_3(t-v)), and (C_5=C_4(t-1)).
In this fixture (int_0^1 C_4=int_0^1 tC_4=0). Consequently the
degree-four cardinal quadrature (w) on ((0,r,z,v,1)) is
degree-five exact and (w_1=0), where the subscript denotes the clock
label (1). Its three weights on (r,z,v) are nonzero. Set (q_r=1),
(q_0=q_1=0), and set (w_u q_u (C_4/t)'(u)) constant for
(u=r,z,v). Thus (wq=w(cq)=0).

Put (P_2=t(t-r)). Let (mathcal L_u) be a two-anchor functional
affine in (u). Choose its coefficient on (p(a)) at (r) to be
(-r^3/(6P_2(a))), its coefficient on (p(b)) at (r) to be zero,
and its first coefficient's slope to be one. Set its other slope so
[
mathcal L'(C_3)=rac{J C_3(z)/q_z-J C_3(r)}{z-r}.
]
This slope check is genuinely nonzero on (C_3); it was not dropped
as a harmless gauge. Set (h_a=a^3/6), and set (h_b) to
(-h_a) divided by the second coefficient's slope, so that evaluation
on the two cubic heights is constant:
(mathcal L_u(h)=f_r). The first anchor row is
((a/2,a/2)); the second uses the literal cardinal rule on ((0,a,b))
for (Jp(b)+h_b[t^2]p) through degree two.

For the three marked rows the taps into the anchors are (q_umathcal L_u).
For each available off-anchor clock, its row entry is the value of
(Jp(u)-q_umathcal L_u(p)) on the relevant cardinal polynomial; at
(v) add (q_v B[t^3]p), with
(B=mathcal L_r(C_3)-JC_3(r)). For clock 1 the row consists of
(w) on the off-anchor clocks and zero on the anchors. The code then
checks the original scalar moments and the two marked actions, together
with the complete rooted census. The strict next-size witness is
[
(Ac^6)_1-rac17=rac{19}{84000}
e0,
]
where the row subscript again denotes the clock label. This is the
size-eight tree whose single child is the corolla with six leaves.

## Replay

There are no repository imports, no floating arithmetic, and no prior
research packet is required. With Python 3 and SymPy from this directory,

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py | diff -u expected.txt -
```
