# Why the regular eleven-row raw tail cannot save a fourth forward-opening row

A natural **real 14-stage construction** is to keep the eleven-row raw split-host tail of the [15-stage ERK10 family](../erk10-fifteen-split-fixed-q-spectrum/README.md), and replace its four *retained* old stages by only three (four stages **including** the host). The following obstruction applies to arbitrary lower-triangular taps from the raw tail to those three retained donors, not just a fixed polynomial decoder. It holds in characteristic zero (therefore over the reals). It does **not** exclude a different 14-stage tableau, releasing a low stage condition, or changing the raw reverse/host gates.

**Hypotheses.** Keep the regular eleven-stage raw matrix `B`, raw output vector `w` and terminal defect direction `eta` of the fixed-q, ordinary-pair construction, with its usual guards. In forward chronology the first two raw clocks are distinct, nonzero `r,v`; reverse-clock labels are `0,a,b,c,c,d,e,f,g,h,R`, supplemented by the scored external old origin at reverse label 1. Suppose all raw stages are point-exact through grade three (profiles of trees of size ≤4), as in the original intended splice. Only the old origin may have a retained output coefficient. No conditions other than explicit chronology are put on the three retained rows or their contacts to the raw rows.

## The five-letter observer space cannot drop rank

In reverse-clock coordinates `Y` put

```
D5 = w·P_≤5(Y) + u·P_≤3(Y).
```

These are actual paid observers through five letters: `wY^j` comes from clock marks, and the true reverse action on `wY` has residual `u` after subtracting `wY²/2`. Multiplying by up to three further marks gives the second summand. Their eleven-coordinate rank is **exactly 10** on the regular chart.

To prove this, suppose `wP+uQ=0` coordinatewise with `deg P≤5, deg Q≤3`. At reverse origin `w0≠0,u0=0`, so `P(0)=0`. Independence of the two physical rows `(w,u)` at the repeated `c` gives `P(c)=Q(c)=0`. Pair with `(1−Y)Y^j` for j=0,1,2,3. The omitted external site at `Y=1` contributes zero, and actual scalar quadrature is exact through degree nine. The pooled barycentric direction `u` annihilates polynomials through degree seven (including after the pair split). Thus `I((1−Y)Y^j P(Y))=0` for j=0,…,3. It follows that `P/Y` is a scalar multiple of the shifted Jacobi quartic

```
L4(Y)=1−14Y+56Y²−84Y³+42Y⁴,
```

by the nonsingular cubic moment Gram matrix with weight `Y(1−Y)`. Yet `c L4(c)≠0` is an actual paid head guard. Hence `P=0`, and then `Q=0` because `u` is nonzero at four distinct ordinary sites. The physical host `eta≠0` lies in the annihilator by the original nonlinear host pairings. Therefore `Ann(D5)=span(eta)`. In particular, forcing `U_eta(0)=0` in the reciprocal polynomial formula to create a fifth-letter relation does not give another regular real component: some guard must fail.

## Three retained stages force another independent direction

Write their forward clocks `0,e,s` and `a32=k`. The first raw row at the nonzero host `r` is order-three stage exact. Its only three-edge chain is through the retained path 1→2→3→host, so `e·k·A_host,3=r³/6≠0`. Let `d=Ac−c²/2` on the full physical stages. Both `d` and `Ad` are genuine pure vectors, of grades two and three. They vanish on all raw stages by the stipulated stage exactness. On the three retained coordinates,

```
d_ret  = (0,−e²/2,ke−s²/2),
(Ad)_ret = (0,0,−ke²/2).
```

Thus the two span the full plane with old-origin coordinate zero. For any pure vector of grade ≤4, subtract a linear combination of them to kill all retained coordinates without altering its raw projection. At order ten such a raw-supported pure vector is annihilated by every actual reverse context of length ≤5: total grade ≤9. Starting from a vector with zero old coordinates, every forward primitive and mark stays supported on the raw block, so these are exactly raw word pairings. It follows that **every raw projection of a pure grade ≤4 vector belongs to `span(eta)`**.

Let `L` be the full raw-to-retained contact matrix (in forward application). In particular `L d_ret=(Ad)_raw=0`, and `L(Ad)_ret=(A²d)_raw∈span(eta)`. Their retained span contains `c_ret`; hence `L c_ret∈span(eta)`. Raw grade-two purity now forces

```
T(X)=B x_raw−x_raw²/2=−L c_ret ∈ span(eta).
```

This is impossible at the very first two raw rows. By the [fixed-q gates](../erk10-fifteen-split-fixed-q-spectrum/README.md#recover-the-fixed-old-opening-and-all-physical-high-taps), `T(F2)=0` for `F2=X(X−2r/3)` and the actual defect ratio is `eta_v=J_v P/J_r P` for `P=X(X−r)(X−t0)`, with `eta_r=1`, `J_rP≠0`. Set `z=v/r`, `h=t0/r`. The first row gives `T(X)_r=−r²/2`; the second row has `B_vr=J_v F2/F2(r)` and hence proportionality would require `eta_v=z²(3−2z)`. In fact

```
(2h−1)·[J_vP/J_rP−z²(3−2z)] = 3z²(z−1)² ≠ 0.
```

The actual clocks and integral guard give every indicated nonzero factor. This proves the conditional obstruction. The [short exact replay](check.py) verifies the moment matrix, quartic and cleared two-row identity. The [portable Lean scalar certificate](../../lean/RKCert/ReviewedNative/ERK10RawCompressionScalars.lean) checks the scaled Gram determinant, the four Jacobi moments and the fraction-free two-row identity on 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1. The actual observer and support argument remains mathematical; this is not an unrestricted 14-stage nonexistence proof.
