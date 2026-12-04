# In the real maximal-midpoint 26-stage chart, the zero-pool seed range has only eight or nine labels

Consider a real strictly explicit 26-stage tableau of ordinary rooted order sixteen with \(f_8=11\). Use the notation of the [saturated-midpoint theorem](../erk16-width26-saturated-midpoint-eight-labels/README.md): zero first reverse seed, \(L_6=E_8^\perp=D_6\) with \(D_j=\mathbf d\mathbb R[Y]_{\le j-1}(\mathbf y)\), at least eight numerical quadratic-seed labels, and a live original terminal at clock one. If \(n\le14\), then
\[
             n=8\ \text{with }m=16,17,18,\qquad
             \text{or}\qquad n=9\ \text{with }m=18,19,
\]
where \(m\) counts actual nonzero quadratic seed sites. In the last case \(n=9,m=19\), the only pure ranks \((f_5,f_6,f_7)\) are \((5,6,9)\) or \((5,7,9)\), and the sole live offseed site is the original terminal. There is no bound on \(m\) here for \(n\ge15\).

## 1. Nine coarse living sources and the fifth-grade rank

For \(n\le14\), every signed \(\mathbf d\)-pool within a physical seed fibre vanishes by the paid scalar moments and Lagrange interpolation through degree thirteen. Thus \(m\ge2n\). Let \(k=26-m\) count all offseed physical sites, \(z\) their individually silent count, and \(h=k-z\) their individually live count. Let \(r\) be the number of seed fibres with nonzero ordinary pooled \(\mathbf b\)-weight. These \(r\) whole seed fibres and the \(h\) individual live offseed rows supply all ordinary scalar quadrature.

There must be at least eight distinct nonzero ordinary numerical weight pools, by the positive integral of the square of a hull of at most seven clocks. In fact \(h+r\ge9\): if \(h+r=8\), all eight sources would have to occupy distinct nonzero ordinary pools, so one of those pools would be the live literal terminal at numerical clock one. The polynomial \((1-X)\) times the square of the hull of the other seven clocks has degree fifteen, zero quadrature and strictly positive integral on \([0,1]\), a contradiction. This reasoning also covers sources sharing a label or having canceling weights, which would have reduced the number of nonzero pools below eight.

For \(\mathbf f\in F_5\), its original \(\mathbf d\odot\mathbf f\)-row is in \(E_8^\perp=D_6\) by the true budget \(5+8+3=16\). Thus its restriction to actual seed sites is the uniform evaluation of a polynomial of degree at most five. Also \(\mathbf b\odot\mathbf f\in D_6\); pairing this row with each individual seed-fibre indicator shows the uniform trace vanishes on every one of the \(r\) living seed fibres, since their ordinary pooled weights are nonzero and the \(\mathbf d\)-pools vanish. At every individually live offseed site every \(F_7\) column vanishes by its literal axis in \(E_8\) and the grade-seven product. Therefore
\[
                       5\le f_5\le z+\max(0,6-r).
\]
If \(r\le6\), this implies \(5\le z+6-r\le k-3\), using \(h+r\ge9\), and hence \(m\le18\). If \(r\ge6\), it implies \(z\ge5\) and therefore \(k\ge6\), since \(h\ge1\) by the terminal.

## 2. Six offseed sites are impossible

If \(k=6\), necessarily \(z=5,\ h=1,\ r\ge8\). The entire actual \(F_5\) is supported on the five offseed silent physical axes, so it is their span and is invariant. Its outgoing paid gain forces \(f_6\ge8\) and then pure growth gives \(f_7\ge9\). But the actual row \(\mathbf d\odot\mathbf f\) for \(\mathbf f\in F_6\) annihilates \(E_7\) and is terminal-zero (budget \(6+7+3=16\), and \(d_t=0\)). The terminal-zero part of \(E_7^\perp\) has dimension at most \(17-f_7\le8\) and contains the seven-dimensional \(D_7\). When projecting those rows to physical seed sites and dividing by the individual nonzero \(d_i\), \(D_7\) contributes the full uniform polynomial trace through degree six.

Every original \(F_6\) trace in this at-most-eight-dimensional seed space satisfies the \(r\) ordinary pooled \(\mathbf b\)-linear tests, since its actual \(\mathbf b\)-weighted row belongs to \(D_6\) and the \(\mathbf d\)-pools vanish on every fibre. On the \(D_7/d\) uniform degree-six trace those tests have rank exactly seven because \(r\ge8\). Thus the actual seed trace of \(F_6\) has rank at most one and its offseed kernel dimension at most five. This gives \(f_6\le6\), a contradiction. In particular \(m\le19\) in the whole zero-pool chart, and \(n\le9\).

## 3. At nineteen physical seed sites, only the ninth label count is possible

At \(m=19,\ k=7\), Section 1 implies \(r\ge7,\ z\ge5\) and \(z=5\) or \(6\). If \(z=5\) then again \(F_5\) is the invariant five-axis space; the same argument, with \(r\ge7\) sufficient for the test rank seven, gives a contradiction. Thus \(z=6,h=1,r\ge8\). The six silent offseed axes span a clock-invariant subspace \(G\). We have \(F_5\subseteq G\). If \(F_5\) were itself invariant, then \(f_6\ge f_5+3\ge8,\ f_7\ge9\), while the same fit bound yields \(f_6\le6+1=7\). Thus \(F_5\) is not invariant. It has rank five and \(F_5+C F_5=G\subset F_6\). In particular the actual literal origin cannot be one of the six silent offseed coordinates, since all pure vectors vanish there.

The invariant outgoing gain at grade six gives \(f_7\ge9\), which is impossible at \(n=8\) by the [sharp eight-label ranks](../erk16-width26-saturated-midpoint-eight-labels/README.md#3-first-permitted-count-eight-labels-and-exact-ranks). Hence \(n=9\). Also \(f_6\le7\) from the trace argument, and \(f_7\le10\) from strict pure growth and \(f_8=11\).

The value \(f_7=10\) would make the full terminal-zero \(E_7^\perp\) equal the rank-seven \(D_7\); it would contain \(ND_6\) and \(\mathbf r_7\). Apply the same arbitrary-target four-dimensional reverse Hermite gain to \(U=D_9\). All primitive credits through degree seven then belong to \(D_9\), and \(ND_6\subseteq D_9\), so \(D_9+ND_9\) can add at most the three dimensions from \(D_9/D_6\). This contradicts the required gain four. Therefore \(f_7=9\). The only remaining ranks are \((5,6,9),(5,7,9)\).

The argument also shows \(L_7\ne D_7\) in this chart, independently of any inference from the value of \(f_7\). Since \(f_7=9\), \(L_7\) is exactly the terminal-zero \(E_7^\perp\) of rank eight. Its sole direction modulo \(D_7\) is genuinely outside \(D_9\), and the three further transpose marks spanning \(ND_9\) modulo \(ND_6\) are independent modulo \(D_9+L_7\): the Hermite gain is four, and the formula \(L_7=D_7+ND_6+\mathbb R\mathbf r_7\) shows that no more than one of the four can come from that direction. This isolates the last case with one triple and eight physical seed pairs.

## 4. A grade-six seed trace here must have diffuse nonzero signed pools

In the subcase \(f_6=7\), \(F_6\supset G\) has a nonzero actual seed restriction. For its generator \(\mathbf w\), the row \(\mathbf d\odot\mathbf w\) cannot be in \(D_7\): a uniform polynomial through degree six would vanish at the \(r\ge8\) living seed labels, as before. Thus it realizes the actual extra \(L_7/D_7\) direction, which is seed-supported in this subcase.

If all its signed pools were zero, \(\mathbf w\) would be constant on each opposite signed seed pair. Then \(\mathbf d\) paired with the true grade-twelve product \(\mathbf w^{\odot2}\) would impose zero quadratic pairing also on the lone triple: every pair's contribution is zero and \(12+3\le16\). On that triple the three nonzero signed \(d_i\) sum to zero, and the weighted linear pairing of \(\mathbf w\) also vanishes by the pool assumption. The restriction of the nondegenerate diagonal form \(\sum d_i u_i v_i\) to the hyperplane orthogonal to the constant has radical exactly the constant line. The one-dimensional quotient has a nondegenerate quadratic form. Hence \(\mathbf w\) is constant on the triple too. This would put \(\mathbf d\odot\mathbf w\) in the entire uniform signed span \(D_9\), contradicting its nonzero \(L_7/D_7\) class outside \(D_9\). Thus the signed pool vector is nonzero. Since it has moments through seven on nine distinct labels, it is a nonzero barycentric vector and every one of its nine pools is nonzero.

These are original physical statements. They do not exclude the remaining \(n=8,9\) tableaux or the nonzero-pool high-label range.
