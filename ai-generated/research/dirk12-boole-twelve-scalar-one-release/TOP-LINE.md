# The fixed-first-three one-clock release also fails over the rationals

The [first-tap proof](README.md) finds exactly 5,412 rational scalar configurations and first-three-body choices. It uses twelve scalar sites, retains 0, 1 and the three Boole copies, releases one ordinary clock, and asks that the first three nonterminal reverse rows stay at fixed clocks. All scalar scores are nonzero. This follow-on keeps exactly the same family and low reverse operations. It also keeps the three copies last in reverse, as in the literal splice, and imposes the two actual size-seven top pairings. There is no solution over the rationals within this family, regardless of denominators.

## A single rank-one top response is enough

In this interface the actual size-seven residual band is

$$
 X(X-1/3)(X-1/2)(X-2/3)\,P_{\le2}.
$$

The literal constructor checks that the 48 size-seven rooted polynomial profiles span all three dimensions, not merely that they lie in this space. A necessary reverse fit must satisfy, for each member $f$ of the band,

$$
 \sum_i f(x_i)\bigl((K\mathbf W_4)_i-(\mathbf W_5)_i/5\bigr)=0,
 \qquad
 \sum_i f(x_i)\bigl(K(\mathbf x\odot\mathbf G)\bigr)_i=0 .
$$

For each early configuration, there are four further unmerged ordinary sites. Choose which appear fourth and fifth among the nonterminal reverse rows. In the displayed band, take the degree-two multiplier whose zeros are the other two ordinary clocks. Then both equations use only the first five nonterminal rows, independently of the order of the last two. The first terminal row contributes zero.

Through the fourth nonterminal row, the five low equations at each row determine the row uniquely whenever the coefficient matrix has full column rank. At the fifth nonterminal row there are six coefficients and five equations. At full row rank this leaves one scalar parameter. Therefore the two top responses as a pair must lie on a single affine line: writing $r_1,r_2$ for the two total residuals at one row solution and $s_1,s_2$ for the two corrections from a kernel vector, compatibility requires $r_1s_2-r_2s_1=0$.

## Exact rank-safe residue test

For each of the $5,412\cdot4\cdot3=64,944$ ordered choices, the replay finds a place among $1009,1013,1019,1031$ where all inputs are defined, clocks remain distinct, the early coefficient matrices have their full ranks, and the affine-line determinant is nonzero. The low row solves use unit pivots at that place, so the same particular solution and kernel vector exist over the rationals with coefficients integral there. The determinant must vanish in the rationals for a solution; its nonzero reduction contradicts this even if the unknown free parameter would have a denominator at the chosen prime. No argument from a mere reduced rank drop is used.

From repository root, generate the canonical survivor list and replay:

~~~sh
python3 -B ai-generated/research/dirk12-boole-twelve-scalar-one-release/one_release.py \
    ai-generated/research/dirk12-eighteen-factorial-boole/paid19-reverse-fit.json /tmp/boole-early.json
python3 -B ai-generated/research/dirk12-boole-twelve-scalar-one-release/check_top_line.py /tmp/boole-early.json
~~~

This is an exclusion for a fixed copy interface and a particular one-clock release family. Other twelve-site meshes, earlier release placements, and unrelated seventeen-stage tableaux are not excluded.
