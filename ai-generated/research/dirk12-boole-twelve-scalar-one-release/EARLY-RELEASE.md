# A clock released among the first three rows: rational 17, but not factorial-only

Continue the [one-clock release family](README.md): keep the five fixed sites $0,1,1/3,1/2,2/3$, omit two of the other eight original scalar sites, add one rational ordinary clock $t$, and keep all scalar scores nonzero. Here $t$ is one of the **first three nonterminal reverse rows**. The reverse readout and the three last reverse copy positions are as before.

This variation yields the [literal rational 17-stage construction](../dirk12-seventeen-rational-boole/README.md). It cannot yield a single tableau over $\mathbb Z[1/12!]$, even at unbounded rational height. Together with the separate fixed-first-three result, the obstruction covers every position for the released clock in this architecture. It does not cover other meshes, a different reverse readout, or a zero scalar score.

## Completion of the exact early-clock census

For the eleven retained sites $U$, write $P_U$ for the nodal polynomial, and $I$ for integration from zero to one. The weight of the released clock satisfies $w_t P_U(t)=I(P_U)$. In the same cubic-cofactor notation as the [fixed-prefix argument](README.md), the released-clock ratio itself satisfies

$$
 \frac{w_t}{g(t)}=\frac{I(P_U)}{t-1}.
$$

For a fixed clock the ratio is affine in $t$, as before. Thus in each possible literal first-three chronology, the first two exact reads determine the two cofactor parameters as rational functions of $t$. If the second row is nontrapezoidal and one of the first two clocks is the moving clock, the two allowed geometry relations already fix $t$; neither option is omitted. Otherwise the required $\mathbf G$ equation on the third row gives a single rational function of $t$ that must vanish. This is obtained by interpolating the values $G_i/(w_i y_i)$ on the first three nonzero reverse ordinates and using the literal three power reads. All its actual denominators are nonzero by the distinct and nonzero clock and score hypotheses.

The exact replay factors the numerator and retains all rational roots, checks the original rows, and separately retains every identically vanishing numerator. There are **2,114** distinct finite early configurations; none has all scalar scores in $\mathbb Z[1/12!]$. There are also **32** distinct free families. The latter cannot be rejected by a bound on the height of a search.

## A complete paid-ring test of the free clock families

For each free family, the eleven fixed clocks remain distinct modulo 13 and $I(P_U)\ne0$ in that field. If the literal tableau has only factorial-supported denominators, the moving clock and its score are 13-integral. The equality $w_t P_U(t)=I(P_U)$ then rules out every collision with a fixed clock modulo 13, without assuming that an arbitrary score is a unit. Exactly two possible residues for $t$ remain per family.

At each of the 64 residues, the replay solves the actual five low read equations on each unmerged reverse row, keeping all coefficient ranks and all residue score zeros. It then checks both top pairings for the three copy-band polynomials on the affine product of those row solution spaces. Only unmerged prefix rows enter these checks: their causal taps survive unchanged in the folded tableau, and the copy rows have zero values in the top tests. Consequently no payment or rank condition on already eliminated copy-row entries is used. No residue allows a solution over $\mathbb F_{13}$.

From repository root:

~~~sh
python3 -B ai-generated/research/dirk12-boole-twelve-scalar-one-release/early_release.py \
    ai-generated/research/dirk12-eighteen-factorial-boole/paid19-reverse-fit.json /tmp/boole-free.json
python3 -B ai-generated/research/dirk12-boole-twelve-scalar-one-release/free_release_mod13.py \
    /tmp/boole-free.json ai-generated/research/dirk12-eighteen-factorial-boole/paid19-reverse-fit.json
~~~

The first replay uses exact SymPy rational-function factorization; the second uses only the Python standard library. An optional third argument to the first command writes its finite rational candidate list as well.
