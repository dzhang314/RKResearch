# The fixed \(H\) pole stabilizer reaches every residual triple

**Exact statement.** In the fixed six-root field of \(H=(L_6+L_7)/x\), the stabilizer of any actual root \(\rho\) is transitive on unordered three-subsets of the other five roots. At a chosen place above seven the six ratios of the \(H\) roots to \(\rho\) have distinct residues \(\mathbb F_7^\times\), by the [fixed root lift](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-three-clean-weighted-origin-H-prefix-cuts/README.md#3-fixed-h-splitting-and-the-two-by-hand-residue-obstructions). Under pullback places that keep this actual pole fixed, every one of the ten unordered triples of the other residues is attained by the same actual complementary triple. Thus a necessary field-valued residue condition proved at every extending place, for the same actual algebraic parameters, contradicts existence if it excludes even one of those ten triples. This supplies only role transport, not any new DIRK exclusion by itself.

## A local subgroup of order at least twenty

Write \(H=a_6 L G\) over \(\mathbb Z_5\), with \(a_6=3432\) a unit, and \(L,G\) monic linear and quintic factors. They exist by Hensel since the monic reduction is \((x+1)(x+2)^5\). The modulus-25 descending coefficients of \(H\) are \(7,12,10,0,20,14,14\). The [earlier five-cycle proof](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-three-clean-weighted-origin-H-fourth-complete/README.md#2-a-five-cycle-fixing-the-actual-pole) used \(H(3)\equiv15\pmod{25}\); differentiating these same coefficients gives
\[
 H'(3)\equiv 6\cdot7\cdot18+5\cdot12\cdot6+4\cdot10\cdot2
                 +2\cdot20\cdot3+14\equiv5\pmod{25}.
\]
Here the powers \(3^5,3^4,3^3\) have residues \(18,6,2\) respectively. Since \(L(3)\equiv4\pmod5\), for \(f(Y)=G(3+Y)\) one has constant of order one and derivative
\[
 a_6 L(3) f'(0)=H'(3)-H(3)/L(3)\equiv5-10=20\pmod{25}.
\]
Thus \(f\) is monic Eisenstein of degree five, with linear coefficient also of order one.

Use \(v_5(5)=1\). Each root \(\pi_5\) of \(f\) has \(v_5(\pi_5)=1/5\): all roots are integral and reduce to zero, so in the root equation only the leader and constant can tie at the smallest order. At such a root the constant coefficient of
\[
                              f(\pi_5+Y)/Y
\]
is \(f'(\pi_5)\) of order exactly one. Its leading linear derivative term is \(f'(0)\) of order one, all other derivatives of the nonleading coefficients carry a positive power of \(\pi_5\), and the monic quintic contributes \(5\pi_5^4\), of larger order. The quotient is an actual monic quartic because \(f(\pi_5)=0\). All its other nonleading coefficients have order at least one: for the monic term the intermediate binomial coefficients of \((\pi_5+Y)^5\) are divisible by 5, and all the lower coefficients of \(f\) are divisible by 5. Consequently every nonzero difference \(Y\) from \(\pi_5\) to another quintic root has order \(1/4\). Explicitly, such a root is integral and reduces to zero; below order \(1/4\) its monic term is uniquely lowest, and above order \(1/4\) its constant term is uniquely lowest. This is a unique-lowest-term argument for each root difference, not an assumption about which differences realize the slope.

The local splitting field contains both \(\pi_5\) and a nonzero difference of order \(1/4\), so its value group \((1/e)\mathbb Z\) has \(20\mid e\). The degree of this finite local Galois extension is \(ef\) with \(f\) its residue degree. Hence its decomposition group, embedded in the global \(H\) splitting-field group, has order at least twenty and fixes the simple linear root. The action on the remaining five roots is faithful because all six roots generate the splitting field. By irreducibility of the quintic (or just by Cauchy's theorem and this embedding) it contains a five-cycle.

A five-cycle has two orbits on unordered pairs of its five vertices: the five edges of the cycle and the five nonedges. If a group containing this cycle is not transitive on pairs, it preserves the pentagon graph of the first orbit. That graph has automorphism group of order ten, since an automorphism is determined by the image of one vertex and the choice of the image of an adjacent vertex. A group of order at least twenty cannot preserve it. Thus this local subgroup is transitive on unordered pairs and therefore on the complementary three-subsets of those five roots. The global irreducibility of \(H\) by the seven-Eisenstein criterion gives transitivity on the six roots, so conjugate the local subgroup to fix the **actual** pole \(\rho\).

## Fixed coefficients and pullback places

Let \(K\) be the fixed splitting field of \(H\), and fix one place \(v_7\) on \(K\) above seven. For each automorphism \(\sigma\) in this conjugate subgroup, pull the place back as \(x\mapsto v_7(\sigma x)\) on \(K\). As \(\sigma(\rho)=\rho\), the reductions of the actual ratios at the pulled-back place identify with those of \(\sigma(y)/\rho\) at the original place. The distinct root reductions and the triple transitivity just proved give all ten roles. Extend the chosen pullback place to the field of the actual parameters when needed; in the fixed \(H\) first-three applications that field is finite algebraic over \(K\). This changes only the place, not the actual real coefficient, physical index, or stage order. No new arithmetic replay or other field family is asserted.
