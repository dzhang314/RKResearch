# At most two earlier rows match the signed-zero sink; the signed cubic has no missing row

Let a strict SDIRK tableau over a characteristic-zero field have ordinary order at least nine, width at most thirteen, true active dependency depth seven, ordinary cubic pure rank two, the incoming singleton at height three, and signed first-pair parameter $\beta'=0$. Write $I=7q$ for the terminal shifted abscissa, $h=c_{\rm phys}/\gamma-1$, $l=I-h$, $N=A/\gamma-\mathrm{Id}$, $F_j=N^j\mathbf1$, $R_j=b^\mathsf T N^j$. This packet proves:

* One or two earlier stages match the sink's abscissa. They are at incoming height two, four or five, at most one per height. In particular all three cannot match.
* The signed cubic identity after removal of its $l$ factor holds at **every** stage, even at the repeated terminal abscissa, without assuming any nonsink weight nonzero.

These are actual width-thirteen chart restrictions, not an unconditional order-nine stage lower bound.

## Locate the possible matches, then exclude the triple

The [physical profile and signed-zero transport](../sdirk-nine-seven-edge-third-source-only-signed-zero-finite-pairs/README.md) and the [clean ordinary head](../sdirk-nine-seven-edge-third-zero-beta-dirty-fifth-excluded/README.md) give seven edges and height multiplicities $1,2,2,1,2,2,2,1$. The signed defect $d'=R_2^\mathsf T-L_2(l)b$ satisfies $l\,d'=0$ pointwise, and its sink coordinate is $b_{\rm sink}/2\ne0$. It annihilates the ordinary constant by order. Thus at least one earlier shift equals $I$. Neither source $0$, firsts $u,v=1\pm\sqrt2$, nor the singleton $c=3q$ equal $I$ in the original number field. The two sixths have reflected shifts $u,v\ne0$ by the literal signed first-pair calculation (both signed first heights are live); none equals the sink. Each remaining height has two distinct shifts. No inter-height distinctness is assumed. In particular the only possible earlier matches are one second, one fourth and one fifth.

To exclude all three matching, suppose they do. Label the actual second shifts $I,y$, in either chronological order. Use the [physical cardinal calibration](../sdirk-nine-seven-edge-third-source-only-second-pair-curve/README.md) and the [earlier collision veto](../sdirk-nine-seven-edge-third-signed-zero-collided-second-excluded/README.md). The five old shifts $u,v,I,y,c$ are distinct. The fifth polynomial is $S(Z)=DZ^2-YZ+\tau$, with $D\ne0$ and $D,Y$ affine in the sum of the two seconds. The true affine $B$ satisfies $S(h)R_2=B(h)R_3$ on both fourths, whose $R_3$ entries are individually nonzero. Now $S(I)=0$, so $\tau=I(Y-DI)$. The matching fourth gives $B(I)=0$. Reconstructing $D,Y,B$ over the original degree-sixteen ordered-donor field $K=\mathbb Q(q,u)$ gives $B(I)=a+s y$ with $s\ne0$. Thus the actual second mate must equal $y=-a/s\in K$ in every extension; this is not just a guess from finite-field roots.

The contradiction uses the **actual second** at $I$, not the fourth or fifth. Let $U=(Z-u)(Z-v)(Z-I)(Z-y)$, $V=(Z-u)(Z-v)(Z-y)$, $w=\mu_4(U)/\mu_7(1)$, and put $\psi(P)=\mu_2(SP)-\mu_3(BP)$. Set $\delta=S(h)R_2-B(h)R_3$. On the old rows $\delta$ has polynomial readings $\psi(P)$ through degree three and $F_3$ reading $\psi(L_3)$. Only the singleton has nonzero old $F_3$, with $wF_{3,c}=U(c)$. Since $V$ vanishes at the other three nonsingleton old shifts, the matching second's **individual** reading is
$$
 \delta_I=\frac{U(c)\psi(V)-w\psi(L_3)V(c)}{U(c)V(I)} .
$$
At $y=-a/s$ the denominator and numerator are both nonzero in $K$. But $S(I)=B(I)=0$ makes this physical $\delta_I$ zero, a contradiction. No fourth mate, signed slope, output weight or cross-height gap was divided. The finite places $(233,85,86)$ and $(1009,277,440)$ of $(p,q,u)$ give $(s,y,\mathrm{num},\mathrm{den})=(125,118,95,108)$ and $(463,566,174,684)$; the primary proof is the exact computation in $K$ itself. The ordered field represents both root assignments under its embeddings.

## Recover the equation even at the terminal clock

Write $G=F_3-L_3(h)$, $M=N^\mathsf T$, $L=L_2(l)=(l^2-2l-1)/2$. The genuine signed transport supplies scalars $\alpha,\eta$ with
$$
 bG=\alpha d'+\eta M d',\qquad
 4Md'=3R_3^\mathsf T-(l-4)R_2^\mathsf T+2lb.
$$
Here products with scalar functions of the clocks are componentwise. Multiplying the first equation by $4L$ and substituting $Lb=R_2^\mathsf T-d'$ gives, on every physical row,
$$
4G R_2-\eta\{[2l-(l-4)L]R_2+3L R_3\}
   =(4G+4\alpha L-2\eta l)d'.
$$
At the sink $Md'=0$ because it has no strict successor. Its nonzero original weight therefore gives $G_{\rm sink}=\alpha/2$, with no other weight division.

It remains to prove that the displayed right side vanishes at all $l=0$ rows. As a genuine signed pure combination of grade two, $d'$ annihilates each ordinary rooted feature through grade six, in particular $1,G,G^2$. To see the product case directly, pair the actual $R_2^\mathsf T-L_2(l)b$ against that combination. Two primitive letters or a clock polynomial of degree two attached to a grade-six rooted combination cost at most eight ordinary grades (tree order nine) on either side. Reflection and the scalar Volterra identity identify the two scalar integrals; the product $G^2$ is a rooted product of grade six, not a signed pointwise multiplication. There are at most three rows in the support of $d'$ by the preceding result, all at $l=0$. Group the three annihilating moments by the distinct values of $G$ there. The Vandermonde matrix on at most three values forces the total $d'$ of each $G$-group to vanish. Each nonempty group of nonzero entries needs at least two rows; consequently all nonzero entries have the sink value of $G$. Since $L_2(0)=-1/2$, the right side at $l=0$ is $4(G-G_{\rm sink})d'=0$. Away from that clock $d'=0$ already. Thus the equation on the left holds literally everywhere; no division by $l$ or any silently zero row has taken place.

## Replay

Use python-flint 0.9. `python3 -Bu certify.py` reconstructs the exact affine data in two independent indeterminates over $K$, then performs the actual source-number-field substitution and preserves the scalar residual. `python3 -Bu direct.py` instead integrates the Volterra primitives based at $h=-1$, solves the two raw calibration systems, and recovers all five old $\delta$ values from their individual power and $F_3$ readings. Both relative pair orderings and four split reductions are rechecked. `python3 -Bu kernel.py` regenerates four small residue arithmetic statements; `python3 -Bu stock.py LEAN EMPTY_DIR` builds and independently imports them. The structural RK and moment implications are written proofs.
