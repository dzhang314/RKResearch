# A zero-weight-safe singleton reverse head, with arbitrary repeated ordinary sites

Let an actual strict fourteen-stage order-ten tableau have the [paid original flags](../ERK10-FOURTEEN-STAGE-EQUALITY.md). Suppose the actual leading adjoint row h has one numerical clock. Its nonzero physical-13 entry has reflected clock a=1−c13≠0. In the genuine normalized linear reverse bank defined below, if at least three different nonzero reflected ordinary labels remain after its distinguished first carrier, then the first two different such labels encountered must have ratio 1:2. In particular these ordinary labels cannot all be Lobatto. The statement makes no assumptions on output signs, which ghosts are active, or how many equal ordinary sites are retained. It does not assert any full rooted order for a reversed tableau.

## Exact bank and true same-clock shear

Write M for Aᵀ in reverse physical order after arbitrary invertible diagonal scaling D; write y=1−c, ℓ=D⁻¹ b, u=D⁻¹ h/2. Initially choose D_i=b_i at every true live, and any nonzero D_i at every ghost. Hence ℓ=1 at the live stages and zero on ghosts, including any ghost at the single h-clock. The paid identities are exact through the three actual reverse flags. By the [singleton full-row rigidity theorem](../erk10-full-row-clock-rigidity/README.md#a-unique-possible-clock-eigenline), the true spaces after scaling are
```
W1=K u,  W2=span(u,Mu),  W3=span(u,Mu,yMu).
```
For k=1,2,3, M(y^k ℓ)−y^(k+1)ℓ/(k+1) lies in W_k by actual old integration by parts. The true unary maps advance W1 to W2 and W2 to W3.

At every later reverse h-active carrier i (same clock a as earlier physical13), replace the evaluation coordinate z_i by z_i−(u_i/u13) z13; identity elsewhere. This invertible lower triangular shear commutes with y, so it retains every displayed linear relation for the single transformed strict matrix. It makes u supported only at 13, while ℓ_i becomes the signed difference ℓ_i−u_i/u13. Apply a further invertible diagonal normalization to set each nonzero ordinary base to 1, retaining zero bases unchanged. This works on unscored and signed coordinates alike. It can create a nonzero ordinary base only at the same clock as 13; it introduces no new numerical label. Below variables denote the bank after both changes.

Let s be the actual surviving indicator at 13 and a its reflected clock, so u is a multiple of s. The true origin 14 and physical13 have y=0 and y=a, respectively, ℓ=1 at both. Subtract the original marked sources a^j s from y^j ℓ for j=1,2,3. These inputs vanish at both of the first two physical rows. Put R=a M s, also zero at both by strictness. The remaining strict matrix N on the tested rows after 14 and13 therefore has the exact four laws
```
N(yℓ)=y²ℓ/2−R,       N(y²ℓ)=y³ℓ/3+β R,
N(y³ℓ)=y⁴ℓ/4+α(y)R, NR=ν(y)R,
```
with β constant and α,ν affine. These equations use the genuine W_k spaces; in the last line M R belongs to W3. Neither lost output signs nor a substitute reverse nonlinear equation is used.

A site with R=0 and yℓ=0 has all tested sources and prescribed outputs zero, and may be skipped **for these four laws only**; its clock or ordinary weight need not vanish. An equal tested state (y,ℓ,R) may likewise be merged into an earlier equal state by transferring any later taps; strictness and these same laws persist. We also allow the y=0,R=0 sites with nonzero base to be skipped as their actual four outputs are all zero.

## The first two different ordinary marks and the exact third test

The first site after dropping the opening 14 and13 and any all-zero tested states must have ℓ=1 and nonzero y, with R=y²/2 from the first law. Scale y and N by its y, and R by the square (simultaneous scaling retains the four laws), so its y=1 and R=1/2. The second law there fixes β=−2/3. At an attempted second row whose ordinary power values vanish (ℓ=0 or y=0), the two power laws have the same sole possible tap value to the first state, both −R and −2R/3, so R=0 and this row is skippable. A second y=1 ordinary has R=1/2 and that tap zero; it can be merged. Thus the genuine next different ordinary mark q≠0,1 has R_q=q²(3−2q)/2 and tap q²(q−1). Its R advance equals half this nonzero tap, so d=3−2q≠0; the two calibrated affine laws are
```
ν(y)=(y−1)/d,      α(y)=(q y−3q−y+4)/(−2d).
```

An attempted third row with reflected clock y has two unknown predecessor taps and its unknown R. Put E=q y−3q−y+4. Clearing the four genuine equations gives coefficient rows
```
[2,2q,2], [3,3q²,2], [4d,4d q³,2E], [d,q²d²,−2(y−1)]
```
and augmented column (y²,y³,d y⁴,0) for ℓ=1, or zero for ℓ=0. The ordinary augmented determinant is
```
12 d q y²(y−q)²(q−1)(y−1).
```
For a retained mask (zero ordinary power outputs, including y=0 with ℓ=1), R must be nonzero. Its two selected three-row minors give
```
−4q²+3qy+5q−3y=0,     −2q²+q+3y=0.
```
The nonzero prefactors are 4q(q−1) and its negative, respectively. Substitution gives q(2q−3)(q−2)=0, hence q=2. At a nonzero ordinary repeat y=1 or y=q the last three-row minor is 12 d q²(q−1)(qy+q−3y). If q≠2 it is nonzero at either repeat, so the unique solution reuses exactly the earlier state's incoming taps (zero padded where necessary) and value of R. The repeated state can therefore be merged for these laws. No assumption is made that its literal physical RK row is a duplicate.

If q≠2, any next retained state must thus be an equal tested repeat (a different ordinary nonzero y would make the augmented determinant nonzero). Repeated deletion of those equal states cannot erase the third different nonzero ordinary label in the hypothesis. Contradiction. Thus the first two different such labels in the unscaled bank are p and 2p.

The [six-point Lobatto doubling identity](../erk10-universal-cubic-rank/README.md#a-five-row-obstruction-with-a-missing-base-and-an-optional-equal-carrier) forbids two different nonzero reflected Lobatto labels of that ratio. The [portable scalar module](../../lean/RKCert/ReviewedNative/ERK10SingletonProjectiveHead.lean) checks the four polynomial determinant identities and the masked elimination over a general commutative ring; the actual paid bank argument is given here.

## Immediate useful applications to this lower chain

If all actual live labels are Lobatto, the shear can only add a base at a true live Lobatto label (13's). No more than one original label can be lost. Six different original live labels leave at least four different nonzero ordinary labels after the true reverse starter and carrier. Thus singleton h is impossible for any such original tableau.

For f4=4, F4 is non-clock-invariant by its grade-four outgoing gain, so F5=F4+C F4. If BF4=0, then BF5=0, and the true e14 correction e14−30b14 H(c)∈F5 forces b14=1/30 and every live label Lobatto. If instead BF4=Kh, singleton h is wholly live and BF5 is the same eigenline. The true terminal correction then forces all other live labels to be Lobatto. If H at the h-clock is nonzero, its constant nonzero live F5 read means h_i/b_i is the same for every true live at that clock and none is an unmarked live; their ordinary masses cancel since h1=0 as a scalar pairing against the constant-one column. The shear therefore gives zero ordinary base on all those carriers except 13. The remaining genuine precision-nine ordinary rule uses only Lobatto labels, and as it includes terminal it has six distinct labels. If H at the h-clock is zero, the entire original true live grid was Lobatto already. Thus f4=4 with singleton h is impossible whenever BF4=0 or BF4=Kh; in particular it cannot also have BF3 nonzero once the live-rank cap holds. No inference is made here when BF4 is a line different from Kh.
