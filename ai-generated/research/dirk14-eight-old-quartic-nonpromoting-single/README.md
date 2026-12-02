# A genuinely quartic eight-old DIRK inlet with one doubly null restore

This is an exact **changed old decoder and physical forward inlet** for
a real eight-old/twelve-new DIRK14 construction search. It is not a
complete width-twenty tableau. There are two checked real embeddings of
the new old bank. Both have a degree-four decoder with actual grade-six
defect space in its kernel, and a single required degree-five scalar
restoration mode. The first physical forward new row is a double null
of that mode and has a genuinely free diagonal. The second forward row
has a live restore pivot. No degree-five decoder can reproduce all of
$P_5$ and kill the real low defects even after the null row is appended.

## A distinct eighth dirty row, not the old first-new clean row

Start with the seven physical rows of the
[nonpromoting two-mode bank](../dirk14-seven-old-nonpromoting-double/README.md).
Use its rational Boole clocks, seventh dirty clock $t=-1$, its
physical quadratic height $h=A x^2-x^3/3$, and parameters
$\beta=\sqrt 2/4$, $a=1/2-\sqrt 2/8$.
Let $M_5$ be the hull of the five distinct initial labels and $P$
the degree-four interpolant of $(x-1)h$ on them.
The true scalar polynomial relation on all seven old rows is
\[
  \sigma=M_5+\beta P, \qquad
  \sigma(x)=\beta(x-1)h \quad\hbox{on the physical old rows}.
\]
The polynomial $F=J\sigma$ equals $[x(x-1)]^2(x-a)^2/6$,
where $J$ is the primitive from forward physical zero in old
clock units. On the off dirty eighth clock $z$, choose
$h_z=\widehat h(z)$ with
$\widehat h(x)=\sigma(x)/(\beta(x-1))\in P_4$.
This preserves the degree-five sample relation. The physical
dirty copy at $1$ retains its original height, rather than
taking the extrapolated value of $\widehat h$ there.

Let $Q_3+\alpha h$ interpolate $F/h$ on the five actual dirty
rows before $z$, using degree-three polynomial coefficients plus
one multiple of the actual height. The exact grade-seven fit is
\[
 F(z)-\widehat h(z)\{Q_3(z)+\alpha \widehat h(z)\}=0.
\]
After factoring $z(z-a)(z-1/4)(z-1/2)(z-3/4)(z-t)$, the
remaining polynomial is a simple quadratic over $\mathbb Q(\sqrt 2)$.
The exact coefficient check and rational brackets $(.15,.16)$
and $(.77,.79)$ certify both genuine real rooted old branches.
The eighth's actual row uses the eight incoming features
$P_4+hP_2$. Its first seven targets are integration of $P_4$
with the inherited actual Boole scalar height errors, and the
two actual marked actions on $h,xh$. Its remaining target
$A(x^2h)$ agrees with the exact $hP_3+\mathbb R h^2$ fit on the
five earlier dirty rows. Both feature inverses and all actual
scalar and marked row equations are independently checked.

The old grade-six deviations are exactly $F_6=hP_2$ of rank
three, and $P_4+F_6$ has rank eight. The first five coordinates of
its inverse define the literal decoder $D$. Both integrated old
copies at $0,1$ evaluate and integrate $D$ on **arbitrary**
old input vectors, not just on scalar samples. The original
degree-five sample $\sigma(x)$ is nonzero in $F_5=hP_1$; hence
$P_5+F_5$ has rank seven and the ordinary degree-five decoder
cannot satisfy its two required properties here.

## Actual forward restore and true graded spans

The new block is the literal lower triangular split
\[
 Av=EJD(v_O)+N(v_L-ED(v_O)).
\]
Because $D$ kills $F_6$ and reproduces $P_4$, every scalar
primitive defect through size six is a multiple of the
**single** true alias $\sigma=x^5-D(x^5)$.
No independent $D(x^2h)$ restore is required, unlike the
seven-old parent. The first forward row at $a$ has
$\sigma(a)=F(a)=0$, so its self tap is unconstrained by
$N\sigma=F$. The exhibited physical diagonal is $1/10$,
not a collision or a deleted row. Another forward site can
be taken at any distinct $b$ with $\sigma(b)\ne0$.
Exhibit $b=2$, genuine nonzero earlier tap $1/7$, and
self tap $F(b)/\sigma(b)$. Their literal split rows and both
original restore equations are checked in both embeddings.
This unit-scale second clock is only a usable physical example,
not a required second clock for a later scalar rule.

For both embeddings the replay computes all 200 actual rooted
stage profiles through size eight. It verifies exact decoding
through size five, true old $F_5,F_6,F_7$ of ranks $2,3,5$,
old and restored new copy purity through size seven, and
polynomial $Z_6,Z_7,$ shallow $Z_8$ of ranks $1,4,6$.
In particular shallow size eight spans all $B_2P_5$ with
$B_2=x(x-1)$. The null stage still has $\sigma(a)=0$ and
vanishing actual grade-five defects, so the same nonzero
$P_5$ sample remains in $F_5$ on the augmented nine.
No degree-five promotion has been disguised as this change.

The actual rank-four $Z_7$ contains both $\sigma$ and $(xF)'$,
vanishing at $a$. The latter old membership uses
$(xF)'=x\sigma+F$ and the true grade-seven fit of $F/h$.
If $L$ is the hull of the seven **distinct** old labels,
then $x^2\sigma-L$ is another actual member with live value
$-L(a)$. Thus the subspace of $Z_7$ vanishing at the omitted
null site has dimension exactly three and contains these two
physical primitive directions. This leaves a precise later
old-scale orientation problem, not paid by the inlet alone.

No late scalar masses, ordinary weighted order through fourteen,
or high transpose closure are claimed. This is a genuine
change from both the restored degree-five three-copy bank
and the earlier degree-five two-copy null bank.

## Replay

With SymPy and optional python-flint for speed:

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py | diff -u expected.txt -
```
