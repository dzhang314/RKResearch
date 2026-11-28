# Seven labels and one true unscored repeated ordinary stage over F13

In the [pure five-opening order-ten decoder](../erk10-five-opening-nonsplit-kernel/README.md),
there is no ten-high \(\mathbb F_{13}\) continuation with
seven distinct **nonzero** high forward clocks, a unique
first reverse endpoint, and exactly one physically
unscored high row at a repeated ordinary label. All
other physical scores, including its related copies,
are live. The earlier
[six-label unscored repeated proof](../erk10-fifteen-f13-zero-score-repeated-six/README.md)
contains the actual anchor calculations. This supplement
covers both pure and leaking grade four on the
**six ordinary** visible sites, including a zero
grouped mass. It makes no unrestricted stage claim.

## The actual leaking grade-four line

The [nine scalar supports](../erk10-fifteen-f13-seven-and-endpoints/README.md)
all remain available. There are three repeated physical
slots among six ordinary labels. If a group has total
mass zero, it needs at least two **live** scores; this
may coexist with the unscored copy in that same group
when its physical multiplicity permits it. The finite
pool solver retains such splits and does not divide by
a grouped mass.

Normalize the reverse primitive via \(S\), taking
\(s_i=w_i\) on live rows and \(s_g=1\) at the unscored
row. Then \(L=S^{-1}KS\) and nominal input is
\(\boldsymbol\omega=S^{-1}\boldsymbol w\), so all
nominal columns at the unscored copy vanish but none its
actual defect columns are prescribed zero. Since the first
reverse endpoint has every positive defect zero, the
six grade-three positive probes force \(D_3\) aggregates
zero on all six ordinary clocks. The actual grade-one
plateau and rank ledger give \(D_2=\langle\boldsymbol u\rangle\),
\(\dim D_3=2,\dim D_4=3\). Grade four can have
a nonzero aggregate along the unique cofactor
\[
   \gamma_y=\frac{1}{(1-y)\prod_{z\ne y}(y-z)}.
\]
The grade-four line \(\boldsymbol r\) has its **raw**
weighted aggregate \(\sum s_i r_i=\lambda\gamma_y\)
at the completed \(y\)-pool, using \(s_g=1\), not 0.
The case \(\lambda=0\) is tested separately.

* With one supported grade-two label use the actual
  \(\boldsymbol v=K\boldsymbol u\) and first nonzero
  \(\boldsymbol v\) anchor \(b\); the corrected anchors
  apply equally when \(b=a\) and physically unscored.
  For \(\lambda\ne0\), \(Y\boldsymbol v\) is still
  pure, forcing the marking coefficient of
  \(\boldsymbol r\) in \(Y\boldsymbol v=b\boldsymbol v+
  \epsilon\boldsymbol r\) to be zero. Thus \(v\)
  is supported at \(b\), but \(r\) may genuinely
  be nonzero at a live singleton.
* With two supported labels, the affine grade-three
  multipliers and the grade-four active parts are
  paid at the first actual two active rows, scored
  or unscored. The residual direction \(\boldsymbol r\)
  is obtained at the first actual nonzero corrected
  response. In the leaked case it is allowed also
  on active pairs and singletons (not just a
  pure dormant pair difference).
* With three supported labels every repeat slot is
  used by an active pair and \(D_4\) is pure,
  spanned by \(\boldsymbol u,Y\boldsymbol u,Y^2\boldsymbol u\).
  An active pair with one unscored copy is permitted
  and its raw opposite defect is enforced by its
  actual pool equation. The third new nonzero active
  value calibrates the two exact quadratic grade-four
  responses by its true row reads.

A complete leading active \(a\)-pool before the next
anchor is allowed when \(W_a=0\) and \(\lambda=0\):
its identical early \(q_a\) values need not be rejected
by assuming nonzero group mass. The exact count and
pooled constraints still apply. The optional blind
unscored coordinate rank exclusion used here is the
paid-field argument from the six-label packet: two
remaining distinct forward prefix labels rule out such
a zero individual observer coordinate.

## True affine grade-five contacts

Two actual grade-five readouts, after reweighting by
the reference diagonal, are
\[
       L(Y^4\boldsymbol\omega)-Y^5\boldsymbol\omega/5,
                       \qquad L\boldsymbol r .
\]
The latter is \(L(Y^2\boldsymbol q)\) in the three-active
case. The unscored row's grade-five output is **not**
suppressed. On the six ordinary visible labels, the two
pooled contact distributions must each belong to the
affine cofactor span \(\gamma_y, y\gamma_y\).
The universal integer-residue span is checked in Lean in
the [seven-visible contact packet](../erk10-fifteen-f13-live-forward-zero-seven-audit/README.md).
The solver intersects masks for the four scalar coefficients
of those two affine multipliers; every tuple retains its
actual shared grade-four \(\lambda\) and uses one common live
weight split. Every new row uses the whole exact affine space
of its actual predecessor matrix.

One and three supported labels reach at most row six, and
two reach at most row five, over all nine meshes and all
allowed repeat multiplicities.
No enumerated prefix reaches the full ten rows.
Thus none survives to a physical forward cubic port or
the independent 1,205-rooted-condition checker.
No F13 tableau or integral 13-adic lift is obtained.

Run the replay script with the preceding singleton and
seven-label modules on PYTHONPATH:

    export PYTHONPATH=../erk10-fifteen-f13-zero-score-singleton:../erk10-fifteen-f13-seven-and-endpoints
    bash replay.sh
    sha256sum -c sources.sha256

There is no new end-to-end native HasOrder theorem.
This chart proof combines exact finite arithmetic with
the actual structural reasoning, and imports only
previously verified scalar/anchor Lean support.
