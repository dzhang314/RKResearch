# Original real DIRK14 M6 (1,2): the residual nonclass core has zero raw ordinary-head product

**Scope.** Real ordinary order-14 DIRK on 19 physical
rows, full \(E_{11}\), original M6 double gain
\(E_7\to E_8\), \((k,z)=(1,2)\), and zero numerical
\(bw\) pools. Use the
[actual core-class exclusion](../dirk14-m6-one-two-zero-bw-actual-core-class-exclusion/README.md):
the only residual is a genuinely nonclass reverse
block \(\theta\) at one of the two true forward
core clocks, with nonlocal actual cubic \(d\),
\(F_4=U_f\), and \(f_5=3\). Here **\(bw=0\)
pointwise**, not just after pooling. We give
further literal local support restrictions,
not an exclusion of the remaining branch.

## 1. The reverse block and its possible indicators

Write \(U_r=\mathbb R\ell\) with the actual
\(\ell\) supported on the clock \(\theta\),
and \(V=B_\infty=\operatorname{Ann}U_r\).
Let \(g\) be a nonzero generator of the true
one-dimensional local \(U_f\) on this clock.
Its local \(V\)-trace is \(\ker\ell\), generated
by the local unit, \(g\), and local \(w\).
Thus the physical block has at most four
raws. Because \(\ell\) kills the local unit,
support on at most two raws would make it
a nonzero difference on a pair; the
hyperplane would then be a coordinate-class
algebra. Therefore \(\ell\) has at least
three raw support entries. In particular
the block size is three or four.

At the other forward core clock the actual
\(U_f\) line is an indicator by the local
argument of the core-class theorem (there is
no reverse defect there). Hence \(g\) cannot
be any nonzero multiple of an indicator of
a set of raws: together those two masks
would contradict the
[two-mask fifth-rank theorem](../dirk-two-indicator-mask-one-fifth-direction-obstruction/README.md).
This step does not require \(V\) at \(\theta\)
to be a class algebra.

By the exact Gram geometry \(bw\in U_r\) raw
and \(bU_f=0\) raw. If \(bw\ne0\), the raw
ordinary covector is nonzero at each raw in
the support of \(\ell\), which is at least
three. Therefore \(g\) vanishes on at least
three raws of a block with at most four.
As \(g\ne0\), it would be a singleton
indicator, already excluded. Thus \(bw=0\)
on every original raw.

If \(\theta\) is on the fixed ordinary grid,
its pooled ordinary mass is positive. An
ordinary-live raw must have \(g=w=0\)
since now \(bU_f=bw=0\) pointwise.
Two raws with \(g=w=0\) would agree on
the generating local \(1,g,w\) trace,
forcing the codimension-one trace to be
exactly their pair-class hyperplane.
Hence there is exactly one raw with
\(g=w=0\) and it carries the entire
ordinary mass on that block. Here no
individual sign outside that block is
used.

The values of \(g\) on the support of
\(\ell\) cannot be constant. Off the grid,
the terminal relation reduces the local
dimension to at most two, hence the block
has exactly three raws, all in the support
of \(\ell\); constant \(g\) would be the
unit indicator. On the grid there is a
genuine raw with \(g=0\). If the common
value on the \(\ell\)-support is nonzero,
\(g\) would be a multiple of the indicator
of that support: at most one additional
raw lies outside it, and that one carries
the true zero value. If the common value
is zero, \(g\) would instead be a singleton.
Both alternatives are excluded.
With support exactly three, the three
values on the support are accordingly
pairwise distinct: if a repeated value
and a different value occurred,
\(\ell(1)=\ell(g)=0\) would force the
singleton's \(\ell\)-entry zero. With
support four there are at least three
distinct values; two would make the
nonzero value an indicator, since this
four-raw block is on the grid and has a
true zero value.

## 2. The signed product and three block shapes

The literal product \(d\cdot g\) is
supported only at \(\theta\) and kills its
local \(1,w,g\) trace by the original grades
4, 10, 8 and \(d\in\operatorname{Ann}E_{10}\).
Therefore \(d\cdot g\in\mathbb R\ell\).
This is an exact covector identity, not
just a zero numerical pool statement:

* **Off the ordinary grid.** The local
  terminal equation has \(e_s=0,G(\theta)\ne0\).
  If \(w=0\), the local unit lies in \(U_f\)
  and the local dimension would be one,
  contradicting nonclass. Thus it is headed
  with three raws. Ordinary weight is
  identically zero: any nonzero off-grid
  block would be the signed ordinary pair
  excluded by the core-class theorem.
  If \(d\cdot g\ne0\), all three actual
  \(d\) and \(g\) entries are nonzero.
  If \(d\cdot g=0\), \(d\) is supported
  only at the sole \(g=0\) raw, whose
  existence is forced by the nonzero
  numerical \(dw\) head pool. The three
  \(g\) values are distinct in both cases.
* **Headless on the grid.** The local
  dimension is two, hence there are
  three raws and \(g\) has distinct
  values. The ordinary clean raw has
  \(g=0\) and is in the support of
  \(\ell\). Therefore \(d\cdot g=0\)
  (otherwise it is nonzero on every
  \(\ell\)-support row). The only
  possible \(d\) support is the one
  actual ordinary clean raw. If
  \(\theta=1\) were headless, the
  terminal equation would put
  \(e_s-1_\theta\) in \(U_f\), a nonzero
  indicator of all other raws in the
  block up to sign. That is impossible.
  Also \(\theta\ne0\) by the actual
  nonzero core-clock theorem.
* **Headed on the grid.** The positive
  ordinary pool and \(b g=b w=0\) make
  the local unit independent of \(g,w\);
  \(w\) is independent of \(g\) by the
  original head gauge. Thus the local
  trace has dimension three and there
  are four physical raws. When
  \(d\cdot g\ne0\), the unique ordinary
  clean raw is outside the \(\ell\)
  support, so its support is precisely
  the other three raws. At a proper
  fixed label the terminal equation
  \(S(\theta)w+u_s=0\) forces
  \(S(\theta)=0\); the head is at a
  canceled proper root. At numeric one,
  \(S(1)=0\) would again give the
  forbidden indicator \(e_s-1_\theta\)
  in the local \(U_f\), so a residual
  there requires \(S(1)\ne0\).

All three shapes retain their actual
physical local rows and chronology.
No claim that any remaining shape has
a consistent order-14 tableau is made.
The replay verifies four input manifests;
there is no new finite arithmetic beyond
the generic two-mask parent.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
