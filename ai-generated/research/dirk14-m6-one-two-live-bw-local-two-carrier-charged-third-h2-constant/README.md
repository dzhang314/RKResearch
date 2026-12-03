# Real DIRK14 M6 (1,2): third reverse debut charged at two cancellations and constant reduced factor

**Exact scope.** Use the original real width-19 full-\(E_{11}\)
order-14 ordinary DIRK M6 \((1,2)\) chart, both live \(q,bw\)
numerical pools, a local actual two-carrier \(d\), and either
\(f_5=4\) or \(f_5=3\) with escaping \(F_4\).
Assume \(J=\gcd(G,S)\) has degree **two** and \(u=S/J\)
is a nonzero constant. Then the first three distinct nonzero
actual retained inverse weighted debuts all carry nonzero charge.
The statement takes no position on whether a genuinely affine
\(u\) is possible for this cancellation count. No bound change.

The [three-cancellation argument](../dirk14-m6-one-two-live-bw-local-two-carrier-charged-third-h3/README.md)
§§1–2 is independent of the number of canceled roots and applies
with all its literal hypotheses. In particular the two-carrier
projection gives nonzero retained weights times actual retained
\(w\) for the charge, and the two earlier charged rows preceding a
hypothetical neutral third are provably off the fixed grid.
At a neutral third the absolute inverse clock \(Z\) is one of
the seven nonzero fixed labels, and the two earlier clocks,
up to exchange, are
\(A=Z(6+\sqrt6)/10,\ B=Z(6-\sqrt6)/10\).
Their scalar-derived charge ratio and their true
\(w=-f/u\), \(f=G/J\), require
\[
       f(1-A)\,B^3(2A-B)-f(1-B)\,A^3(2B-A)=0 .
\]
This uses precisely the constant \(u\) assumption, not degree
three of \(J\). Here \(J\) is any monic quadratic divisor of
the fixed simple \(G=xD\), so the test has \(7\binom72=147\)
assignments. At the three listed complete primes every norm
is nonzero, as are the off-grid norms. The state of the
original \(d\) copy, its unknown absolute scale and the raw
ordinary signs are never reduced modulo a prime.

The standard mode computes this product using the square-root
pair ring; direct mode uses polynomial remainder and the
two-root norm \(v_0^2+v_0v_1(A+B)+v_1^2AB\).
The fixed simple roots and every assignment reduce at each
complete place (leading coefficient \(429\), and \(5,6,10\)
are invertible). A zero in characteristic zero would give a
zero norm at every such place, which the replay rules out.
The prime 1237 has an incidental zero residue in this
quadratic variant and is not used. No claim is made about
an unknown amplitude or a skipped valuation factor.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
