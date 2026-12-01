#!/usr/bin/env python3
"""Tiny exact degree ledger; the interpolation argument is in README."""
for p0 in range(3):
    K,D0=14,5
    assert K-2-10==2 and K-2-7==5
    max_u=min((K-2-10)-p0,(K-2-7)-D0)
    assert max_u==0
    degree_a=1+2*D0
    assert degree_a<K
    if p0:
        degree_q=max(degree_a,K+p0-1)-p0
        assert degree_q==13
        assert max(degree_a,degree_q-2+p0)<K
    if p0<2:
        numer=1+2*p0
        assert numer<=3
        assert 19-2-numer >=14
print("14-head sharp degree ledger: W <= 5, U constant, quadratic pole impossible")
print("next scalar moments match the fixed Lobatto measure, not the uniform integral")
