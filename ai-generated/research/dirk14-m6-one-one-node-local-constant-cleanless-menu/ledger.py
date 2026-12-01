#!/usr/bin/env python3
"""Exact arithmetic ledger for the cleanless branch menu and support tests."""
for j in range(4):
    for p in range(4-j):
        for h in range(j+1):
            m=15-h
            assert max(p+m-9,6-j+m-12)<m-j
            ub = min(m-12-p,m-9-(6-j))
            if p==1 and h==1:
                assert 1+ub+2*(6-j)<m-1
            if p==0 and h:
                if j>=2:
                    assert 1+2*(6-j)+1<=10
                else:
                    assert ub==0 and 1+2*(6-j)+1<=m-2
        assert 1+(3-p)+2*p+j<=7 < 15-j
        assert 15+(6-j)+j-15==6
    if j:
        p=3-j
        m=15-j
        assert m-12-p==0
        assert (m-13)<p
        assert m+(6-j)-15==2*p
print("15-class shared/nonshared rational numerator and squared-moment degree ledger")
print("All formal proper masses retain two physical amplitudes; integral guards are pinned.")
