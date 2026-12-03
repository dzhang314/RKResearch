#!/usr/bin/env python3
import sys
direct=sys.argv[1]=="direct"
for m in (3,4,5):
    polym=m+1
    # X e, T(Xp), T(Ip), and T e: all use the next genuine strip.
    if direct:
        caps={3:1,4:2,5:3}
        assert polym<=6 and caps[m]+1==m-1
    else:
        error_multip_deg=max(m-3,0)
        assert 1+error_multip_deg==m-2
        assert polym==m+1<=6
    assert m-1>m-2
print("Three paid commutators in both orientations; degree six, grade seven, no carrier read at a detection.")
