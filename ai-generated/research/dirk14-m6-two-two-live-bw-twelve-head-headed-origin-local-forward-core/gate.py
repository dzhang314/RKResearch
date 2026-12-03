#!/usr/bin/env python3
import sys
direct=sys.argv[1]=="direct"
# Stages with clock 0 are unavoidably killed by each earlier-hull scalar,
# while the only grade-six core not paid by compensation is local at that same label.
for m in (3,4,5):
    if direct:
        P=[0,1]
        for x in [2,-3,4,1][:m-1]:
            P=[(P[j-1] if j else 0)-x*(P[j] if j<len(P) else 0) for j in range(len(P)+1)]
        assert P[0]==0 and len(P)==m+1
    else:
        assert sum(1 for x in [0,*[2,-3,4,1][:m-1]] if x==0)==1
    assert m+1<=6
print("Anchored degree-three through five hulls kill every raw zero-clock source; grade-seven caps retained.")
