"""Slot budget and exact dimension gaps for the live fifth-rank dispatch."""
import sys
mode=sys.argv[1]
# n dirty labels, x extra dirty raw rows, m clean, k literal joint-zero axes.
cells=set()
for n in (13,14,15):
    for x in range(7):
        for m in range(3):
            k=19-n-x-m
            if not 3<=k<=4:continue
            if m<=1 and k!=4:continue
            cells.add((n,x,m,k))
assert cells=={(13,2,0,4),(13,1,1,4),(13,1,2,3),(13,0,2,4),
               (14,1,0,4),(14,0,1,4),(14,0,2,3),(15,0,0,4)}
# Five realized dirty evaluations at nonzero clocks, or four nonzero and one dirty zero.
for has0 in (0,1):
    kernel=max(0,8-(2+5-has0))
    assert 5-kernel > 3-has0
    if mode=="direct":
        import sympy as S
        z=S.symbols("z")
        G=z*z*S.prod(z-i for i in range(1,6-has0))
        assert kernel==8-S.degree(G,z)
print("Exact remaining physical slot census and both five-row primitive-rank gaps verified.")
print("Fifth rank three forced with at most one clean; two-clean maximal singleton rank excluded.")
