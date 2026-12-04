"""Numerical dimensions only; the real exclusions of q=2,5 are in the proof."""
out=[]
for k in (6,7):
    clock=9+k; pure_clock=clock-7
    for e7 in range(clock,17):
        f7=e7-6
        assert f7>=pure_clock+1
        out.append((k,pure_clock,e7,f7,f7-pure_clock-1))
assert out==[(6,8,15,9,0),(6,8,16,10,1),(7,9,16,10,0)]
for t in out: print("k, pure clock spread, E7, F7, residual spill:",t)
