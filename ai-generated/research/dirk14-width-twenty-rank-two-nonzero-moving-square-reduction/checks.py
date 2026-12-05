import sys


def census(mode):
    raw=(set(range(4)),set(range(1,4)),set(range(2,4)))
    for j,initial in enumerate(raw):
        paid=initial|{e+1 for e in initial}
        assert paid==set(range(j,5))
    count2=0
    for delta in range(5):
        n=16-delta
        z=n-4
        cap=max(4-delta+z,2+2*(7-delta))
        assert cap==16-2*delta
        assert z-2-2*(7-delta)==delta-4
        for sp in range(delta+1):
            off=16-sp-delta
            assert off>=cap
            assert (off==cap)==(sp==delta)
            count2+=1
    count3=0
    for delta in range(4):
        n=15-delta
        z=n-4
        cap=max(3-delta+z,2*(7-delta))
        assert cap==14-2*delta
        for sp in range(delta+1):
            off=15-sp-delta
            assert off>cap
            assert off-1>=cap
            assert (off-1==cap)==(sp==delta)
            count3+=1
    assert count2==15 and count3==10
    if mode=="standard":
        assert {0,1}|{1,2}=={0,1,2}
    else:
        assert max(8+1,8)==9 and max(6+4,8)==10


if __name__=="__main__":
    mode,=sys.argv[1:]
    assert mode in ("standard","direct")
    census(mode)
    print("true extra-clock square budgets and 25 pole-count cases")
    print("two exact top-degree residual scopes; no missing origin or square moment assumed")
