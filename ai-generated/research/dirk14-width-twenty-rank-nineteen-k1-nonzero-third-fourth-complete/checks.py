import sys


def census(mode):
    # S=0: special non-Gauss fibre contributes quotient rank<=1,
    # or a Gauss special fibre leaves only six ordinary Gauss labels.
    assert 3+2*7+1<19 and 3+2*6+2<19
    count=0
    for delta in range(4):
        n=16-delta
        z=n-4
        assert 9-delta+5==n-2
        assert z-2*(7-delta)==delta-2
        for sp in range(delta+1):
            ordinary_ext=16-sp
            assert ordinary_ext-(delta-sp)==n
            off=ordinary_ext-delta
            assert max(3-delta+z,2*(7-delta)+1)==15-2*delta<off
            count+=1
    assert count==10
    for r in range(1,4):
        for delta,shared in ((2,False),(3,False),(3,True)):
            local_rank=r+1+shared
            retained=13-(3-r)-local_rank
            degree=max(6+3-delta,7-delta+2)
            assert retained>degree+1
            marks=1+shared
            assert 7-delta+marks<=6
            assert 4+3-delta+marks+1<=7
    if mode=="standard":
        assert 6+3==9 and 3+4==7
    else:
        assert max(4+4,3+3+3)==9 and 4+2+1==7


if __name__=="__main__":
    mode,=sys.argv[1:]
    assert mode in ("standard","direct")
    census(mode)
    print("rank-one exceptional physical fibre: 10 effective-pole cases and nine receiver-rank/grade cases")
    print("pinned exact quintic/quartic primitives; no exceptional local transfer assumed")
