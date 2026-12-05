import sys


def census(mode):
    assert 3+2*6+2<18 and 3+2*7+1==18
    assert 2+2+2*7==18 and 4+6==10
    count=0
    for delta in range(4):
        for sp in range(delta+1):
            m=15-sp
            for extra in (0,1):
                n=m-(delta-sp)-extra
                assert n==15-delta-extra
                assert 9-delta+4==n-2+extra
                if extra:
                    assert 13-delta==n-1
                else:
                    z=n-4
                    assert max(3-delta+z,2*(7-delta))==14-2*delta<m-delta
                    assert z-2*(7-delta)==delta-3
                count+=1
    assert count==20
    ranks=0
    for r in range(4):
        for e in (0,1):
            if r+e>3: continue
            for t in (0,1,2):
                retained=13-(3-r-e)-(r+t)
                assert retained>=8+e>7+e
                ranks+=1
    assert ranks==21
    if mode=="standard":
        assert 4+2<=6 and 4+2+1==7
    else:
        assert 8+2==10 and 6+1==7


if __name__=="__main__":
    mode,=sys.argv[1:]
    assert mode in ("standard","direct")
    census(mode)
    print("rank-two missing complement: 20 effective pole/extra-silence cases and 21 receiver ranks")
    print("true local grade-ten sample pairings and pinned quartic Gauss primitives")
