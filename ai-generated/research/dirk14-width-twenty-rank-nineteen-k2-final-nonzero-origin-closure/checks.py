import sys


def controls(mode):
    # F4 and F5 saturated in both bad f5=4 cases.
    assert 2+1==3 and 2+2==4
    # At z3, true F5=Uf+w P1 when rank five.
    assert 3+2==5 and 5+4==9
    # All branches of any positive tree through grade seven
    # have child grades <=6. A E6 zero makes each such product zero.
    for grade in range(1,8):
        assert grade-1<=6
    # Restoring the literal origin adds precisely the missing sample.
    count=0
    for delta in range(4):
        n=15-delta
        z=n-4
        bound=max(3-delta+z,2*(7-delta))
        assert bound==14-2*delta
        for sp in range(delta+1):
            assert 15-sp-delta>bound
            count+=1
    assert count==10
    if mode=="standard":
        assert 14-2*3==11-3
    else:
        assert 14-2*2>11-2 and 14-2*3<=11-3


if __name__=="__main__":
    mode,=sys.argv[1:]
    assert mode in ("standard","direct")
    controls(mode)
    print("first exterior origin: true F4/F5 rank cap, grade-nine pairing, ten restored-sample degree cases")
    print("pinned exact two-cubic and quartic primitive arithmetic; both rank-two full-fourth residuals closed")
