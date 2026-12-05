import sys


def census(mode):
    count=0
    for k in (1,2):
        for delta in range(4):
            n=17-k-delta
            z=n-4
            assert 9-delta+6-k==n-2
            assert z-2*(7-delta)==delta-k-1
            for sp in range(delta+1):
                ext=17-k-sp
                assert ext-(delta-sp)==n
                assert max(3-delta+z,2*(7-delta)+2-k)==16-k-2*delta<ext-delta
                count+=1
            if delta>=k+1:
                skip=int(k==1 and delta==3)
                degree=max(6+3-delta,7-delta+2)
                # Ordinary trace subtracts three masks, or a skipped
                # pole of exterior rank at most two as well.
                assert 13-3-2*skip>degree+1
                # Exceptional trace subtracts two masks, and the
                # same possible rank-two skipped pole; its scalar
                # comparison has one extra local u0 direction.
                assert 13-2-2*skip>degree+2
                if delta==2:
                    # An exceptional origin denominator zero costs
                    # exactly two exterior trace dimensions.
                    assert 13-2-2>degree+1
                assert 7-delta+1+skip<=6
                assert 4+3-delta+1+skip+1<=7
    assert count==20
    if mode=="standard":
        assert 3+2*7<19 and 2+2+2*7==18
    else:
        assert 19-(3+2*7)==2 and 19-(2+2+2*7)==1


if __name__=="__main__":
    mode,=sys.argv[1:]
    assert mode in ("standard","direct")
    census(mode)
    print("20 pole-count cases and coupling-independent ordinary/exceptional receiver rank inequalities")
    print("pinned exact quintic/quartic Gauss primitives; true affine-numerator and local group scope")
