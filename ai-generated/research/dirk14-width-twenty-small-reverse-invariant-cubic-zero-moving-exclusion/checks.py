from itertools import permutations
import sys


def budgets(mode):
    count=0
    for k in range(3):
        for delta in range(5):
            n=18-k-delta
            assert 10-delta+6-k==n-2
            z=n-6
            zx=n-5
            t=z-2*(7-delta)
            tx=zx-1-2*(7-delta)
            assert t==tx==delta-k-2
            if t>=0:
                assert delta-(k+1)>t
            for sp in range(delta+1):
                exterior=18-k-sp
                assert exterior-(delta-sp)==n
                off=exterior-delta
                ordinary=max(4-delta+z,2*(7-delta)+(2-k))
                shifted=max(4-delta+zx,1+2*(7-delta)+(2-k))
                assert ordinary==16-k-2*delta<off
                assert shifted==17-k-2*delta<off
                count+=1
    assert count==45
    for a,b in permutations((-4,-3,-2,-1,1,2,3,4),2):
        # The pool b-a is nonzero, with weights b,-a imposing shifted
        # first moment zero. Test the two-offset second moment exactly.
        assert a*b+b*(-a)==0
        if mode=="standard":
            assert b*a*a-a*b*b==-a*b*(b-a)
        else:
            assert (a+b)*(b*a-a*b)-b*a*(b-a)==b*a*a-a*b*b


if __name__=="__main__":
    mode,=sys.argv[1:]
    assert mode in ("standard","direct")
    budgets(mode)
    print("45 small-reverse pole-count cases: ordinary and shifted degree caps, good-root excess and square identity")
