"""Complete genuine degree-four mixed numerator / quadratic reverse numerator."""
from exact_mixed import certificate
from mixed_branches import cuts
from lost_local import lost_one
from regular_fifth import check
from base_model import P,monotonic
from flint import fmpz
from collections import Counter
if __name__=='__main__':
    ts=monotonic()
    p,uu=1031,316
    assert fmpz(p).is_prime()
    assert P([-2,0,1]).factor()[1]==[(P([-2,0,1]),1)]
    assert P([2,-1,-4,1]).factor()[1]==[(P([2,-1,-4,1]),1)]
    assert (uu**3-4*uu*uu-uu+2)%p==0 and (3*uu*uu-8*uu-1)%p!=0
    laps={
       ('star',279):{(1,1):6,(4,1):2},('star',752):{(1,1):6,(4,1):2},
       ('arithmetic',279):{(2,1):2,(1,2):1,(4,2):1},('arithmetic',752):{(7,2):1}
    }
    for f in ('star','arithmetic'):
        for tt in (279,752):
            assert ((2*tt)**2-2)%p==0 and 4*tt%p!=0
            assert lost_one(f,p,tt,uu)==Counter(laps[f,tt])
        Q=certificate(f)
        for tt in (279,752):
            cuts(f,p,tt,uu)
            check(f,p,tt,uu,Q)
    print(f'Entire quadratic-T genuine mixed-quartic silent-eighth chart excluded ({monotonic()-ts:.3f}s).')
