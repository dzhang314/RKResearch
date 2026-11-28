"""Head-only additional actual-F/paired-sixth projection."""
from regular_model import model,red,g,coeff
from check_regular_finite import divide,quad_norm
from functools import lru_cache

@lru_cache(None)
def extra():
    q,Z,gs,_=model()
    F,L=Z[3:5]
    assert F.degrees()[4]==L.degrees()[4]==1
    c=red(coeff(F,4,1)*coeff(L,4,0)-coeff(F,4,0)*coeff(L,4,1))
    assert c==red(F.resultant(L,4)) and c.degrees()==(1,11,27,8,0)
    c=divide(c,g**3)
    assert c.degrees()==(1,11,24,8,0)
    n=quad_norm(q,c,3)
    assert n.degrees()==(1,46,104,0,0)
    na,nb=gs[2:4]
    X=divide(n,red(g**12*na*nb**2))
    assert X.degrees()==(1,43,81,0,0)
    return q,c,X

if __name__=="__main__":
    print("exact extra head",extra()[-1].degrees(),flush=True)
