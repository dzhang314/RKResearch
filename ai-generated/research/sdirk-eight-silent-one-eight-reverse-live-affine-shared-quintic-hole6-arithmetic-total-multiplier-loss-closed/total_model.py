"""Exact total loss with the angular combination of the literal sixth rows."""
from head_projections import *
from regular_model import model,red,t,s,r,g,coeff,Q,C,P

@lru_cache(None)
def total_model():
    S0,D0,D1=project()
    q,Z,gs,peg=model()
    RA,RT,QA,QT,CA,CT=peg[0]
    Ds=gs[4]
    F0,F1=Z[6:8]
    a=red(2+2*t); b=red(3+4*t)
    h43=red(-Q(1,3)*inv_t(-Q(4,3)+2*(a+b)-2*a*b))
    L=divide(red((RA-h43*RT)*F1-RT*F0),Ds)
    assert L.degrees()==(1,4,4,3,0)
    assert all(j+k==4 for (_,j,k,_,_) in L.to_dict())
    L0=quad_norm(q,L,3)
    A=divide(L0,g**4)
    assert L0.degrees()==(1,17,29,0,0) and A.degrees()==(1,17,25,0,0)
    return D0,D1,S0,A,gs[3],(q,L,L0)
