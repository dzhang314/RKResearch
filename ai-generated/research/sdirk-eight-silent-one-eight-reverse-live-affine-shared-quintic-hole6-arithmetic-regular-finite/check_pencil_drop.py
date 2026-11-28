"""Exact non-total loss of the combined linear pencil, both s number fields."""
from regular_model import model,C,Q,P,coeff,poly_t
from time import monotonic

def lift(p):
    return C.from_dict({(i,0,0,0,0):v for i,v in enumerate(p.coeffs()) if v})

def field(which):
    z=P([0,1])
    if which==1:
        M=z*z-4*z+2
        T=(2-z)/2
    else:
        assert which==2
        A=z*z-6*z+Q(237,17);B=-8*z+Q(380,17)
        M=A*A-B*B/2
        f,H,_=B.xgcd(M)
        assert f==1
        T=(-A*H)%M
        assert (A+B*T)%M==0
    assert M.degree()==2*which and M.leading_coefficient()==1
    assert [(h.degree(),e) for h,e in M.factor()[1]]==[(M.degree(),1)]
    assert (2*T*T-1)%M==0
    return z,M,T

def branch(which):
    z,M,T=field(which)
    pm=lift(M)
    red=lambda U:U%pm
    # The formal first coordinate now represents the actual s, not t.
    def fold(A):
        R={}
        for (i,r,g,s,y),v in A.to_dict().items():
            key=(r,g,y)
            R[key]=R.get(key,P([0]))+((T**i)*(z**s)*v)%M
        return C.from_dict({(k,r,g,0,y):v for (r,g,y),c in R.items()
                            for k,v in enumerate((c%M).coeffs()) if v})
    q,Z,gs,peg=model()
    F0,F1=Z[6:8]
    Delta,J=gs[1],gs[-1]
    (RA,RT,QA,QT,CA,CT),k,X,W=peg
    q,F0,F1,Delta,J,k,X,W,QA,CA=map(fold,(q,F0,F1,Delta,J,k,X,W,QA,CA))
    J1=coeff(J,4,1)
    assert J==red(J1*X)
    z0,p,_=poly_t(J1).xgcd(M)
    assert z0==1
    rho=red(-k*lift(p%M))
    assert red(rho*J1+k)==0
    W0,W1=[coeff(W,4,i) for i in range(2)]
    F5=red(QA+rho*CA)
    F6=red(F0-rho*F1)
    assert F5.degrees()[4]==1
    # Clear the true q2=W1 without an inversion at any specialized profile.
    A5=red(W1*coeff(F5,4,0)+(rho*Delta-W0)*coeff(F5,4,1))
    assert [A.degrees()[1:] for A in (q,A5,F6)]==[(3,7,0,0),(3,11,0,0),(4,8,0,0)]
    def norm(p):
        R=pm.resultant(p,0)
        a=R.to_dict()
        assert R.degrees()[:2]==(0,0) and R.degrees()[3:]==(0,0)
        n=P([a.get((0,0,j,0,0),0) for j in range(R.degrees()[2]+1)])
        return n/n.leading_coefficient()
    arms=[red(q.resultant(row,1)) for row in (A5,F6)]
    assert [x.degrees()[1:] for x in arms]==[(0,51,0,0),(0,52,0,0)]
    U,V=map(norm,arms)
    d=M.degree()
    assert [U.degree(),V.degree()]==[51*d,52*d]
    assert U.gcd(V)==P([0,1])**(4*d)
    print(f"degree-{d} s field: exact gamma norms {51*d},{52*d}, common gamma^{4*d}",flush=True)

if __name__=="__main__":
    t=monotonic()
    branch(1)
    branch(2)
    print("non-total combined pencil loss excluded",round(monotonic()-t,2),"sec",flush=True)
