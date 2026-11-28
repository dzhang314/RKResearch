"""Actual star cubic fifth and genuine h5=0: ratio-independent shape rows."""
from four_linear import *
from fifth_graph import geometry as fifth,cz,rd
from flint import fmpq_poly

def shorten(F):
    assert all(not e[5] for e,v in F.to_dict().items())
    return C.from_dict({e[:5]:v for e,v in F.to_dict().items()})
def cross(X,Y):
    return tuple(red(X[i]*Y[j]-X[j]*Y[i]) for i,j in ((1,2),(2,0),(0,1)))

@lru_cache(None)
def model():
    _,_,_,(A,B,a,b,q,c,x,k,H,C0,Delta,_)=pencil('star')
    y=r;v=g*y
    ha,hb=red((A-1)/2),red((B-1)/2)
    ia,ib=inv_constant(ha),inv_constant(hb)
    E=(a,b,q,c,x,v)
    rows=[[],[],[],[]]
    for i in range(3):
        S=lambda X:red(ev(L4,X)*(X if i==0 else -1) if i<2 else ev(L3,X))
        U,W,Z=[S(e) for e in (a,b,q)]
        def F(X):
            return red((s-B)*H*ia*U*(X-b)*(X-q)-(s-A)*H*ib*W*(X-a)*(X-q)+(B-A)*Z*(X-a)*(X-b))
        rows[0].append(S(v))
        rows[1].append(try_divisor(F(v),g*g,2))
        rows[2].append(S(c))
        rows[3].append(S(x))
    J=cross(rows[0],rows[1])
    W1=[[],[]]
    for i in range(3):
        S=lambda X:red(ev(L4,X)*(X if i==0 else -1) if i<2 else ev(L3,X))
        U,W,Z=[S(e) for e in (a,b,q)]
        for idx,X in enumerate((c,x)):
            W1[idx].append(red((s-B)*H*ia*U*(X-b)*(X-q)-(s-A)*H*ib*W*(X-a)*(X-q)+(B-A)*Z*(X-a)*(X-b)))
    sc,sx,fc,fx=[red(sum((red(d*e) for d,e in zip(J,U)),zero)) for U in (*rows[2:],*W1)]
    Di=red(2*sc*fx-k*sx*fc)
    guards=((g,2),(s-A,4),(s-B,4),(y-A,3),(y-B,3),(y-s,4),
        (x-a,2),(x-b,2),(c-a,2),(c-b,2),(x-q,4),(c-q,4),(x-v,3),(c-v,3),(H,4))
    ex=[];D=Di
    for p,i in guards:
        zz=0
        while (V:=try_divisor(D,p,i)) is not None:
            assert red(V*p)==D
            zz+=1;D=V
        ex.append(zz)
    assert Di.degrees()[2:]==(26,14,15)
    assert ex==[4,3,3,2,2,2,0,0,0,0,0,0,1,1,1] and D.degrees()[2:]==(20,6,4)
    print('hole5 raw amplitude projection gamma,y,s',Di.degrees()[2:],'true factors',ex,
          'retained',D.degrees()[2:],'head rank minors',[a.degrees()[2:] for a in J],flush=True)
    D0=fifth('star')[1][6]
    d2,d1=[shorten(cz(D0,4,i)) for i in (2,1)]
    to_qpoly=lambda T:fmpq_poly([coeff(T,2,i).to_dict().get((0,0,0,0,0),0) for i in range(T.degrees()[2]+1)])
    assert to_qpoly(d2).gcd(to_qpoly(d1))==1
    Snum=red(-y*d2-d1)
    M=y**3-9*y*y+18*y-6
    Mul=lambda A,B:red((A*B)%M)
    HH=zero
    for n in range(D.degrees()[4]+1):
        HH+=Mul(coeff(D,4,n),Mul(Snum**n,d2**(D.degrees()[4]-n)))
    HH=red(HH%M)
    assert HH.degrees()[2:]==(36,2,0)
    print('star genuine cubic actual fifth hole exact gamma leading projection',HH.degrees()[2:],flush=True)
    return HH,tuple(rows[:2]),(d2,d1)
if __name__=='__main__':model()
