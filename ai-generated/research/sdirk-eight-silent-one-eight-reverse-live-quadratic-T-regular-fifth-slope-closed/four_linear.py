"""Paid fourth linear equation from the actual terminal nodal derivative."""
from threehead import *

@lru_cache(None)
def fourth_row(front):
    rows,D,Js,geo=pencil(front)
    A,B,a,b,q,c,x,k,H,C0,Delta,_=geo
    ma,mb=map(red,((A-1)/2,(B-1-map_m(front))/2))
    w=[red(Delta*inv_constant(ma)),red(Delta*inv_constant(mb)),C0,r]
    E=(a,b,q,x)
    L4D=tuple(i*L4[i] for i in range(1,5))
    L3D=tuple(i*L3[i] for i in range(1,4))
    ell=lambda p: ev(L4,p)
    elld=lambda p: ev(L4D,p)
    prod=lambda seq:reduce_red(seq)
    V=prod(E[j]-E[i] for i,j in combinations(range(4),2))
    row=[]
    for j in (0,1,2):
        def SX(y):return red((y if j==0 else -1)*ell(y) if j<2 else ev(L3,y))
        def SXD(y):return red(y*elld(y)+ell(y) if j==0 else -elld(y) if j==1 else ev(L3D,y))
        Sa,Sb,Sq=[SX(y) for y in (a,b,q)]
        def FD(y):
            return red((s-B)*H*inv_constant(ma)*Sa*(2*y-b-q)
                       -(s-A)*H*inv_constant(mb)*Sb*(2*y-a-q)
                       +(B-A)*Sq*(2*y-a-b))
        def RD(y):
            V0=zero
            for i,e in enumerate(E):
                others=[p for j,p in enumerate(E) if i!=j]
                scale=red((-1)**(3-i)*prod(others[j]-others[k] for k,j in combinations(range(3),2)))
                Qp=sum((prod(y-others[k] for k in range(3) if k!=ii) for ii in range(3)),zero)
                V0-=red(scale*w[i]**2*SX(e)*ell(e)*Qp)
            return red(V0)
        diff=lambda y:red(SX(y)*elld(y)-SXD(y)*ell(y))
        W=red(k*k*RD(c)-4*RD(x)+4*V*r*r*(diff(c)-diff(x))+4*V*r*(k*FD(c)*ell(c)-2*FD(x)*ell(x)))
        row.append(W)
    print(front,'fourth linear row full bidegrees',[w.degrees()[2:] for w in row],flush=True)
    return (*rows,row)

def map_m(front):return zero if front=='star' else red((1+6*t)/2)
def reduce_red(seq):
    p=one
    for q in seq:p=red(p*q)
    return p

def mat_minor(X,Y,Z):
    return red(sum((red((X[i]*Y[j]-X[j]*Y[i])*Z[k]) for i,j,k in ((0,1,2),(1,2,0),(2,0,1))),zero))

def minors(front):
    M=fourth_row(front)
    ds=[mat_minor(*[M[i] for i in ids]) for ids in combinations(range(4),3)]
    A,B,a,b,q,c,x,k,H,C0,Delta,_=pencil(front)[-1]
    gs=((g,2),(s-A,4),(s-B,4),(x-a,2),(x-b,2),(c-a,2),(c-b,2),
           (x-q,4),(c-q,4),(H,4),(r,3))
    out=[]
    for F in ds:
        ex=[]
        S=F
        for e,i in gs:
            n=0
            while (z:=try_divisor(S,e,i)) is not None:
                assert red(z*e)==S
                S=z;n+=1
            ex.append(n)
        out.append(S)
        print(front,'3x3 minor raw',F.degrees()[2:],'true factors',ex,'deflated',S.degrees()[2:],flush=True)
    assert [F.degrees()[2:] for F in ds]==[(30,3,23),(29,4,23),(41,4,31),(41,4,31)]
    assert [F.degrees()[2:] for F in out]==[(20,3,17),(22,4,20),(28,4,23),(28,4,23)]
    return tuple(out)
if __name__=='__main__':
    for f in ('star','arithmetic'):minors(f)
