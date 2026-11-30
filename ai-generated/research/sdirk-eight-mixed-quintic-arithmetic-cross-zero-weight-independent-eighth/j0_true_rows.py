"""Actual fifth graph gives cleared independent profile and signed-cofactor linear rows."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'sdirk-eight-silent-one-eight-reverse-live-quadratic-T-arithmetic-fifth-cross-zero'))
from threehead import *
def reduce_red(q):
 v=one
 for a in q:v=red(v*a)
 return v
def mat_minor(X,Y,Z):return red(sum((red((X[i]*Y[j]-X[j]*Y[i])*Z[k]) for i,j,k in ((0,1,2),(2,0,1),(1,2,0))),zero))
from fifth_graph import geometry,tt,yy,ss,Az,rd

def shrink(v):
    assert all(not e[5] for e in v.to_dict())
    return C.from_dict({e[:5]:z for e,z in v.to_dict().items()})

@lru_cache(None)
def arithmetic_extra():
    (EA,ET,PA,PT,Q5,J,RS),(A0,B0,m0,ha0,hb0,H4,D0,RA,RT,L4q,*rest)=geometry('arithmetic')
    y0=6+4*tt-ss
    E,G,P,Q0=[shrink(Az(k,5,y0)) for k in (EA,ET,PA,PT)]
    J0=shrink(Az(J,5,y0))
    A,B,m,ha,hb,hs=[shrink(k) for k in (A0,B0,m0,ha0,hb0,H4)]
    y=shrink(rd(y0));h5=shrink(Az(H4,4,y0))
    e3=red((y-A)*(y-B)*(y-s))
    M,N=red(E*h5-e3*P),red(G*h5-e3*Q0)
    a,b,q,qq=g*A,g*B,g*s,g*y;x=1-g;c=red(x-g*u)
    C0=red(g*g*(B-A)*(s-A)*(s-B));Delta=red(C0*hs)
    hha,hhb=inv_constant(ha),inv_constant(hb)
    Y=(a,b,q,x);V=reduce_red(Y[j]-Y[i] for i,j in combinations(range(4),2))
    w=[red(Delta*hha)**2,red(Delta*hhb)**2,red(C0*C0)]
    ell=lambda e:ev(L4,e)
    rows=[[],[],[],[]]
    for i in range(3):
        def S(X):return red(X*ell(X) if i==0 else -ell(X) if i==1 else ev(L3,X))
        Sa,Sb,Sq=[S(e) for e in (a,b,q)]
        def F(X):
            return red((s-B)*hs*hha*Sa*(X-b)*(X-q)
                       -(s-A)*hs*hhb*Sb*(X-a)*(X-q)
                       +(B-A)*Sq*(X-a)*(X-b))
        FY=F(qq);Sy=S(qq)
        Ry=zero
        for j,e in enumerate(Y):
            O=[k for k0,k in enumerate(Y) if k0!=j]
            Vj=red((-1)**(3-j)*reduce_red(O[c]-O[b] for b,c in combinations(range(3),2)))
            z=red(w[j]*S(e)) if j<3 else red(r*F(x))
            Ry-=red(Vj*reduce_red(qq-u for u in O)*z*ell(e))
        Ry=red(Ry)
        rows[0].append(red(E*Delta*Sy-M*FY))
        rows[1].append(red(G*Delta*Sy-N*FY))
        rows[2].append(red(V*Delta*E*FY*ell(qq)+M*Ry))
        rows[3].append(red(V*Delta*G*FY*ell(qq)+N*Ry))
    print('actual arithmetic cross-zero extra degrees gamma,z,s',
          [[k.degrees()[2:] for k in u] for u in rows],flush=True)
    return J0,(*pencil('arithmetic')[0],*rows),(A,B,y,a,b,q,qq,c,x,hs)


@lru_cache(None)
def parents():
    J,M,geo=arithmetic_extra()
    A,B,y,a,b,q,qq,c,x,hs=geo
    guards=((g,2),(s-A,4),(s-B,4),(x-a,2),(x-b,2),(c-a,2),(c-b,2),
            (x-q,4),(c-q,4),(y-A,4),(y-B,4),(y-s,4),(hs,4))
    D=[]
    for ids in ((0,1,2),(0,1,3),(0,1,4)):
        F=mat_minor(*[M[i] for i in ids])
        P=F;ex=[]
        for unit,j in guards:
            k=0
            while (U:=try_divisor(P,unit,j)) is not None:
                assert red(U*unit)==P
                P=U;k+=1
            ex.append(k)
        print('raw',ids,F.degrees()[2:],'true deflations',ex,'remaining',P.degrees()[2:],flush=True)
        D.append(P)
    def cap(A,B):
        i,j=A.degrees()[3],B.degrees()[3]
        w=lambda F,k:max(a-k*b for _,_,a,b,_ in F.to_dict())
        return min((j*w(A,k)+i*w(B,k)+i*j*k,k,w(A,k),w(B,k)) for k in range(-10,11))
    assert cap(D[0],D[1])==cap(D[0],D[2])==(85,-2,20,19)
    print('exact gamma degree caps',cap(D[0],D[1]),cap(D[0],D[2]),flush=True)
    return J,M,tuple(D),geo
