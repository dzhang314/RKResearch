"""Five independent scalar controls and four rational remainder conditions."""
from pathlib import Path
import sys
from itertools import combinations
P=Path(__file__).resolve().parent.parent/'dirk14-seven-old-separated-zero-pair-narrow'
sys.path.insert(0,str(P))
from narrow import PolyOps,q,scalar

def solve(K,A,b):
    A=[r+[u]for r,u in zip(A,b)]
    n=len(A)
    for j in range(n):
        ix=[i for i in range(j,n)if K.n(A[i][j])]
        if not ix:raise ZeroDivisionError
        k=ix[0]
        if hasattr(A[k][j],"v"):
            k=max(ix,key=lambda i:float(abs(A[i][j].v.mid())))
        elif isinstance(A[k][j],float):
            k=max(ix,key=lambda i:abs(A[i][j]))
        A[j],A[k]=A[k],A[j]
        vp=K.check(A[j][j])
        A[j]=[a/vp for a in A[j]]
        for i in range(n):
            if i!=j:
                t=A[i][j]
                A[i]=[a-t*b for a,b in zip(A[i],A[j])]
    return [r[-1]for r in A]

def build(y,z,u1,u2,u3,zero,one,nz):
    Z,O=zero,one
    K=PolyOps(Z,O,nz)
    ck,val,pro=K.check,K.val,K.pro
    v=2*y*z*(y+z)/ck(6*y*z-y*y-z*z)
    Ut=[2*a-O for a in (y,z,v)]
    A=pro([[-s,O]for s in (u1,u2,u3)])
    T=pro([[-s,O]for s in Ut])
    B=[-O,Z,O]
    base=pro((A,T,B))
    a=[K.mom([Z]*i+base)for i in range(6)]
    F=solve(K,[[a[i+j]for i in range(3)]for j in range(3)],[-c for c in a[3:]])+[O]
    P6=K.mul(F,T)
    P7=K.mul(P6,[-u3,O])
    H=K.mul(base,F)
    kap=[K.mom(H[i+1:])for i in range(11)]
    dd=K.mom(K.mul(P6,K.vint(K.mul(B,A))))
    u=K.mom(K.mul(P6,K.vint([Z]+K.mul(B,A))))/ck(dd)
    qq=pro((B,[-u,O],[-u1,O],[-u2,O]))
    psi=[[K.mom(K.mul(J,P7[i+1:]))for i in range(7)]for J in (K.vint(qq),K.vint([Z]+qq))]
    x=(O+u)/2
    Y,Z1,V=[t/ck(x)for t in (y,z,v)]
    a=3*V*(Y*Y+Z1*Z1)-14*V*Y*Z1+Y*Z1*(Y+Z1)
    C=(1-Y)*a/ck(3*(3*Y-Z1))
    Iv=-V*V*(V*V-2*V*(Y+Z1)+6*Y*Z1)/12
    hy=-Y*Y/ck(4*(1-Y))
    hz=Z1*Z1*(3*Y-Z1)/ck(12*(1-Y)*(Y/3-Z1))
    hv=-Iv/ck(C)
    assert K.n(Y-3*Z1)
    ratio=[s*x*x*x for s in (hy,hz,hv)]
    R=[zero]
    for i,Ui in enumerate(Ut):
        L=pro([[-x,O]for j,x in enumerate(Ut)if j!=i])
        f=ratio[i]*(Ui-u)*val(kap,Ui)/ck(val(L,Ui))
        R=K.add(R,K.scale(L,f))
    W=K.mul(kap,[-u,O])
    cols=[K.rem([Z]*j+W,P7)for j in range(7)]
    L=list(map(list,zip(*cols)))
    sol=[solve(K,L,K.rem(K.mul(R,t),P7))for t in psi]
    errs=[r[i]for r in sol for i in (6,5)]
    return errs,(K,v,F,H,u,dd,kap,R,sol,ratio,P7,Ut)

def verify():
    O,Z=q(1),q(0)
    y,z,u1,u2,u3=q(1,3),q(2,3),q(5,9),q(-5,9),q(0)
    e,D=build(y,z,u1,u2,u3,Z,O,bool)
    K,v,F,H,u,dd,κ,R,sol,ratio,P,Ut=D
    S=scalar()
    assert [r for r in H]==K.mul(S[2],[-O,Z,O])
    assert v==q(4,7)
    assert all(not K.mom([Z]*j+H)for j in range(3))
    assert all(e)
    out=[]
    for r in sol:
        out.extend([r[6],r[5]-P[6]*r[6]])
    assert [1 if x>0 else -1 for x in out]==[-1,-1,-1,1]
    print("Exact radical-free direct chart: three causal early clocks free, all four original action signs reproduced.",flush=True)

if __name__=="__main__":verify()
