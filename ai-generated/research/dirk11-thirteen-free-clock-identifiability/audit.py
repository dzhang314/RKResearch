"""Audit coefficient recovery, rank-two characteristic identities and the involution."""
from math import factorial
from pathlib import Path
import json

HERE=Path(__file__).resolve().parent
TOWER=HERE.parent/"dirk11-thirteen-k3-algebraic-tower"

def audit(seed):
    p=seed["prime"]
    name="p331-e256-tied.json" if p==331 else f"p{p}-e256.json"
    lit=json.loads((TOWER/"literals"/name).read_text())
    A=[[a%p for a in row] for row in lit["A"]]; b=[w%p for w in lit["b"]]
    c=[sum(row)%p for row in A]; inv=lambda t:pow(t,-1,p)
    assert c==[v%p for v in lit["c"]]
    gamma=c[4]; z=(1-c[8])%p; y=c[2]*inv(gamma)%p; x=c[3]*inv(gamma)%p
    assert c[1]==gamma and z==seed['z']%p
    assert [(1-c[i])*inv(z)%p for i in (11,10,9)]==[v%p for v in seed['old']]
    assert x==seed['x']%p and y==seed['y']%p and (10*x-6)**2%p==6
    ghost=(2,3,5,6,7)
    q=[A[i][1]*inv(A[2][1])%p if i in ghost else 0 for i in range(13)]
    e=[int(i==1) for i in range(13)]
    dy=lambda t:(y*inv(2)+y*y*inv(6*(t-y)))%p
    lam=lambda t:-y**3*inv(6*t*(t-y))%p
    assert all((A[i][1]-gamma*(lam(1)*q[i]+e[i]*inv(2)))%p==0 for i in range(13))
    def action(B,v):
        return [sum(z*x for z,x in zip(row,v))%p for row in B]
    def obs(B,v,k):
        for _ in range(k):v=action(B,v)
        return sum(w*a for w,a in zip(b,v))%p
    assert all(obs(A,e,k)==0 for k in range(8))
    assert all(obs(A,q,k)==0 for k in range(7))
    Q=obs(A,q,7); slope=(-gamma**4*y**3*Q*inv(6))%p
    if p==331:assert Q==11 and slope==49
    def matrix(t):
        return [[(A[i][j]+gamma*q[i]*((dy(t)-dy(1))*(int(j==2)-int(j==0))+
                                      (lam(t)-lam(1))*(int(j==1)-int(j==0)))+
                  gamma*(t-1)*inv(2)*e[i]*(int(j==1)+int(j==0)))%p for j in range(13)]
                for i in range(13)]
    def C(B):return obs(B,[1]*13,11)
    def B(Bm):return obs(Bm,[pow(sum(row)%p,3,p) for row in Bm],8)
    b1=B(A); c1=C(A); f=lambda t:(t-y+y*y*inv(3*(t-y)))%p
    def trace(Bm):
        v=[1]*13;out=[]
        # Two 13-stage stability functions coincide over a field if their
        # Taylor coefficients agree through degree 26 (cross multiplication).
        for _ in range(26):
            out.append(sum(w*a for w,a in zip(b,v))%p)
            v=action(Bm,v)
        return out
    n=0
    for t in (1,2,3,x,2*y*inv(3)%p):
        if t in (0,y):continue
        tstar=(y+y*y*inv(3*(t-y)))%p
        mat=matrix(t)
        assert B(mat)==(b1+slope*(t-1))%p
        assert C(mat)==(c1+slope*inv(4)*(f(t)-f(1)))%p
        if tstar and tstar!=y:
            mate=matrix(tstar)
            assert trace(mat)==trace(mate)
            if slope and t!=tstar:assert B(mat)!=B(mate)
            n+=1
    opt=None
    if slope:
        opt=(1+(6*inv(factorial(12))-b1)*inv(slope))%p
        if opt not in (0,y):assert B(matrix(opt))==6*inv(factorial(12))%p
    if p==331:
        assert (b1,c1,opt)==(324,304,215) and opt not in (0,y)
    print(f"{p}: Q={Q}, B(1)={b1}, moving slope={slope}, scalar C(1)={c1}; "
          f"{n} full stability pairs; one-test exact eta={opt}")

for seed in json.loads((TOWER/"scalars.json").read_text()):
    audit(seed)
