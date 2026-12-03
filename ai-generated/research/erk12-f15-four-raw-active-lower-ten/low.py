"""Actual low singleton gate with two h taps and the strict original y tap."""
from dependency import prefix
from front import front,OLDIDX,I,card,mul,val,dot,pad,ar,nz,zr,Z,O
from itertools import combinations

def moment(p,j):
    return I([Z]*j+mul([O,-O],p))
def vec(C):
    return [moment(C,j)for j in range(3)]
def combine(R,C):
    return [sum(a*p[j]for a,p in zip(R,C,strict=True))for j in range(len(C[0]))]
def acoef(F,H):
    f0,f1,f2=F
    h0,h1,h2=H
    return [f1*h2-f2*h1,f2*h0-f0*h2,f0*h1-f1*h0]
def adj(W,a):return [W[j]-a**j*W[0]for j in (1,2)]
def select(emit=False):
    A,D,q,old,mu=front()
    cards=[card(old,i)for i in range(9)]
    LP=[combine([v[i] for v in mu],cards)for i in range(6)]
    F=list(map(vec,LP[:2]))
    H=vec(cards[5]); Y=vec(cards[4])
    p=acoef(F[1],H)
    DD=p[1]*p[1]-4*p[0]*p[2]
    if emit:print("unscaled singleton quadratic",*[v.str(24)for v in p],"; discriminant",DD.str(19))
    assert DD>0
    ret=[]
    for ss in (-1,1):
        a=(-p[1]+ss*DD.sqrt())/(2*nz(p[2]))
        h1,h2=adj(H,a)
        y1,y2=adj(Y,a)
        f1,f2=adj(F[0],a)
        q1,q2=adj(F[1],a)
        tap=(f1*h2-f2*h1)/nz(y1*h2-y2*h1)
        ht=((f1-tap*y1)/nz(h1),q1/nz(h1))
        zr(q2-ht[1]*h2)
        b=(1+2*a)/3
        s1=[F[0][j]-tap*Y[j]-ht[0]*H[j]for j in range(3)]
        s2=[F[1][j]-ht[1]*H[j]for j in range(3)]
        for ww in (s1,s2):
            for j in (1,2):zr(ww[j]-a**j*ww[0])
        for c,d in combinations(old+[a,b,O],2):nz(c-d)
        nz(s1[0]);nz(s2[0])
        if emit:
            print("guarded true low singleton at",a.str(20),"requiring second raw clock",b.str(20))
            print("actual y tap",tap.str(17),"h taps",*[r.str(17)for r in ht])
            print("actual weighted lower singleton two-vector",s1[0].str(20),s2[0].str(20))
        ret.append((a,b,tap,ht))
    return ret
if __name__=="__main__":select(True)
