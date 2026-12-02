"""Control the original seven slots and singular homogeneous transport without Lean."""
from itertools import product,combinations
from math import factorial,prod
from random import Random
from functools import lru_cache

def true_word(g,mask,j=0):
    if not mask:return 40320//factorial(j+1)
    tag=mask[0];ws=mask[1:]
    if tag is None:return true_word(g,ws,j+1)-g*true_word(g,ws,j)
    x,z=tag;return (j+1)*z*true_word(g,ws,j+1)-x*true_word(g,ws,j)

def grafts(g,mask):
    terms=[(1,1,1)]
    for tag in mask:
        if tag is None:
            terms=[new for n,r,v in terms for new in [(n+1,n*r,v),(n,r,-g*v)]]
        else:
            x,z=tag
            terms=[new for n,r,v in terms for new in [(n+1,r,v*z),(n,r,-v*x)]]
    return sum((40320//(n*r))*v for n,r,v in terms)

def tensors(t,pts):return sum(v*prod(p[(m>>j)&1] for j,p in enumerate(pts)) for m,v in enumerate(t))
def lines(f,u,m):
    v,z=u
    return ((-f[0]*v-f[1]*z)%m,(f[2]*v+f[3]*z)%m)
def affine(f,points,m):
    f=f[:];f[0]=-tensors(f,[(1,x) for x in points])+f[0]
    return [v%m for v in f]
def cube(f,lis,m):
    c=[0]*4
    for bits in product(range(2),repeat=3):
        vals=[lis[j][b] for j,b in enumerate(bits)]
        c[sum(bits)]+=tensors(f,vals)
    return [z%m for z in c]
def Bdet(f,h):
   B=[[0]*3 for _ in range(3)]
   for i,j in combinations(range(4),2):
       z=f[j]*h[i]-h[j]*f[i]
       for k in range(j-i):B[j-1-k][i+k]+=z
   a,b,c=B[0];d,e,f=B[1];j,k,l=B[2]
   return a*(e*l-f*k)-b*(d*l-f*j)+c*(d*k-e*j)

def main():
    shapes=set()
    for a,k,l,d in combinations(range(1,7),4):
        for e,t in [((a,),(l,)),((a,),(d,)),((k,),(d,)),((a,),(l,d)),((a,k),(d,))]:
            for v in [((),()),(e,()),((),t),(e,t)]:shapes.add(v)
    assert len(shapes)==51
    for s,(e,t) in enumerate(sorted(shapes)):
        for g in [-3,0,2,5]:
            shifts=[((i+s)%7-3,(4*i+s)%5-2) for i in range(len(e)+len(t))]
            schedule=dict(zip(e,shifts));schedule.update(dict(zip((j-1 for j in t),shifts[len(e):])))
            marked=tuple(schedule.get(i) for i in range(7))
            assert true_word(g,marked)==grafts(g,marked)
    print('51 genuine mark masks; 204 original-factorial comparisons')
    rand=Random(23013);controls=singular=equal=lostlead=0
    for m in [4,8,15,49,101]:
        rr=lambda:rand.randrange(m)
        for n in range(240):
            x,y,z,w=[rr() for _ in range(4)]
            u=((1,0),(0,1))
            f=affine([rr() for _ in range(4)],(x,z),m)
            g=affine([rr() for _ in range(4)],(x,w),m)
            h=affine([rr() for _ in range(4)],(y,w),m)
            if n%5==0:f=[0]*4
            if n%11==0:g=[0]*4
            if n%17==0:h=[0]*4
            V=affine([rr() for _ in range(8)],(x,z,w),m)
            W=affine([rr() for _ in range(8)],(x,y,w),m)
            # Pairs are (z,x), and the common finite input is (1,x).
            def mv(t,p):
                sz,sx=p;neg,den=lines(t,(sz,sx),m);return (den,neg)
            t=tuple(mv(f,p) for p in u);v=tuple(mv(g,p) for p in u)
            ht=(h[0],h[2],h[1],h[3]);b=tuple(mv(ht,p) for p in v)
            def loc(v):return tuple((i+x*j)%m for i,j in zip(*v))
            assert all((num-den*cp)%m==0 for (den,num),cp in [(loc(t),z),(loc(v),w),(loc(b),y)])
            P,Q=cube(V,(u,t,v),m),cube(W,(u,b,v),m)
            assert sum(a*x**i for i,a in enumerate(P))%m==sum(a*x**i for i,a in enumerate(Q))%m==0
            assert Bdet(P,Q)%m==0
            controls+=1;singular+=any(loc(i)==(0,0) for i in (b,t,v))
            equal+=len({x,y,z,w})<4;lostlead+=P[-1]*Q[-1]%m==0
    assert min(singular,equal,lostlead)>0
    print('1200 original incidence controls across 5 rings; zero moving pairs',singular,
          'repeated finite labels',equal,'lost padded leading product',lostlead)
if __name__=='__main__':main()
