"""Exact rational checks for the anchored identities and literal gap taps."""
from fractions import Fraction as Q
from itertools import product
import sys
mode=sys.argv[1]
assert mode in ("fast","direct")

def add(a,b):
    z=[Q(0)]*max(len(a),len(b))
    for i,v in enumerate(a):z[i]+=v
    for i,v in enumerate(b):z[i]+=v
    return tuple(z)
def sc(a,s):return tuple(v*s for v in a)
def sub(a,b):return add(a,sc(b,-1))
def mul(a,b):
    z=[Q(0)]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
        for j,r in enumerate(b):z[i+j]+=v*r
    return tuple(z)
def I(a):return (Q(0),)+tuple(v/Q(i+1) for i,v in enumerate(a))
def ev(a,x):
    if mode=="direct":return sum(v*x**i for i,v in enumerate(a))
    r=Q(0)
    for v in a[::-1]: r=r*x+v
    return r
def monoroots(*xs):
    out=(Q(1),)
    for x in xs:out=mul(out,(-x,Q(1)))
    return out

scalar=new=0
for s0,t0 in product(range(-5,6),repeat=2):
    s,t=Q(s0),Q(t0)
    if s*t==0 or s==t or s+t==0 or t==2*s or s==2*t:continue
    d=s*s-4*s*t+t*t
    if d==0:continue
    y=-s*t*(s+t)/d
    if y in (0,s,t):continue
    p3=monoroots(Q(0),s,t);p4=mul(p3,(-y,Q(1)))
    varphi=I(p3);psi=I(varphi)
    if ev(varphi,y)==0:continue
    S,T=ev(psi,s)/ev(varphi,s),ev(psi,t)/ev(varphi,t)
    if mode=="fast":
        slope=(T-S)/(t-s); L=(S-s*slope,slope)
    else:
        ls=(t/(t-s),-1/(t-s));lt=(-s/(t-s),1/(t-s))
        L=add(sc(ls,S),sc(lt,T));slope=L[1]
    assert ev(L,y)*ev(varphi,y)==ev(psi,y)
    assert 1-slope==6*(s-t)**2/(5*(t-2*s)*(2*t-s))!=0
    z=(L[0]+y)/(1-slope)
    alpha=add(L,(y,Q(-1)))
    assert ev(alpha,z)==0
    if mode=="fast":
        C=sub(psi,mul(L,varphi))
        fac=mul((Q(0),Q(1)),p4)
        assert C[-1]!=0 and C==sc(fac,C[-1])
    else:
        eps=Q(1,20)-slope/Q(4)
        assert eps!=0
        Xp4=monoroots(Q(0),Q(0),s,t,y)
        for q in (Q(-7),Q(-3),Q(1,2),Q(7),Q(11),Q(19)):
            assert ev(psi,q)-ev(L,q)*ev(varphi,q)==eps*ev(Xp4,q)
    assert I(p4)==sub(mul((-y,Q(1)),varphi),psi)
    if z not in (0,s,t,y):
        assert ev(I(p4),z)!=0
        new+=1
    scalar+=1
assert scalar and new
print(f"{scalar} exact anchored real-clock controls, including {new} new nonzero carrier root obstructions.")

def mv(M,v):return [sum(a*b for a,b in zip(r,v,strict=True)) for r in M]
def comm(M,z,v):
    n=len(z)
    if mode=="fast":
        Tv=mv(M,v)
        return [z[k]*Tv[k]-mv(M,[a*b for a,b in zip(z,v,strict=True)])[k]-mv(M,Tv)[k] for k in range(n)]
    C=[[(z[i]-z[j])*M[i][j]-sum(M[i][k]*M[k][j] for k in range(n))
         for j in range(n)] for i in range(n)]
    return mv(C,v)

tests=0
for z,y,e,nu,a,b in product((Q(-3),Q(0),Q(2)),(Q(-2),Q(1),Q(4)),(Q(-7),Q(7)),
                           (Q(-2),Q(0),Q(3)),(Q(-3),Q(5)),(Q(-4),Q(7))):
    d=z-y
    if not d:continue
    u=z+d
    if not u or e==u:continue
    M=[[d,0,0],[a,0,0],[b,a,nu]]
    P=[0,3,5]
    H=[2,-3,4]
    clocks=[z,u,e]
    assert comm(M,clocks,P)[1]==0
    assert comm(M,clocks,H)[0]==-d*d*H[0]
    assert comm(M,clocks,H)[1]==(u-z-d)*a*H[0]
    if not nu:
        assert comm(M,clocks,P)[2]==(e-u)*a*P[1]
        N=[[d,0,0],[a,0,0],[b,0,0]]
        assert comm(N,clocks,H)[2]==(e-u)*b*H[0]
    # Exterior zero gap after the fourth: first nonzero TP and zero KP.
    if z!=0:
        N=[[d,0,0],[a,0,0],[b,a,-u]]
        P=[0,3,0];zz=[z,u,0]
        TP=mv(N,P)
        assert comm(N,zz,P)[2]==0 and TP[:2]==[0,0] and TP[2]!=0
        assert comm(N,zz,TP)[2]==-u*u*TP[2]!=0
    # Uncharged possible head gap at the earlier third itself, with delta=0.
    N=[[0,0],[a,0]]
    assert comm(N,[z,u],[2,-3])[1]==(u-z)*a*2!=0
    tests+=1
print(f"{tests} signed chronological controls: zero-U gap, charged fourth rescue, exact two fifth taps, and the off-carrier unit stop.")
