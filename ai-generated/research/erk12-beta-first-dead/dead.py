"""Exact guards and literal first-dead transfer for the positive flat checkpoint."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'erk12-beta-signed-family-pole'))
from pole import *
from real_audit import choose,tree,head,oldhead,T3,T4,TT,size

DEAD=Q(3,20);LATE=[Q(-3),Q(4,5)]
C0=list(map(Q,[
 "0.379468069241428598630529832799828195602831952575708538233090864823902329469972895837400807040195449102803",
 "0.277231699634322277687499458814820629154307756198354012130804231337398714835006261957176847078097493322762"]))

def resid(f,y):
    I0=ip(f)
    K=add(I0,sc(J,-ev(I0,E)/ev(J,E)))
    return add(K,sc(P6,-ev(K,y)/ev(P6,y)))

def system(y,z):
    f=nod([0,E,y])
    return [ev(resid(p,y),z)/(z-y)for p in (f,[0]+f)]

def go():
    box=[I(c-RAD,c+RAD)for c in C0]
    C=system(*[D(c,[int(i==j)for j in range(2)])for i,c in enumerate(C0)])
    B=system(*[D(c,[int(i==j)for j in range(2)])for i,c in enumerate(box)])
    a,b=map(mid,C[0].g);c,d=map(mid,C[1].g)
    M=[[d/(a*d-b*c),-b/(a*d-b*c)],[-c/(a*d-b*c),a/(a*d-b*c)]]
    err=max(mag(sum(a*x.v for a,x in zip(row,C,strict=True)))for row in M)
    contraction=max(sum(mag(int(i==j)-sum(a*x.g[j]for a,x in zip(row,B,strict=True)))for j in range(2))for i,row in enumerate(M))
    assert err<RAD/(1<<80) and contraction<Q(1,1<<175)
    print('Exact rational first-dead 2x2 contraction; center ratio <2^-80 and derivative norm <2^-175.',flush=True)
    return box

def fourth_dead(y,z):
    f=nod([0,E,y,z])
    return qmon(resid(f,y),nod([y,z]))

def fixture():
    exact_moments()
    y,z=go();R4=fourth_dead(y,z)
    WB=(Q(74829,100000),Q(74831,100000))
    assert I.box(ev(derivative(R4),I(*WB))).sign()
    w=ibro(R4,*WB)
    fixed=[y,z,w]+list(map(I,LATE))
    r0=[bracket(T5,a,b)for a,b in INIT]
    r=sorted(r0+[I(S),I(E)],key=lambda v:v.lo)
    assert clean(r+fixed+[I(0),I(DEAD)])
    assert all(I.box(atnode(N7,t,nu)).sign()==1 for t in r0+[I(S)])
    ref=[I(1)if t.lo<=E<=t.hi else atnode(N7,t,nu)/(t-E)**2 for t in r]
    B5=nod(fixed)
    bc=[ev(B5,t)for t in r];assert all(v.sign()==1 for v in bc)
    cof=[cif(N7,t)for t in r]
    j=[ev(p,t)for p,t in zip(cof,r,strict=True)]
    o=[1/(l*b*v*v)for l,b,v in zip(ref,bc,j,strict=True)]
    xi=sum(a*t for a,t in zip(o,r,strict=True))/sum(o)
    kap=1/sum(a*(t-xi)**2 for a,t in zip(o,r,strict=True))
    assert kap.sign()==1 and clean(r+[xi])
    V=[I(0)]*7
    for a,p,t in zip(o,cof,r,strict=True):
        V=add(V,sc(p,kap*a*(t-xi)))
    # Exact normalization: leading coefficients c6=0,c5=1.
    V=V[:5]+[1]
    lo=[(a.hi,b.lo)for a,b in zip(r,r[1:])if (a-xi).sign()==(b-xi).sign()]
    assert len(lo)==5
    tail=[ibro(V,a,b,136)for a,b in lo]
    c=fixed+tail;assert clean(c+[I(0),I(DEAD),xi]+r)
    assert all(I.box(ev(P6,v)).sign()for v in c)
    N=mul(B5,V)
    p=[-kap*(v-E)**2*(v-xi)/(ev(N7,v)*ev(derivative(N),v))for v in c]
    assert len(p)==10 and all(v.sign()for v in p)
    fam=family()
    print('Guarded paid ingress:',*[str(a.show())for a in fixed],
          '; five last ordinary roots:',*[v.show()for v in tail],flush=True)
    print('Exact physical family block negative definite, x=3/20 has exactly zero output; other paid weights nonzero.',flush=True)
    return y,z,w,c,p

def audit():
    y,z,w,C,weights=fixture()
    E0=I(E);x=I(DEAD)
    ee=s.Rational(E.numerator,E.denominator)
    A=[[I(Q(str(a)))for a in row]for row in oldhead(ee)]
    B=[I(Q(str(a)))for a in head(ee)[6][:5]]
    V=tree(A,TT)
    def power(t,c):return c**size(t)/size(t)
    def tap(row,v):return sum(a*b for a,b in zip(row,v))
    def h(c):return ev(P6,c)/(c-E)
    def J0(c):return ev(J,c)/ev(J,E)
    def solve(T,target,n):return choose([V[t]for t in T],[target(t)for t in T],n)
    A.append(solve(T3,lambda t:power(t,x),4));V=tree(A,TT)
    P0=ev(P6,E)
    coef={t:(tap(A[7],V[t])-power(t,E0))/P0 for t in T4}
    A.append(solve(T4,lambda t:power(t,y)+h(y)*coef[t],6));V=tree(A,TT)
    a={t:tap(B,V[t])-power(t,E0)for t in TT}
    L={t:linterp(E0,y,(tap(A[7],V[t])-power(t,E0)-a[t])/P0,
                     (tap(A[9],V[t])-power(t,y)-a[t]*J0(y))/h(y))for t in TT}
    for rank,c in ((8,z),(9,w)):
        A.append(solve(TT,lambda t:power(t,c)+a[t]*J0(c)+h(c)*ev(L[t],c),rank))
        V=tree(A,TT)
    assert len(A)==12
    for i,c in enumerate(C[3:],12):
        A.append(solve(TT,lambda t:power(t,c)+a[t]*J0(c)+h(c)*ev(L[t],c),10)+[I(0)]*(i-12))
    assert len(A)==19 and all(len(row)==i for i,row in enumerate(A))
    actual=[sum(row,I(0))for row in A]
    p=[I(Q0),I(0),I(0),I(0)]+list(map(I,family()))+[I(0)]+weights
    assert len(p)==19
    d=6*sum(m*tap(row,[c**5 for c in actual])for m,row in zip(p,A,strict=True))-Q(1,56)
    assert Q('-0.000606517')<d.lo<=d.hi<Q('-0.000606515')
    ayx=A[9][8]
    gamma=ayx/((y-E)*h(y))
    assert ayx.sign()==1 and gamma.sign()
    print('Outward literal first paid transfer A[y,x]=',ayx.show(),
          '; genuine real size-seven failure',d.show(),flush=True)
if __name__=='__main__':audit()
