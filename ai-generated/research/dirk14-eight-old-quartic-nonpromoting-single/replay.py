#!/usr/bin/env python3
"""Actual new P4 old bank with rank-one null restore, both eighth-clock embeddings."""
import sys
from functools import cache
from hashlib import sha256
from itertools import combinations_with_replacement, product
from math import prod
from pathlib import Path
from sympy import QQ, Rational as Q, sqrt
from sympy.polys.rings import ring

ROOT=Path(__file__).resolve().parents[1]
for name,digest in (
    ("dirk14-seven-old-nonpromoting-double","a5c00e39224c35b5e95b4cb846f0fb805535a21e9c08ace507e08d3b719c9f20"),
    ("dirk14-nine-old-latest-clean-restore","aa7b8f666b9e1f9e8dedbb52aab77e2d35c5a66c94800c335c5238a91e6eaf3e"),
):
    folder=ROOT/name
    manifest=(folder/"SHA256SUMS").read_bytes()
    assert sha256(manifest).hexdigest()==digest
    for line in manifest.decode().splitlines():
        h,f=line.split(maxsplit=1)
        assert sha256((folder/f).read_bytes()).hexdigest()==h
sys.path.insert(0,str(ROOT/"dirk14-seven-old-nonpromoting-double"))
from old import actual as seven, core, rank, parts

e=seven()
K=e.K
o,i=K.zero,K.one
beta=K.from_sympy(sqrt(2)/4)
S,X=ring("x",K)
sig=S.from_dict(e.sig0.to_dict())
F=S.from_dict(e.F0.to_dict())
curve,rem=divmod(sig,beta*(X-1))
assert not rem and curve.degree()==4
def ev(p,x,one):
    return sum((u*(x**k if k else one) for (k,),u in p.items()),one-one)

dirty=(1,2,3,4,6)
features=[[e.c[j]**k for k in range(4)]+[e.h[j]] for j in dirty]
qcoef=core.solved(features,[ev(F,e.c[j],i)/e.h[j] for j in dirty],bool,lambda _:0)
q3=sum(qcoef[k]*X**k for k in range(4))
Ffit=F-curve*(q3+qcoef[4]*curve)
factor=X*(X-e.a)*(X-i/4)*(X-i/2)*(X-3*i/4)*(X-e.t)
P,res=divmod(Ffit,factor)
assert not res and P.degree()==2
pc,pb,pa=[P[(j,)] for j in range(3)]
q=lambda x:K.from_sympy(Q(x))
assert pa==q(Q(6008688,323663))+q(Q(7288932,323663))*K.from_sympy(sqrt(2))
assert pb==-q(Q(3860714,323663))-q(Q(7979230,323663))*K.from_sympy(sqrt(2))
assert pc==-q(Q(3875027,1941978))+q(Q(5417855,970989))*K.from_sympy(sqrt(2))
show=K.to_sympy
test=lambda x:show(ev(P,K.from_sympy(Q(x)),i))
for lo,hi in [(Q(15,100),Q(16,100)),(Q(77,100),Q(79,100))]:
    assert (test(lo)*test(hi)).is_negative
disc=show(pb*pb-4*pa*pc)
assert disc.is_positive
print("The actual grade-seven fit leaves a simple degree-two eighth-clock equation; two separated real brackets.")

def build(sign):
    xx=(-show(pb)+sign*sqrt(disc))/(2*show(pa))
    lo,hi=(Q(15,100),Q(16,100)) if sign<0 else (Q(77,100),Q(79,100))
    # Exact algebraic comparisons on the chosen radical, not a numerical nroots selection.
    assert bool(lo<xx<hi)
    L=QQ.algebraic_field(sqrt(2),xx)
    zz,oo= L.zero,L.one
    move=cache(lambda x:L.from_sympy(show(x)))
    QF=lambda x:L.from_sympy(Q(x))
    z=L.from_sympy(xx)
    a=move(e.a)
    t=move(e.t)
    R,Y=ring("x",L)
    conv=lambda p:R.from_dict({j:move(u) for j,u in p.items()})
    J=lambda p:R.from_dict({(k+1,):u/(k+1) for (k,),u in p.items()})
    sample=lambda p,x:ev(p,x,oo)
    s=conv(sig);F0=conv(F);hv=conv(curve)
    assert not sample(conv(P),z) and sample(conv(P.diff(X)),z)
    c=[*map(move,e.c),z]
    h=[*map(move,e.h),sample(hv,z)]
    A=[list(map(move,row)) for row in e.A]
    _,_,_,TT,RR=core.head(QF)
    T=[R.from_dense(list(reversed(row))) for row in TT]
    RS=[R.from_dense(list(reversed(row))) for row in RR]
    assert len(set(c))==7 and z not in (a,QF(2)) and all(h[j] for j in (*dirty,7))
    wh7=[sum(q*x*x*v for q,x,v in zip(row,c,h)) for row in A]
    data=[[c[j]**k for k in range(4)]+[h[j]] for j in dirty]
    ff=core.solved(data,[wh7[j]/h[j] for j in dirty],bool,lambda _:0)
    f3=R.from_dense(list(reversed(ff[:4])))
    desired=[z**(j+1)/(j+1)+h[-1]*sample(T[j],z) for j in range(5)]
    desired+=[h[-1]*sample(RS[j],z) for j in range(2)]
    desired +=[h[-1]*(sample(f3,z)+ff[4]*h[-1])]
    vec=core.feat(c,h,4,2)
    A.append(core.solved(core.transpose(vec),desired,bool,lambda _:0))
    D=core.transpose([core.solved(vec,[oo if j==k else zz for j in range(8)],bool,lambda _:0)[:5]
                      for k in range(8)])
    dec=lambda v:R.from_dense(list(reversed([sum(x*y for x,y in zip(row,v)) for row in D])))
    evalp=lambda p,xs:[sample(p,x) for x in xs]
    assert rank(vec)==8 and rank(core.feat(c,h,5,1))==7
    assert all(dec(evalp(Y**j,c))==Y**j for j in range(5))
    assert all(dec([h0*x**j for h0,x in zip(h,c)])==R.zero for j in range(3))
    for j in (0,5):
        for k in range(8):
            ek=[oo if l==k else zz for l in range(8)]
            assert sample(dec(ek),c[j])==(oo if j==k else zz)
            assert sample(J(dec(ek)),c[j])==(A[j]+[zz]*(7-j))[k]
    for j,(x,hh,row) in enumerate(zip(c,h,A)):
        assert len(row)==j+1 and sum(row,zz)==x
        for k in range(5):
            assert sum(u*t0**k for u,t0 in zip(row,c))==x**(k+1)/(k+1)+hh*sample(T[k],x)
        for k in range(2):
            assert sum(u*t0**k*v for u,t0,v in zip(row,c,h))==hh*sample(RS[k],x)
        assert sum(u*t0**2*v for u,t0,v in zip(row,c,h))==hh*(sample(f3,x)+ff[4]*hh)
    assert Y**5-dec(evalp(Y**5,c))==s
    assert evalp(s,c)==[move(beta)*(x-1)*v for x,v in zip(c,h)]
    assert F0==J(s)==(Y*(Y-1))**2*(Y-a)**2/6
    assert sample(F0,a)==sample(s,a)==zz
    b=QF(2)
    assert b not in c+[a] and sample(s,b)
    d1=QF("1/10");d2=sample(F0,b)/sample(s,b);tap=QF("1/7")
    assert d1 and d2 and tap
    late=[[d1],[tap,d2]]
    allc=c+[a,b]
    for j,(x,nrow) in enumerate(zip((a,b),late)):
        row=[]
        for k in range(8):
            p=dec([oo if k==l else zz for l in range(8)])
            row.append(sample(J(p),x)-sum(y*sample(p,u) for y,u in zip(nrow,(a,b))))
        A.append(row+nrow)
        assert len(A[-1])==9+j
        assert sum(A[-1],zz)==x
        assert sum(y*sample(s,u) for y,u in zip(nrow,(a,b)))==sample(F0,x)
    assert rank([[(x**j) for j in range(6)]+[xv, x*xv] for x,xv in zip(c+[a],h+[zz])])==7

    levels=[[]];gam=[];acts=[];errs=[[] for _ in range(9)];u6=[];u7=[];u8=[]
    for n in range(1,9):
        levels.append([])
        for par in parts(n-1):
            ls=[combinations_with_replacement(levels[k],par.count(k)) for k in sorted(set(par))]
            for sets in product(*ls):
                kids=[j for group in sets for j in group]
                gamma=n*prod(gam[j] for j in kids)
                pr=Y**(n-1)*(QF(n)/gamma)
                v=[prod((acts[k][j] for k in kids),start=oo) for j in range(10)]
                resid=pr-dec(v[:8])
                err=[x-y for x,y in zip(v,evalp(pr,allc))]
                errs[n].append(err[:8])
                if n<=5:assert resid==R.zero
                if n<=7 or (n==8 and max(par,default=0)<=6):
                    assert err[0]==err[5]==err[8]==err[9]==zz
                    assert not resid.rem(Y*(Y-1))
                if n==6:u6.append(resid)
                if n<=7:u7.append(resid)
                if n<=8 and max(par,default=0)<=6:u8.append(resid)
                levels[n].append(len(gam));gam.append(gamma)
                acts.append([sum(y*z for y,z in zip(row,v)) for row in A])
    assert len(gam)==200
    up=lambda a,n:rank([[p.get((j,),zz) for j in range(n+1)] for p in a])
    f5=sum(errs[:6],[]);f6=f5+errs[6];f7=f6+errs[7]
    hp=lambda a:[[v*x**j for x,v in zip(c,h)] for j in range(a+1)]
    assert rank(f5)==rank(f5+hp(1))==2
    assert rank(f6)==rank(f6+hp(2))==3
    assert rank(f7)==rank(f7+hp(3)+[[v*v for v in h]])==5
    assert up([s]+u6,5)==up(u6,5)==1
    assert up(u7,6)==4 and up(u8,7)==6
    assert up(u7+[s,(Y*F0).diff(Y)],6)==4 and all(sample(p,a)==zz for p in (s,(Y*F0).diff(Y)))
    counter=Y**2*s-prod((Y-x for x in set(c)),start=R.one)
    assert counter.degree()<=6 and sample(counter,a) and up(u7+[counter],6)==4
    print("Exact physical eight-old plus two-forward inlet",sign,": all 200 rooted old/new profiles; true F5/F6/F7 2/3/5 and Z6/Z7/shallow Z8 1/4/6.")
    print("P4+F6 invertible; P5+F5 remains genuinely singular; one doubly null scalar restore, with next restore pivot live.")
    return L,z,a,c,h,A,D,u7,u8,s,F0,counter

if __name__=="__main__":
    for sign in (-1,1):
        build(sign)
