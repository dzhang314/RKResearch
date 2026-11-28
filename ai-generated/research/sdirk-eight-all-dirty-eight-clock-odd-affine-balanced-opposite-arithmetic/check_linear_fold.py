#!/usr/bin/env python3
"""Exact mirrored affine rows for balanced arithmetic with linear M."""
from itertools import combinations
from math import isqrt
from flint import fmpq as Q, fmpq_poly, fmpq_mpoly_ctx, fmpz_mod_mpoly_ctx, fmpz_mod_poly_ctx

C=fmpq_mpoly_ctx.get(("h","u","v"),ordering="lex")
h,u,v=C.gens()
m=1+h
cm=Q(6,7)*m*m
cc=Q(3,35)*m**4
def L4(t):
    return t**4-cm*t*t+cc
def div(p,q):
    a,b=divmod(p,q)
    assert not b
    return a
def strip(f,gs):
    assert f
    for g in gs:
        while not f.is_constant():
            d=f.gcd(g)
            if d.is_constant():
                break
            f=div(f,d)
    return f/f.leading_coefficient()
def asc(p):
    return tuple(map(int,p.degrees()))

L=L4(h)
A=h*h-Q(3,5)*m*m
R=(cm-h*h)*A+L
def data(w):
    x,y=-h+w,-h+2*w
    k=1+2*w-w*w
    d=-2+w+4*w*w-w**3
    c=4*w**3-12*w*w+3*w+2
    nx,ny=x*(A*x*x-R),y*(A*y*y-R)
    ma=div(-y*c*nx-x*d*ny,w)
    mb=div(c*nx+d*ny,w)
    kg=k*c*d
    M=2*w*w*mb*kg
    p0=(x*y,-x-y,C.constant(1))
    p1=(-h*y,h-y,C.constant(1))
    p2=(-h*x,h-x,C.constant(1))
    F=[kg*(-k*c*L*c0+2*c*L4(x)*c1+d*L4(y)*c2)
        for c0,c1,c2 in zip(p0,p1,p2)]
    T=[mb*mb*(-d*c0+2*k*d*c1+k*c*c2)
        for c0,c1,c2 in zip(p0,p1,p2)]
    gs=(w,3*w-2,k,c,d,x+h,x-h,y+h,y-h,nx,ny,ma,mb,A*ma*ma-R*mb*mb)
    return ma,mb,M,F,T,gs,x,y
a,b,E,F,T,g,x,y=data(u)
a1,b1,E1,F1,T1,g1,x1,y1=data(v)
graph=a*b1+a1*b
def ta(D,co):
    c0,_,c2=co
    return (12*m**4*(10-Q(5,3)*m)*(A*c2-D)
           +12*m*m*(10-Q(10,9)*m)*(A*c0+h*h*D)
           -35*L*((6-m)*c0+m*m*(6-Q(5,3)*m)*c2))
trace=(E1*ta(E,F)+E*ta(E1,F1),-E1*ta(C.constant(0),T)-E*ta(C.constant(0),T1))
rows=[trace]
for i in range(3):
    sgn=(-1)**i
    a0=E1*F[i]-sgn*E*F1[i]
    a1=-E1*T[i]+sgn*E*T1[i]
    if not i%2:
        a0=div(a0,u-v)
        a1=div(a1,u-v)
    rows.append((a0,a1))
gh=(h,m,L,A)
gs=(*gh,(u-v)**2,*(b0*b1 for b0,b1 in zip(g,g1)),(x+x1)*(x+y1)*(y+x1)*(y+y1))
assert all(gs)

H=fmpq_mpoly_ctx.get(("h","s","p"),ordering="lex")
hh,s,p=H.gens()
def fold(f0):
    dd=f0.to_dict()
    assert all(c==dd.get((i,k,j)) for (i,j,k),c in dd.items())
    n=max([abs(int(j)-int(k)) for i,j,k in dd]+[0])
    pow0=[H.constant(2),s]
    for _ in range(2,n+1):
        pow0.append(s*pow0[-1]-p*pow0[-2])
    out=H.constant(0)
    for (i,j,k),c0 in dd.items():
        i,j,k=int(i),int(j),int(k)
        if j==k:
            out+=c0*hh**i*p**k
        elif j>k:
            out+=c0*hh**i*p**k*pow0[j-k]
    return out
bs,bd=fold(b+b1),fold(div(b-b1,u-v))
slope_pair=bs.resultant(bd,"p")
graph=fold(strip(graph,gs))
print("graph folded",asc(graph),flush=True)
data_pol=[]
for (i,(a0,a1)),(j,(b0,b1)) in combinations(enumerate(rows),2):
    ff=a0*b1-a1*b0
    assert ff
    pp=fold(strip(ff,gs))
    data_pol.append((i,j,pp))
    print("minor",i,j,asc(pp),flush=True)
gh0=[fold(G) for G in gs if G.degrees()[1:]==(0,0)]
gsf=[fold(G) for G in gs]
projs=[]
for i,j,pp in sorted(data_pol,key=lambda row:(row[2].degrees()[2],row[2].degrees()[1])):
    rr=graph.resultant(pp,"p")
    if not rr:
        print("zero projection",i,j,flush=True)
        continue
    rr=strip(rr,[G for G in gsf if G.degrees()[2]==0])
    projs.append((i,j,rr))
    print("p projection",i,j,asc(rr),flush=True)
same=projs[0][2]
for i,j,X in projs[1:]:
    same=same.gcd(X)
    print("common p projection gcd",i,j,asc(same),flush=True)
fac=same.factor()[1]
print("exact common projection factors",[(asc(f),e) for f,e in fac],flush=True)
curves=[f for f,e in fac if f.degrees()[1]>0]
assert len(curves)==1
cur=curves[0]
assert asc(cur)==(15,10,0)
match=slope_pair.gcd(cur)
assert asc(match)==asc(cur)
print("degree-(15,10) curve is exact two-zero-slope pair-sum factor",flush=True)


# Diagnostic with proof scope: certify that the h projections named here are
# not identically zero, NOT that their algebraic roots are forbidden.
prime=10009
assert all(prime % j for j in range(2,isqrt(prime)+1))
MF=fmpz_mod_mpoly_ctx.get(("s","p"),modulus=prime,ordering="lex")
RF=fmpz_mod_poly_ctx(prime)
def at_h(X,hval):
    ans={}
    for (i,j,k),a0 in X.to_dict().items():
        ij=(int(j),int(k))
        rat=int(a0.numerator)*pow(int(a0.denominator),-1,prime)%prime
        ans[ij]=(ans.get(ij,0)+rat*pow(hval,int(i),prime))%prime
    return MF.from_dict({i:a for i,a in ans.items() if a})
def s_poly(Y):
    ans=[0]*(Y.degrees()[0]+1) if Y else []
    for (i,j),a0 in Y.to_dict().items():
        assert not int(j)
        ans[int(i)]=int(a0)
    return RF(ans)

off0,off1=(div(r,same) for _,_,r in projs[:2])
print("off-C/J operands",asc(off0),asc(off1),flush=True)
def nonzero_off():
    for hval in range(2,50):
        if not all(at_h(x,hval) for x in gh0):
            continue
        a0,a1=(s_poly(at_h(r,hval)) for r in (off0,off1))
        if not (a0.degree()==off0.degrees()[1] and a1.degree()==off1.degrees()[1]):
            continue
        if a0.gcd(a1).degree()==0:
            return hval,a0.degree(),a1.degree()
    raise AssertionError("no witness of nonzero off-curve resultant")
print("nonzero off-curve h projection mod",prime,nonzero_off(),flush=True)

def coef(x,i,j=2):
    return H.from_dict({tuple(0 if k==j else int(z) for k,z in enumerate(m)):a
             for m,a in x.to_dict().items() if int(m[j])==i})
lin=coef(bd,2)*bs-coef(bs,2)*bd
lc=coef(lin,1)
def prem(x,l,j=2):
    X=(hh,s,p)[j]
    n=int(l.degrees()[j])
    a=coef(l,n,j)
    q0=H.constant(0)
    while x and x.degrees()[j]>=n:
        i=int(x.degrees()[j])
        f=coef(x,i,j)*X**(i-n)
        q0=a*q0+f
        x=a*x-f*l
    return q0,x
for t0 in (bs,bd):
    _,r=prem(t0,lin)
    assert not divmod(r,cur)[1]
q0,r=prem(graph,lin)
assert not divmod(r,cur)[1]
ex=strip(cur.resultant(lc,"s"),gh0)
print("on C linear subresultant leading loss h factors",
          [(asc(f),e) for f,e in ex.factor()[1]],flush=True)
rootq=strip(q0,[*gh0,lc])
print("on-C regular quotient",asc(rootq),flush=True)
def nonzero_on():
    for hval in range(2,50):
        if not all(at_h(g,hval) for g in gh0):
            continue
        C0=s_poly(at_h(cur,hval))
        lc0=s_poly(at_h(lc,hval))
        Q0=at_h(rootq,hval)
        if not (C0.degree()==cur.degrees()[1] and Q0.degrees()[1]==rootq.degrees()[2]):
            continue
        if C0.gcd(lc0).degree()>0:
            continue
        for i,j,d0 in data_pol:
            U=at_h(d0,hval)
            if U.degrees()[1]!=d0.degrees()[2]:
                continue
            P0=s_poly(Q0.resultant(U,"p"))
            if P0 and C0.gcd(P0).degree()==0:
                return hval,(i,j),C0.degree(),P0.degree()
    raise AssertionError("no witness of nonzero on-curve regular resultant")
print("nonzero on-curve regular h projection mod",prime,nonzero_on(),flush=True)
