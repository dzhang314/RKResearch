#!/usr/bin/env python3
"""Exact all-projective obstruction for c=1/2 and f=2; no division at reduction."""
from inverse_chart import *
from math import lcm
from sympy import QQ, Poly, symbols
from sympy.polys.fields import field
def exact_matrices():
    c,f=F(1,2),F(2)
    K,R,t=field('R tau',QQ)
    P=[t,-c+(delta(c)-1)/c*t,1]
    G,De,SN,PN,K1,Dh,Dt,W=linear_head(c,P,f,R)
    x,y=symbols('R tau')
    pol=lambda e:Poly(e.as_expr(),x,y)
    L=lcm(*(int(a.q) for p in [De,SN,PN]for a in pol(p).coeffs()))
    assert L==256
    root=pol(40960*G/R)
    assert root.as_expr()==pol(G/R).clear_denoms()[1].primitive()[1].as_expr()
    hd=pol(((L*SN)**2-4*(L*PN)*(L*De))/(R*R))
    ta=pol(Dt/(336**2))
    inn=pol(16*((c-(delta(c)-1)/c*t)**2-4*t))
    ds=[root,hd,ta,inn]
    assert [p.degree_list()for p in ds]==[(4,3),(4,4),(4,0),(0,2)]
    assert all(all(v.is_Integer for v in p.coeffs())for p in ds)
    assert ta.as_expr()==Poly((3*x-2)*(75*x**3-60*x*x+7*x-8),x,y).as_expr()
    return ds
def coeff_array(P):
    m,n=P.degree_list()
    return [[int(P.nth(i,j))for j in range(n+1)]for i in range(m+1)]
def hom_eval(ds,u,v,m):
    a,b=u; c,d=v
    n,h=len(ds)-1,len(ds[0])-1
    return sum(q*pow(a,j,m)*pow(b,n-j,m)*pow(c,k,m)*pow(d,h-k,m)
               for j,r in enumerate(ds) for k,q in enumerate(r))%m
def projective(mod,p):
    return [(i,1)for i in range(mod)]+[(1,j)for j in range(0,mod,p)]
def lifts(u,old,p):
    x,y=u
    if y==1:return [(x+old*j,1)for j in range(p)]
    assert x==1 and y%p==0
    return [(1,y+old*j)for j in range(p)]
def cells(polys,p,k,layers):
    m=p**k
    squares=set((a*a)%m for a in range(m))
    if k==1:
       states=[(u,v)for u in projective(m,p)for v in projective(m,p)]
    else:
       states=[(u1,v1)for u,v in layers for u1 in lifts(u,m//p,p)for v1 in lifts(v,m//p,p)]
    return [(u,v)for u,v in states if hom_eval(polys[0],u,v,m)==0 and
           all(hom_eval(z,u,v,m)in squares for z in polys[1:])]
def valuation_reduction(polys):
    from sympy import ZZ
    u,t=symbols("u t")
    ev=lambda A:sum(a*u**(len(A)-1-i)*(3*t)**j for i,row in enumerate(A)for j,a in enumerate(row))
    C,H,T,I=map(ev,polys)
    res=lambda P,m:sum(int(a)%m*t**i for (i,),a in Poly(P,t,domain=ZZ).terms())
    U=195+306*t+270*t*t+162*t**3
    assert C.diff(u).subs({u:0,t:0})%3==2
    assert res(C.subs(u,U),729)==0
    assert res(H.subs(u,U),729)==486*t**3
    assert res(T.subs(u,U),81)==54+27*t
    for t0 in (0,2):
       assert not any(z*z%81==27*(t0+2)%81 for z in range(81))
    assert not any(z*z%729==486 for z in range(729))
    print("short valuation: u = 195+306t+270t^2+162t^3 mod729, tail = 27(t+2) mod81, head = 486t^3 mod729")

def radius():
    # v of values, offset in the v>=N+offset of differences.
    def mul(a,b):return a[0]+b[0],min(a[0]+b[1],a[1]+b[0])
    def add(a,b):return min(a[0],b[0]),min(a[1],b[1])
    def scale(a,x):return a[0]+x,a[1]+x
    c=f=(0,0); v=(0,0); norm=(0,0)
    gamma=(-5,-6); gamma_inv=(5,gamma[1]-2*gamma[0])
    U=mul(v,(-1,-2))
    W=mul(mul((-3,-3),(-3,-3)),gamma_inv)
    Fp=mul(U,f); Fd=mul(W,f)
    assert Fp==Fd==U==W==(-1,-2)
    m=(-2,-2)
    j=scale(Fd,-2)
    K=add(mul(Fd,m),j)
    np=mul(K,K)
    Ktilde=mul(K,np)
    anum=mul(j,W)
    C=mul(Ktilde,anum)
    H=mul(np,np)
    synth=mul(U,W)
    T=scale(mul(synth,synth),-2)
    I=(0,0)
    bds=[C,H,T,I]
    assert [v[1]for v in bds]==[-14,-13,-7,0]
    assert all(20+v[1]>=6 for v in bds)
    print("coefficient difference valuation losses, C/H/T/I:", [v[1]for v in bds], "=> open congruence box 3^20")

def main():
    polys=list(map(coeff_array,exact_matrices()))
    print("ascending rows R, columns tau")
    for tag,pol in zip(["C","H","T","I"],polys):
       print(tag,pol)
    N=[]
    for k in range(1,7):
       N=cells(polys,3,k,N)
       assert len(N)==[2,3,9,9,18,0][k-1]
       print("3^%d cells"%k,len(N),N)
    valuation_reduction(polys)
    radius()
    print("no regular Q3 spectrum at c=1/2,f=2, or in its stated 3^20 coefficient-neighbourhood")
if __name__=="__main__":main()
