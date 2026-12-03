"""Exact centered Gauss quartic shape solution and all literal early chronologies."""
from itertools import permutations
from hashlib import sha256
from pathlib import Path
from os import environ
import json
from math import isqrt
from sympy import Poly, Rational as Q, expand, factor, fraction, groebner, rem, resultant, symbols
from flint import fmpz_mod_poly_ctx

T,A,B,z,s=symbols("T A B z s")
J=T**5-Q(5,2)*T**4+Q(25,11)*T**3-Q(10,11)*T**2+Q(5,33)*T-Q(1,132)
q=Poly(T**4-2*T**3+Q(14,11)*T*T-Q(3,11)*T+Q(1,66),T)
assert expand(q.as_expr()*(T-Q(1,2))-J)==0
u=[q.nth(0)/A]
for i in range(1,4):u.append(factor((q.nth(i)-(B+5*(1-B)/(i+1))*u[-1])/A))
F=-1584*A**4-3168*A**3+504*A**2*B-2520*A**2-72*A*B**2+540*A*B-900*A+6*B**3-55*B**2+150*B-125
G=792*A**3+1320*A**2-240*A*B+700*A+30*B**2-125*B+125
assert expand(fraction(factor(u[-1]-1))[0]-F)==0
assert expand(fraction(factor(sum(u[i]*Q(1,2)**(i+1)/(i+2)for i in range(3))+Q(1,2)**4/5))[0]-G)==0
P=2587464*A**6+10977120*A**5+15310350*A**4+10370250*A**3+3684375*A**2+621875*A+31250
Pp=Poly(P,A)
assert Pp.is_irreducible and Pp.count_roots()==2
assert Pp.count_roots(Q(-2346,1000),Q(-2345,1000))==1
assert Pp.count_roots(Q(-82,1000),Q(-81,1000))==1
assert expand(resultant(F,G,B)-6912*A**3*P)==0
bpoly=-Q(33637032,175625)*A**5-Q(25234308,35125)*A**4-Q(5465394,7025)*A**3-Q(527043,1405)*A**2-Q(21701,281)*A-Q(895,281)
assert groebner([F,G,P],B,A,domain="QQ").reduce(B-bpoly)[1]==0
assert all(rem(expand(w.subs(B,bpoly)),P,A)==0 for w in (F,G))
ff=fmpz_mod_poly_ctx(43); v=ff.gen()
qn=ff([int(c) for c in Pp.all_coeffs()[::-1]]).monic()
assert qn==ff([3,21,14,32,8,29,1])
def frob(n):
    x=v; k=43**n; out=ff.one()
    while k:
        if k%2:out=out*x%qn
        x=x*x%qn; k//=2
    return out
assert frob(6)==v
assert all((frob(k)-v).gcd(qn)==ff.one() for k in (2,3))
print("centered Jacobi quartic shape: degree-six irreducible projection, two disjoint real branches; zero A excluded by Q(0)")

g0=-Q(3,2)*z*z*(z-2)*sum(c*z**j for j,c in enumerate(
    [-600*s+8400,-3300*s-21850,10475*s+22470,-11160*s-11430,5715*s+2880,-1440*s-288,144*s]))
f=12*z**2-45*z+40; d=15*(z-2)**2
g1=-3*z*(z-2)*f*sum(c*z**j for j,c in enumerate([200,-105*s-305,155*s+150,-75*s-24,12*s]))
g2=-f*f*sum(c*z**j for j,c in enumerate([-60,30*s+55,-27*s-12,6*s]))
a0=3*z*z-15*z+20
a2=z*f-2*d
for i,g in enumerate((g0,g1,g2)):
    lhs=16*z*z*d**(2-i)*f**(i+1)*(f-d)*(f-s*d)
    rhs=z**(2-i)*f**3*(3*z*z*f*f-15*z*f*d+20*d*d)*2**(i+1)*(2-z)*(2-s*z)
    assert expand(lhs-rhs-16*a0*f*a2*g)==0
    assert Poly(g,z).degree()==9-i
assert Poly(a0,z).discriminant()==-15
repo=Path(environ.get("RK_RESEARCH_DIR","/tmp/rk-moving/ai-generated/research"))
old=(repo/"erk11-fourteen-joint-positive-shifts"/"opening.json").read_bytes()
assert sha256(old).hexdigest()=="cecfcb9f06d3b9d59cee5b6a57a41e3116fdf649b01489feb5ffd148a3b533f8"
old=json.loads(old)["A"]
for i,j,w0 in ((5,0,z-2),(7,0,f),(7,3,a2)):
    n0,d0=[sum(Q(c)*z**k for k,c in enumerate(v0)) for v0 in old[i][j]]
    assert rem(d0,w0,z)==0 and Poly(n0,z).gcd(Poly(w0,z)).degree()==0
print("original source contact numerator clearing rederived in degrees 9/8/7, no derived tap divided")

def rat(c,p):
    return int(c.p)*pow(int(c.q),-1,p)%p
def read(c,p,F):
    return F([rat(v,p) for v in Poly(c,A).all_coeffs()[::-1]])
def sr(M,p,aug=0):
    M=[list(row)for row in M]
    mr,mc=len(M),len(M[0])-aug
    i=0; piv=[]
    for j in range(mc):
        k=next((r for r in range(i,mr) if M[r][j]%p),None)
        if k is None:continue
        M[i],M[k]=M[k],M[i]
        v=pow(M[i][j],-1,p);M[i]=[v*x%p for x in M[i]]
        for k in range(mr):
            if k!=i:
                v=M[k][j];M[k]=[(a-v*b)%p for a,b in zip(M[k],M[i],strict=True)]
        piv.append(j);i+=1
        if i==mr:break
    return M,piv

def check(p,onlyA=None,require=True):
    f=fmpz_mod_poly_ctx(p);Y=f.gen();half=pow(2,-1,p)
    pn=read(P,p,f)
    if pn.degree()!=6 or pn.gcd(pn.derivative()).degree():return
    ans=[]
    for a,mult in pn.roots():
        a=int(a);assert mult==1
        if onlyA is not None and a!=onlyA:continue
        if a==0:continue
        b=int(read(bpoly,p,f)(a));V=[rat(q.nth(0),p)*pow(a,-1,p)%p]
        for i in range(1,4):
            V.append((rat(q.nth(i),p)-(b+5*(1-b)*pow(i+1,-1,p))*V[-1])*pow(a,-1,p)%p)
        assert V[-1]==1
        D=[0]+[(V[i]*pow(i+2,-1,p))%p for i in range(4)]
        assert f(D)(half)==0
        VP=f(V)(1-Y); DP=f(D)(1-Y)
        if DP == 0 or VP(half)==0 or b==1:continue
        assert f([rat(q.nth(i),p)for i in range(5)])==(a+b*Y)*f(V)+5*(1-b)*f(D)
        Tint=1-Y; W=Y*Tint; H=Y-half
        def Int(F,x=1):
            return sum(int(v)*pow(j+1,-1,p)*pow(x,j+1,p) for j,v in enumerate(F.coeffs()))%p
        w=[W*H*VP,W*H*Tint*VP,W*DP,Y]
        M,piv=sr([[Int(f0*Y**j,half if i==3 else 1)for j in range(5)]for i,f0 in enumerate(w)],p,1)
        if len(piv)!=4:continue
        R=Y**4-f([u[-1]for u in M])
        rr=R.roots()
        if len(rr)!=4 or any(k!=1 for _,k in rr):continue
        rr=tuple(sorted(int(x) for x,_ in rr))
        if len(set(rr+(0,1,half)))!=7:continue
        assert R(half)
        assert Int(W*H*DP*R)==0
        assert Int(Y*R,half)==0 and Int(W*DP*R)==0
        test=[VP,Tint*VP,DP]
        M0,jj=sr([[Int(W*W0*Y**i)for i in range(5)]for W0 in test],p)
        if len(jj)!=3:continue
        L=[]
        for k in range(5):
            if k not in jj:
                L.append(f([((-M0[jj.index(j)][k])%p if j in jj else int(j==k))for j in range(5)]))
        assert all(l(half)==0 for l in L)
        # Exact compatibility, two actual roots of the primitive source map at every order.
        table=[]
        for rho,u,x,y in permutations(rr):
            ir=pow(rho,-1,p);s=u*ir%p; x0=x*ir%p
            def ipow(i,c):
                return (pow(c,i+4,p)*pow(i+4,-1,p)
                     -(1+s)*pow(c,i+3,p)*pow(i+3,-1,p)
                     +s*pow(c,i+2,p)*pow(i+2,-1,p))%p
            FF=12*Y**2-45*Y+40
            gg=[-3*pow(2,-1,p)*Y**2*(Y-2)*f([-600*s+8400,-3300*s-21850,10475*s+22470,
              -11160*s-11430,5715*s+2880,-1440*s-288,144*s]),
            -3*Y*(Y-2)*FF*f([200,-105*s-305,155*s+150,-75*s-24,12*s]),
            -FF*FF*f([-60,30*s+55,-27*s-12,6*s])]
            row=[]
            for l in L:
                sol,piv=sr([[ipow(i,cc) for i in range(3)]+[int(l(c))*c*ir%p]
                            for cc,c in ((1,rho),(s,u),(x0,x))],p,1)
                assert len(piv)==3
                row.append(sum((v*p0[-1]for v,p0 in zip(gg,sol,strict=True)),f.zero()))
            g=row[0].gcd(row[1]).monic()
            table.append((tuple((rho,u,x,y)),tuple(t.degree()for t in row),g.degree()))
        if require and not all(max(deg)==9 and gc==0 for _,deg,gc in table):continue
        ans.append((a,b,rr,tuple(jj),table))
    return ans

if __name__=="__main__":
    p=251
    assert all(p%k for k in range(2,isqrt(p)+1))
    data=check(p,onlyA=20)
    assert len(data)==1
    a,b,r,j,t=data[0]
    assert (a,b,r,j)==(20,102,(37,57,212,227),(0,1,2))
    assert len(t)==24 and all(deg==(9,9) and d==0 for _,deg,d in t)
    print("exact residue",p,"A",a,"B",b,"R4 roots",r,"lower pivots",j)
    print("24 literal permutations",len(t),"degree pairs",sorted(set(k for _,k,_ in t)),
          "SHA256",sha256(repr(t).encode()).hexdigest())
