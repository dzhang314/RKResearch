#!/usr/bin/env python3
"""D/S orientation, front two D, rear one D (both possible shared labels)."""
from itertools import product,combinations
from sympy import QQ, Poly, symbols
from sympy.polys.fields import field
from sympy.polys.rings import ring
from flint import fmpq as Fq,fmpq_mpoly_ctx,fmpq_poly
H,h,d=field('h,d',QQ);HR=H.ring;Z,O=H.zero,H.one
PR,t=ring('t',H)
m=1+h;a=-h;b=h
ctx=fmpq_mpoly_ctx.get(('h','d'),ordering='lex');h0,d0=ctx.gens()
L3=lambda x:x**3-3*m*m*x/5
L4=lambda x:x**4-6*m*m*x*x/7+3*m**4/35
kap=lambda w:1+2*w-w*w
D0=lambda w:-2+w+4*w*w-w**3
C=lambda w:4*w**3-12*w*w+3*w+2
q=lambda w:-kap(w)*C(w)/D0(w)
def interp(xs,vals):
    P=PR.zero
    for i,(x,g) in enumerate(zip(xs,vals)):
        T=PR.one
        for j,y in enumerate(xs):
            if i!=j:T=T*(t-y)/(x-y)
        P+=g*T
    return P

def at(F,x):return sum((g if i==0 else g*x**i for (i,),g in F.items()),Z)
def co(F,i):return F.get((i,),Z)
def fl(p):return ctx.from_dict({I:Fq(int(x.numerator),int(x.denominator)) for I,x in p.items()})
def strip(p,gd):
    assert p
    for f in gd:
        while not p.is_constant():
            z=p.gcd(f)
            if z.is_constant():break
            p,r=divmod(p,z);assert not r
    return p/p.leading_coefficient()
def hp(p):
    D=p.to_dict();assert all(j==0 for i,j in D)
    return fmpq_poly([D.get((i,0),0) for i in range(int(p.degrees()[0])+1)])
def deg(p):return tuple(map(int,p.degrees()))
def safe(gd,tests):
    for x in tests:assert strip(fl(x.denom),gd).is_constant(),('unsupported actual denominator',x.denom)

def phase(first,other,law,side):
    # Original label other is the known D in this actual orientation.
    sgn=1 if side=='front' else -1
    w=sgn*(other-first)
    if law=='A2':return first+2*sgn*w,q(w)/2,kap(w)/2,(w,3*w-2,D0(w))
    if law=='A3':
        w=w/2
        return first+sgn*w,kap(w)/2,q(w)/2,(w,3*w-2,D0(w))
    return first+sgn*(2-w),kap(w)/2,kap(w)/2,(w,w-1,w-2)

def setup(lf,lr,share):
    x,gx,gd,gf=phase(a,d,lf,'front')
    e=a if share=='a' else d
    y,gy,re,gr=phase(b,e,lr,'rear')
    eg=O/2 if share=='a' else gd
    if x in (a,b,d,y) or y in (a,b,d):return None
    J=-L4(e)/(eg*re)
    fA,fD=L3(a)/L4(a),L3(d)/L4(d)
    f1=(fD-fA)/(d-a);f0=fA-f1*a
    f=f0+f1*t;D=(t-a)*(t-d)
    N,rr=divmod(L3(t)-f*L4(t),D);assert not rr
    used=(x,b,y)
    guards=[h,m,d-a,d-b,L4(a),L4(d),*gf,*gr,gx,gd,gy,re,
            x-a,x-d,x-b,y-a,y-d,y-b,x-y,*(at(N,x0) for x0 in used)]
    if not all(guards):return None
    M=interp((b,y),(2*at(N,b),at(N,y)/gy))  # bar M, fixed by two reflected S
    lam=gx*at(M,x)/at(N,x)
    # Both D roots are distinct in the full physical set, even at the unobserved copy.
    other=d if e==a else a
    og=gd if other==d else O/2
    spare=-lam*L4(other)/(J*og)
    guards.extend((lam,lam*re-eg,spare-og))
    if not all(guards):return None
    true=tuple(fl(z.numer) for z in guards)
    F0=interp((a,d,x),(-J/2,-J*gd,-J*gx))
    F1=interp((a,d,x),(2*L4(a),L4(d)/gd,L4(x)/gx))
    A=F0+lam*F1
    D3=D*M+f*A
    T=((10-5*m/3)*co(D3,3)+(10-10*m/9)*co(D3,1)/m**2
       -35*((6-m)*co(A,0)+m*m*(6-5*m/3)*co(A,2))/(12*m**4))
    E0=at(A,b)-2*L4(b)+J*lam/2
    E1=at(A,y)-L4(y)/gy+J*lam*gy
    assert at(A,e)-L4(e)/re+J*lam*re==0
    safe(true,(*guards,E0,E1,T))
    req=[]
    for i,r in enumerate((E0,E1,T)):
        if r:req.append((i,strip(fl(r.numer),true)))
    return req,true,tuple(z for z in true if deg(z)[1]==0),(x,y,gx,gy,N,D,f,A,M,lam,J)


from flint import nmod_poly,fmpq_poly
from functools import reduce
from math import gcd,lcm
from sympy import primerange

def prim(P):
    D=P.to_dict();l=lcm(*(int(c.denominator) for c in D.values()));Z={ij:l*int(x.numerator)//int(x.denominator) for ij,x in D.items()};g=reduce(gcd,Z.values())
    return {ij:x//g for ij,x in Z.items()}
def modulo(D,p,h0):
    E=[0]*(max((j for i,j in D),default=0)+1)
    for (i,j),c in D.items():E[j]=(E[j]+c*pow(h0,int(i),p))%p
    return nmod_poly(E,p)

def certificate(f,eq,gu):
    E=list(map(prim,eq));F=list(map(prim,gu));best=None
    for p0 in primerange(11,401):
        p=int(p0)
        try:P=nmod_poly([int(c.numerator)*pow(int(c.denominator),-1,p)%p for c in f.coeffs()],p)
        except ValueError:continue
        if P.degree()!=f.degree():continue
        for h0,e in P.roots():
            if e!=1:continue
            h0=int(h0);T=[modulo(Q,p,h0) for Q in E]
            if not any(t.degree()==deg(q)[1] for t,q in zip(T,eq)):continue
            G=reduce(lambda x,y:x.gcd(y),T)
            if not G:continue
            if best is None or G.degree()<best[0]:best=(G.degree(),p,h0,G)
        if best is not None and best[0]<=1:break
    if best is not None and best[0]==0:
        return ('constant residue gcd',*best[:3])
    m=f/f.leading_coefficient()
    def ev(A):
        a=[[] for _ in range(deg(A)[1]+1)]
        for (i,j),c in A.to_dict().items():
            arr=a[j];ap=int(i)+1
            if len(arr)<ap:arr.extend([0]*(ap-len(arr)))
            arr[i]=c
        aa=[fmpq_poly(x)%m for x in a]
        while aa and not aa[-1]:aa.pop()
        return aa
    def inv(x):
        g,s,_=x.xgcd(m);assert g.degree()==0 and (x*s)%m==g
        return s/g[0]
    def rem(A,B):
        A=A.copy();iv=inv(B[-1]);n=len(B)
        while len(A)>=n:
            j=len(A)-n;l=(A[-1]*iv)%m
            for k,q in enumerate(B):A[j+k]=(A[j+k]-l*q)%m
            while A and not A[-1]:A.pop()
        return A
    def gcdp(A,B):
        while B:A,B=B,rem(A,B)
        if not A:return []
        a=inv(A[-1]);return [(c*a)%m for c in A]
    def elim_guard(A,g0):
        while len(A)>1 and (g:=gcdp(A,g0)) and len(g)>1:
            q=[];iv=inv(g[-1]);d=len(g)
            aa=A.copy()
            for j in range(len(A)-len(g),-1,-1):
                l=(aa[j+d-1]*iv)%m
                q.append(l)
                for k,c in enumerate(g):aa[j+k]=(aa[j+k]-l*c)%m
            assert not any(aa)
            A=list(reversed(q))
        return A
    def evL(A,a,b):
        cc=ev(A);z=fmpq_poly();a0=fmpq_poly([1])
        for i in range(len(cc)-1,-1,-1):
            z=(z*(-b)+cc[i]*a0)%m
            a0=(a0*a)%m
        return z
    for i,g in enumerate(gu):
        if deg(g)[1]==0 and not ev(g):return ('exact h-only true guard',i)
    if best is not None and best[0]==1:
        _,p,h0,G=best
        zz=[i for i,r in enumerate(F) if reduce(lambda a,b:a.gcd(b),(G,modulo(r,p,h0))).degree()>0]
        for i in sorted(zz,key=lambda i:deg(gu[i])[1]):
            D=ev(gu[i])
            if not D:return ('exact guard identically zero',i)
            if len(D)==2 and all(not evL(Q,D[1],D[0]) for Q in eq):
                return ('linear true guard remainder',i,p,h0,str(G))
        # A degree-one subresultant is only a proposed line. Its nonzero slope and
        # every exact remainder are checked, so no generic PRS specialization is assumed.
        sh,sd=symbols('sh sd');dom=QQ.poly_ring(sh)
        def pp(Q):
            D={}
            for (i,j),c in Q.to_dict().items():
                D[j,]=D.get((j,),0)+QQ.to_sympy(QQ.convert(c))*sh**int(i)
            return Poly.from_dict(D,sd,domain=dom)
        def val(e):
            q=Poly(e,sh,domain=QQ)
            return fmpq_poly([Fq(int(z.numerator),int(z.denominator)) for z in reversed(q.all_coeffs())])%m
        for i in sorted(zz,key=lambda i:deg(gu[i])[1]):
            g=gu[i]
            if deg(g)[1]<2:continue
            for j,Q in sorted(enumerate(eq),key=lambda iq:deg(iq[1])[1]):
                if deg(Q)[1]<1:continue
                ss=pp(g).subresultants(pp(Q))
                for w in reversed(ss):
                    if w.degree()!=1:continue
                    a,b=map(val,w.all_coeffs())
                    if a and not evL(g,a,b) and all(not evL(S,a,b) for S in eq):
                        return ('subresultant exact forbidden line',i,j,p,h0,str(G))
                # For large fields avoid excess inversions by seeking the next guard.
            if f.degree()<=24:
                r=ev(g)
                for Q in eq:
                    r=gcdp(r,ev(Q))
                    if len(r)<=1:break
                if len(r)==2:return ('exact small guard gcd degree1',i,p,h0,str(G))
    if f.degree()<=18 or best is None:
        P=[z for z in map(ev,eq) if z]
        if P:
            # Start with the shortest nonzero equation.
            P.sort(key=len);g=P[0]
            for z in P[1:]:g=gcdp(g,z)
            d0=len(g)-1;rx=[]
            for i,z in enumerate(gu):
                a=len(g);g=elim_guard(g,ev(z))
                if len(g)<a:rx.append((i,a-len(g)))
            if len(g)==1:return ('direct exact coefficient gcd',d0,rx)
            return ('unresolved exact d gcd degree',len(g)-1,'before guards',d0,rx,str(best))
    return ('unresolved modular bound',str(best))


def h_projection(eqs,gh):
    acc=None
    for i,Q in eqs:
        if deg(Q)[1]==0:
            R=hp(strip(Q,gh));acc=R if acc is None else acc.gcd(R)
    for (i,R0),(j,R1) in sorted(combinations(eqs,2),key=lambda pair:sum(q.degrees()[1] for _,q in pair)):
        if not max(deg(R0)[1],deg(R1)[1]):continue
        rr=R0.resultant(R1,'d')
        if not rr:continue
        rr=hp(strip(rr,gh));acc=rr if acc is None else acc.gcd(rr)
        if not acc.degree():break
    assert acc is not None
    return acc
