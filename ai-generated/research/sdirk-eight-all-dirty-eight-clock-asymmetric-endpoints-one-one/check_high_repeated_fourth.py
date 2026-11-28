#!/usr/bin/env python3
"""Own visible D repeated by the next chronological row of either end."""
from arithmetic_high_regular import *
from arithmetic_distinct_axis_equal_width import squared
from rear_star_rankloss import C2
from check_other_star_rank import primitive,prim
from flint import fmpq_poly, nmod_poly,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from sympy import cancel, expand, integrate, interpolate, primerange, Rational, symbols
from functools import reduce

def eval_h(data,p,x,y,K,F):
    c=[K.zero()]*(1+max(i for i,j,k in data))
    X=[K.one()];Y=[K.one()]
    for _ in range(max(j for i,j,k in data)):X.append(X[-1]*x)
    for _ in range(max(k for i,j,k in data)):Y.append(Y[-1]*y)
    for (i,j,k),v in data.items():c[i]+=int(v)%p*X[j]*Y[k]
    return F(c)
def make(W0,low):
    x,y=C2.gens()
    F=sum((v*x**i for i,v in enumerate(low)),C2.constant(0))
    r=F.resultant(W0,'h');assert r
    V=r.to_dict();assert not any(i for i,j in V)
    return fmpq_poly([V.get((0,j),0) for j in range(1+deg(r)[1])])

def check(f,low,Ws,src,col,mode,lim=500):
    W=prim(Ws);P=list(map(primitive,src));Q=list(map(primitive,col));nom=[deg(t)[0] for t in (*src,*col)]
    for p in map(int,primerange(11,lim)):
        try:F=nmod_poly([int(c.numerator)*pow(int(c.denominator),-1,p)%p for c in f.coeffs()],p)
        except ValueError:continue
        if F.degree()!=f.degree():continue
        L=nmod_poly(low,p);assert L.degree()==len(low)-1
        for c,e in F.roots():
            if e!=1:continue
            hi=int(c)
            W0=[0]*(max(i for i,j in W)+1)
            for (i,j),v in W.items():W0[i]=(W0[i]+v*pow(hi,int(j),p))%p
            D=L.gcd(nmod_poly(W0,p))
            if D.degree()==0:return ('no low reciprocal residue',p,hi)
            ok=True;trace=[];kk=fmpz_mod_poly_ctx(p)
            for ff,j in D.factor()[1]:
                K=fq_default_ctx(modulus=kk(list(map(int,ff.coeffs()))),var='x');Kp=fq_default_poly_ctx(K);lo=K.gen()
                r,s=(lo,K(hi)) if mode=='front' else (K(hi),lo)
                X=[eval_h(A,p,r+s,r*s,K,Kp) for A in P]+[eval_h(A,p,r,s,K,Kp) for A in Q]
                stable=[i for i,(u,k) in enumerate(zip(X,nom)) if u.degree()==k]
                if not stable or reduce(lambda a,b:a.gcd(b),X).degree()!=0:ok=False
                trace.append((str(ff),str(r),str(s),stable))
            if ok:return ('complete h check',p,hi,trace)
    return None

LAWS = [('front', ['A2','A3'], [4,9,3], [(1,2),(104,1)]),
        ('rear', ['A2'], [1,-4,-12,14,37,12], [(265,1)]),
        ('rear', ['A3'], [-2,2,9,3], [(1,3),(156,1)])]

def verify_primitives():
    u,x,z=symbols('u x z')
    k=1+2*u-u*u
    d=-2+u+4*u*u-u**3
    tap=-k*(4*u**3-12*u*u+3*u+2)/d
    phi=interpolate([(0,Rational(1,2)),(u,k/2),(2*u,tap/2)],x)
    j=integrate(phi,x);j-=j.subs(x,-1)
    a0=cancel(2*j.subs(x,0))
    a1=cancel((2*j.subs(x,u)/k-a0)/u)
    f=(u-2)*(4*u*u+u-2)
    q0=u**5-6*u**4+8*u**3+8*u*u-3*u-2
    P=u**5-9*u**4+14*u**3+16*u*u-6*u-4
    C=2*u**3-8*u*u+u+2
    assert cancel(a0-1-f/(3*d))==0
    assert cancel(a1-q0/(3*k*d))==0
    assert cancel((a0+2*u*a1)*tap/2-j.subs(x,2*u))==0
    assert expand(u*q0+k*f-(u-1)*P)==0
    assert expand(2*u*q0+k*f+d*C)==0
    for j,t in enumerate((4*u*u+u-2,P,-C)):
        L=LAWS[j][2]
        assert expand(z**(len(L)-1)*t.subs(u,1+1/z))==sum(c*z**i for i,c in enumerate(L))

if __name__=='__main__':
    verify_primitives()
    U,V=fold();_,_,I,gs,W=project()
    A,B=normalized_line(U,V,W);hh,p,q=C0.gens()
    r,s=C2.gens();Ws=squared(W).compose(r+s,r*s,ctx=C2)
    F={k:true_rows(k) for k in ('A2','A3')}
    for mode,roles,low,expected in LAWS:
        H=make(Ws,low);fs=H.factor()[1]
        assert sorted((f.degree(),j) for f,j in fs)==expected
        print('fourth-repeat',mode,roles,'higher reciprocal support',H.degree(),expected,flush=True)
        for role in roles:
            for f,k in fs:
                if mode=='front' and f.degree()==1:
                    assert k==2 and f[0]==f[1] # high reciprocal -1 is zero gap
                    print(mode,role,'exact zero gap guard',flush=True)
                    continue
                ans=check(f,low,Ws,[U,V,A+hh*B],list(F[role].values()),mode)
                assert ans is not None,(mode,role,f.degree(),k)
                print(mode,role,f.degree(),k,ans,flush=True)
    print('PASS: both true rear roles and every own-visible-D fourth projection')
