#!/usr/bin/env python3
"""Exact rank and reconstruction checks for the aligned (2,3) prefix theorem."""
from functools import lru_cache
from math import prod
from pathlib import Path
import importlib.util
import sympy as s

def symbolic():
    Z,R,V,T=s.symbols('z r v theta')
    xs=[0,T,1,2,2,Z,Z,R,R]
    ds=[0,-T**2/2,0,0,0,0,0,0,0]
    vs=[0,0,1,-4,0,Z**2*(2-Z),0,V,0]
    # Row i tests 1,...,X^k, d, V, (X-1)V as specified.
    desc=[(0,0),(1,0),(1,1),(1,2),(2,2),(3,2),(3,3),(4,3)]
    def tests(x,d,v,k,j):return [x**a for a in range(k+1)]+[d,v,(x-1)*v][:j]
    out=[]
    for i,(k,j) in enumerate(desc,2):
        det=s.factor(s.det(s.Matrix([tests(x,d,v,k,j) for x,d,v in zip(xs[:i-1],ds[:i-1],vs[:i-1])])))
        # Strip known nonzero factors; no polynomial in theta, other than theta itself.
        c,fs=s.factor_list(det)
        assert c and all(any(s.expand(f/h).is_Rational or s.simplify(f+h)==0 or s.simplify(f-h)==0 for h in (T,Z,Z-1,Z-2,R,R-1,R-2,R-Z)) for f,n in fs),(i,det)
        out.append(det)
    print('original donor determinants, rows 2-9:', '; '.join(map(str,out)))
    w5=s.Rational(-4,3)
    W=[0,0,0,0,w5, Z**2*(Z-1)*(3*Z-7)/3]
    def feat(i,m):
        d,v,x=ds[i],vs[i],xs[i]
        return [d,v,x*v,x**2*v,W[i]][:m]
    for n,inds in [(2,[1,2]),(3,[1,2,3]),(5,[1,2,3,4,5])]:
        det=s.factor(s.det(s.Matrix([feat(i,n) for i in inds])))
        assert det.subs({T:2,Z:3})!=0
        print('pure calibration',n,':',det)
    X=s.symbols('X');J=lambda h:s.integrate(h,(X,0,X))
    F=X*(132*X**5-330*X**4+300*X**3-120*X**2+20*X-1)
    m=lambda k,h:s.integrate((1-X)**k*h,(X,0,1))
    assert s.gcd(F,F.diff(X))==1 and F.diff(X).subs(X,0)==-1
    assert m(1,F)==m(2,F)==0 and m(2,X*F.diff(X))==2*m(1,F)-3*m(2,F)==0
    print('F squarefree; F prime at 0 = -1; m1(F), m2(F), m2(XF prime) = 0,0,0')
    D=s.symbols('d',nonzero=True);v=[s.Integer(1),3*D,8*D**2,20*D**3]
    c=[v[i]/(i+2) for i in range(3)]
    a=[(v[i]-v[i+1])/(i+2) for i in range(3)]
    assert s.factor(c[0]*a[1]-c[1]*a[0])==D**2/6
    print('independent moment columns JP,J(XP): normalized first minor = d^2/6')

def load(path):
    spec=importlib.util.spec_from_file_location('certificate',str(path));q=importlib.util.module_from_spec(spec);spec.loader.exec_module(q);return q

def check_mod():
    from flint import nmod_poly,nmod_mat
    g=load(Path(__file__).resolve().parent.parent/'erk12-late-surplus-two-three-z3-row-rank'/'check.py')
    p,z,r,t,x=997,3,445,103,285
    dot=lambda a,b:sum(h*k for h,k in zip(a,b))%p
    iv=lambda h:pow(int(h)%p,-1,p)
    c=lambda h:nmod_poly([0,1],p)[1]*h
    X=nmod_poly([0,1],p)
    D5=lambda h:132*h**5-330*h**4+300*h**3-120*h**2+20*h-1
    Pz=3*z*z-15*z+20;ls=D5(c(2*t));lm=(8*D5(c(z*t))/(c(z*z*Pz))-ls)/c(z-2)
    W=lambda j:int(-2*c(j)*D5(c(t*j))/(3*(ls+(c(j)-2)*lm)))
    K=X*(X-2)*(X-z); Jb=((X-1)*K).integral();mr=c(W(r))-5*Jb(r)
    cs=K(r)**2/(2*mr);vr=int(r+c(r*(r-1))*(2*z+1-3*r-5*cs))
    m1=(c(r*r)-vr)/2;m2=(c(r**3)-vr)/3;m3=(c(r**4)+vr*(r-2))/4;m4=(z+3)*m3-(3*z+2)*m2+2*z*m1
    wr=int(c(r**5)-5*m4+vr*(r*r+r-3));wz=int(c(z*z*(z-1)*(3*z-7))/3)
    desc=[(0,0),(1,0),(1,1),(1,2),(2,2),(3,2),(3,3),(4,3)]
    for theta in [-1,1,2,z,r]:
      for y,k in [(281,918),(918,281)]:
        res=g.prefix(p,z,r,t,x,y,k,theta);assert res[0]=='full',res
        expected=res[2];xs=[0,theta,1,2,2,z,z,r,r,x,y,k];d=[0,-theta**2*iv(2)%p]+[0]*10
        v=[0,0,1,-4,0,z*z*(2-z),0,vr,0,0,0,0]
        w=[0,0,0,0,W(2),wz,W(z),wr,W(r),W(x),W(y),W(k)]
        v3=-theta*iv(4)%p
        assert all(w[i]%p==dot(row,[(h-1)*l for h,l in zip(xs,v)]) for i,row in enumerate(expected))
        assert all((1-xs[i])*v[i]%p==dot(row,v) for i,row in enumerate(expected))
        A=[[]]
        def features(i,power):
            a,b,ww=xs[i],v[i],w[i];return [d[i],b,a*b,a*a*b,ww][:{2:2,3:3,4:5}[power]]
        def raw(j,i):
            if j==0:return xs[i]
            if j==1:return xs[i]**2*iv(2)+d[i]
            slots={2:[1,2],3:[1,2,3],4:[1,2,3,4,5]}[j]
            base=[features(h,j) for h in slots];rhs=[(dot(A[h],[a**j for a in xs])-xs[h]**(j+1)*iv(j+1))%p for h in slots]
            lam,ker=g.solve(base,rhs,len(slots),p);assert lam is not None and not ker
            return xs[i]**(j+1)*iv(j+1)+dot(features(i,j),lam)
        for i,(power,n) in enumerate(desc,1):
            cols=[[a**j for a in xs[:i]] for j in range(power+1)]
            cols+= [d[:i],v[:i],[(xs[h]-1)*v[h] for h in range(i)]][:n]
            rhs=[raw(j,i) for j in range(power+1)]+[v3*v[i],(1-xs[i])*v[i],w[i]][:n]
            row,ker=g.solve(cols,rhs,i,p);assert row is not None and not ker
            assert row==expected[i],(theta,i,row,expected[i]);A.append(row)
        bank=g.treebank(5)
        @lru_cache(None)
        def model(t):return prod(model(u)*iv(g.grade(u)+1)%p for u in t)%p
        def values(xs,A):
            vals={};avs={}
            for t in [t for b in bank for t in b]:
                v=[prod(avs[u][i] for u in t)%p for i in range(len(A))]
                vals[t]=v;avs[t]=[dot(row,v) for row in A]
            return vals,avs
        for i in range(9,12):
            vals,avs=values(xs,A);cols=[];rhs=[]
            for tr,vv in vals.items():
                m=g.grade(tr)+1;mu=model(tr)*iv(m)%p
                cyc=[(avs[tr][j]-mu*xs[j]**m)*iv(w[j])%p for j in [4,6]]
                beta=(cyc[1]-cyc[0])*iv(z-2)%p;alpha=(cyc[0]-beta*2)%p
                cols.append(vv);rhs.append(mu*xs[i]**m+(alpha+beta*xs[i])*w[i])
            row,ker=g.solve(cols,rhs,i,p);assert row is not None and not ker
            assert row==expected[i],(theta,i,row,expected[i]);A.append(row)
    print('997-place check: original first 12 rows recovered independently on 2 orders x 5 second clocks, including four dirty-clock collisions')
    print('All original (X-1)V head values verified, including the stage-8 raw head; fixture is not a full method.')
if __name__=='__main__':
    symbolic()
    check_mod()
