#!/usr/bin/env python3
"""Exact all-active one-zero near-edge tap certificate."""
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
import sys
quad=Path(__file__).resolve().parent.parent/'strict-sdirk7-eight-real-singular-ghosts'/'check-singular.py'
spec=spec_from_file_location('sg',quad); sg=module_from_spec(spec);sys.modules[spec.name]=sg;spec.loader.exec_module(sg)
from sg import *

class Ops:
    def __init__(self,E):
        self.E=E;self.zero=E.zero;self.one=E.one
    def scalar(self,n,d=1):
        return self.E.const(int(n)*pow(int(d),-1,self.E.p)%self.E.p)
    def c(self,n,d=1):return [self.scalar(n,d)]
    def add(self,P,Q):
        r=[self.zero]*max(len(P),len(Q))
        for i,c in enumerate(P):r[i]=c
        for i,c in enumerate(Q):r[i]=self.E.add(r[i],c)
        return self.E.trim(r)
    def neg(self,P):return [self.E.sub(self.zero,a) for a in P]
    def sub(self,P,Q):return self.add(P,self.neg(Q))
    def scale(self,P,w):return self.E.trim([self.E.mul(a,w) for a in P])
    def mul(self,P,Q):
        if not(P and Q):return []
        a=[self.zero]*(len(P)+len(Q)-1)
        for i,p in enumerate(P):
            for j,q in enumerate(Q):a[i+j]=self.E.add(a[i+j],self.E.mul(p,q))
        return self.E.trim(a)
    def eval(self,P,x):
        a=self.zero
        for c in P[::-1]:a=self.E.add(self.E.mul(a,x),c)
        return a
    def vector_eval(self,P,x):
        a=[]
        for ac in P[::-1]:a=self.add(self.scale(a,x),ac)
        return a
    def prod(self,P):
        c=[self.one]
        for x in P:c=self.mul(c,x)
        return c
    def prodnodes(self,P):
        return self.prod([[self.E.sub(self.zero,x),self.one] for x in P])
    def integrate(self,P,z):
        a=self.zero
        for i,c in enumerate(P):a=self.E.add(a,self.E.mul(c,self.E.mul(self.E.power(z,i),self.scalar(1,i+1))))
        return a
    def lagrange(self,P):
        L=[]
        for i,a in enumerate(P):
            F=self.prodnodes(P[:i]+P[i+1:])
            L.append(self.scale(F,self.E.inv(self.eval(F,a))))
        return L

def evaluate_coeff_profile(E,c,x):
    A=Ops(E); y=s.symbols('Y')
    coeff=[eval_scalar(E,b,{v:c}) for b in x]
    return coeff

def fixed_front(E,Z,V):
    T,L,M=[eval_scalar(E,Y,{z:Z,v:V}) for Y in center_models('Z','A')]
    if T==E.zero:return None
    a=E.mul(E.mul(Z,L),E.inv(T))
    b=E.mul(E.mul(Z,M),E.inv(T))
    x8=E.sub(Z,E.one)
    a6=E.sub(x8,E.mul(E.const(2),V))
    a7=E.sub(x8,V)
    return [E.one,a,b,a6,a7,x8]

def rear_data(E,Z,V,x):
    A=Ops(E)
    k=evaluate_coeff_profile(E,V,profile('A',v))
    g=evaluate_coeff_profile(E,V,adv(profile('A',v)))
    k1=A.eval(k,E.one)
    if k1==E.zero:return 'zero K1'
    y7=E.add(E.one,V)
    kapv=eval_scalar(E,kap(v),{v:V})
    if kapv==E.zero or V==E.zero:return 'zero kappa/v'
    seed=[E.mul(A.eval(k,E.sub(Z,s)),E.inv(k1)) for s in x[-3:]]
    assert seed[-1]==E.one and seed[-2]==kapv
    y5=E.sub(Z,x[2])
    G0=E.sub(E.zero,A.eval(g,E.one))
    G1=E.sub(E.zero,E.mul(E.inv(kapv),A.eval(g,y7)))
    ell=E.add(G0,E.mul(E.mul(E.sub(y5,E.one),E.inv(V)),E.sub(G1,G0)))
    G5=A.eval(g,y5)
    return seed,ell,G5

def model_ext(E,Z,V):
    x=fixed_front(E,Z,V)
    if x is None:return 'T zero'
    if len(set(x))!=6:return 'fixed repeat'
    D=rear_data(E,Z,V,x)
    if isinstance(D,str):return D
    A=Ops(E)
    seed,ell,G5=D
    F=A.prodnodes(x)
    a,b=x[1],x[2]
    extra_poly=[E.zero,E.const(-4),E.one]
    P0=A.integrate(A.mul(F,[E.const(-4),E.one]),Z)
    P1=A.integrate(F,Z)
    W=[]
    for i,t in enumerate(x):
        F5=A.prodnodes(x[:i]+x[i+1:])
        W.append([A.integrate(A.mul(F5,extra_poly),Z),A.integrate(F5,Z)])
    lag=A.lagrange(x[-3:])
    pr0=[[],[],[]];pr1=[E.zero]*3
    for j,L in enumerate(lag):
        for k,h in enumerate(L):
            q=E.mul(h,seed[j])
            pr0[k]=A.add(pr0[k],A.scale(W[3+j],q))
            pr1[k]=E.add(pr1[k],q)
    pivot=E.add(E.mul(ell,A.eval(pr1,b)),G5)
    if pivot==E.zero:return 'zero rear λ pivot'
    Y=A.add(A.scale(A.vector_eval(pr0,b),ell),A.scale(W[2],G5))
    lam=A.scale(Y,E.inv(E.sub(E.zero,pivot)))
    pr=[A.add(C,A.scale(lam,Q)) for C,Q in zip(pr0,pr1)]
    ka=[E.const(-2),E.one];s3=[E.const(-3),E.one]
    l0=A.add([P0],lam)
    f=A.sub(A.add(W[0],lam),A.mul(ka,A.add(l0,[P1])))
    g=A.mul(s3,ka)
    pf=[A.add(A.mul(g,l0),A.mul(f,[E.zero,E.one])),
        A.add(A.scale(g,P1),A.scale(f,E.const(-4))),f]
    gates=[]
    for i in range(3):
        for j in range(i+1,3):
            P=A.sub(A.mul(pf[i],pr[j]),A.mul(pf[j],pr[i]))
            assert len(P)<=4
            Q=[E.zero]*max(0,len(P)-2)
            for n in range(len(P)-3,-1,-1):
                d0=P[n+2];Q[n]=d0
                P[n]=E.sub(P[n],E.mul(E.const(6),d0))
                P[n+1]=E.add(P[n+1],E.mul(E.const(5),d0))
                P[n+2]=E.zero
            assert not E.trim(P)
            gates.append(Q+[E.zero]*(2-len(Q)))
    minors=[E.sub(E.mul(gates[i][0],gates[j][1]),E.mul(gates[j][0],gates[i][1]))
            for i in range(3) for j in range(i+1,3)]
    return [m!=E.zero for m in minors]

def components(rec,p):
    d,e,f,F1,F2=rec
    F=remu(f,0,p)
    if F.degree()!=d:return None
    ans=[]
    lead,ffs=F.factor_list()
    check=s.Poly(lead,z,modulus=p)
    for f0,k0 in ffs:check*=f0**k0
    assert check==F
    for f0,k0 in ffs:
        E=Ext(p,[int(c) for c in f0.all_coeffs()[::-1]])
        Z=E.root()
        assert E.power(Z,p**E.n)==Z
        for ell in s.factorint(E.n):
            h=E.sub(E.power(Z,p**(E.n//ell)),Z)
            assert h!=E.zero and E.mul(h,E.inv(h))==E.one
        aa,bb=[coeffAt(P,v,{z:Z},E) for P in (F1,F2)]
        if aa[-1]==E.zero:return None
        gg=E.gcd(aa,bb)
        assert len(gg)==2
        cs=field_roots(E,gg)
        if cs is None:return None
        for C,V in cs:
            ans.append((C,Z if E is C else C.coeff(Z),V))
    return ans

def fixed_repeat_gate(E,Z,V):
    x=fixed_front(E,Z,V)
    if x is None or len(set(x))!=6:return 'fixed repeat'
    r=rear_data(E,Z,V,x)
    if isinstance(r,str):return r
    A=Ops(E);seed,ell,G5=r
    if ell==E.zero:return 'ell zero'
    seed5=E.mul(E.sub(E.zero,G5),E.inv(ell))
    rears=[(x[2],seed5)]+list(zip(x[3:],seed))
    prod0=A.integrate(A.prodnodes(x),Z)
    if prod0==E.zero:return 'double-hit mean zero'
    answer=[]
    for i,t in enumerate(x[1:],1):
        tt=E.sub(E.const(4),t)
        if tt in x:
            answer.append('double')
            continue
        labels=x+[tt]
        if len(set(labels))!=7:return 'unexpected collision'
        R=[(p,g) for p,g in rears if p!=t]
        assert len(R)>=3
        if len(R)>3:R=R[1:]
        p=[a for a,b in R]
        W=[]
        for q,g in R:
            W.append(E.mul(g,A.integrate(A.prodnodes([c for c in labels if c!=q]),Z)))
        # Collinearity of three singleton, normalized weighted seed masses.
        els=[E.sub(p[2],p[1]),E.sub(p[0],p[2]),E.sub(p[1],p[0])]
        z=E.zero
        for a,b in zip(W,els):z=E.add(z,E.mul(a,b))
        answer.append(z!=E.zero)
    return answer

def quartic_gate(E,Z,V):
    x=fixed_front(E,Z,V)
    if x is None:return 'T zero'
    if V==E.const(2):i=5
    elif V==E.one:i=4
    else:return 'unexpected v'
    assert x[2]==x[i]
    a=x[1]
    l6=x[-3:]
    r=rear_data(E,Z,V,x)
    if isinstance(r,str):return r
    seed,_,_=r
    x=x[:2]+x[3:]
    if len(set(x))!=5:return 'additional fixed repeat'
    A=Ops(E)
    raw=A.prodnodes(x)
    side=[E.zero,E.const(-4),E.one]
    c0=A.integrate(A.mul(raw,[E.const(-4),E.one]),Z)
    c1=A.integrate(raw,Z)
    def W(y):
        pe=A.prodnodes([b for b in x if b!=y])
        return [A.integrate(A.mul(pe,side),Z),A.integrate(pe,Z)]
    s2=[E.const(-2),E.one]
    g1=A.sub(W(E.one),A.scale(s2,E.add(c0,c1)))
    Y=E.add(c0,E.mul(c1,a))
    L=A.scale([E.add(E.const(6),E.mul(E.const(2),a)),E.sub(a,E.const(5))],A.scalar(1,6))
    F4=A.eval([E.const(-1),E.const(3),A.scalar(-3,2),A.scalar(1,6)],a)
    g2=A.add(A.scale(L,Y),A.scale(W(a),F4))
    ij=[j for j,t in enumerate(l6) if t!=l6[i-3]]
    assert len(ij)==2
    j,k=ij
    l=lambda c:E.add(c0,E.mul(c1,c))
    g3=A.sub(A.scale(W(l6[k]),E.mul(l(l6[j]),seed[k])),
             A.scale(W(l6[j]),E.mul(l(l6[k]),seed[j])))
    gates=[g1,g2,g3]
    # Consistency of affine equations in s. Any nonzero 2x2 minor suffices.
    col=[p+[E.zero]*(2-len(p)) for p in gates]
    minors=[E.sub(E.mul(col[j][0],col[k][1]),E.mul(col[k][0],col[j][1]))
            for j in range(3) for k in range(j+1,3)]
    # At each possible repeat, the fixed five nodes and remaining 4-x give
    # a degree-six nodal polynomial (possibly with a repeated root).
    moments=[]
    for y in x[1:]:
        other=E.sub(E.const(4),y)
        r=A.integrate(A.mul(raw,[E.sub(E.zero,other),E.one]),Z)
        moments.append(r!=E.zero)
    return [z!=E.zero for z in minors],moments

def rear_polynomial_identity():
    kv=kap(v)
    K=profile('A',v);G=adv(K)
    def E(A,X):return s.expand(sum(c*X**j for j,c in enumerate(A)))
    g1,g2,g3=[E(G,1+i*v) for i in range(3)]
    k1,k2,k3=[E(K,1+i*v) for i in range(3)]
    assert s.expand(2*k1-dv(v))==0
    assert s.expand(k2-kv*k1)==0
    assert s.expand(dv(v)*k3-k1*(dv(v)*kap(2*v)+4*v*v*(3*v-2)))==0
    assert s.expand(k1*kv*g3+(kv*g1-2*g2)*k3)==0

if __name__=='__main__':
    import warnings,time,resource
    from sympy.utilities.exceptions import SymPyDeprecationWarning
    warnings.filterwarnings('ignore',category=SymPyDeprecationWarning)
    tic=time.monotonic()
    rear_polynomial_identity()
    Q,P=ca('Z','Z')
    assert s.gcd(s.Poly(Q,z),s.Poly(P,z)).degree()==0
    cases=exact_project('Z')
    for rec in cases:
        if rec[0]==4:
            exact_quartic('Z',rec)
            if rec[1]==3:continue
            c=components(rec,13)
            assert [E.n for E,Z,V in c]==[4]
            for E,Z,V in c:
                assert V==E.const(3-rec[1])
                assert quartic_gate(E,Z,V)==([True]*3,[True]*4)
            print(f'quartic v={3-rec[1]}: p13, 3 affine minors and all 4 extra-repeat nodal means nonzero')
            continue
        assert rec[0:2]==(30,1)
        c=components(rec,13)
        assert [E.n for E,Z,V in c]==[6,12,12]
        for E,Z,V in c:
            assert fixed_repeat_gate(E,Z,V)==[True]*5
        print('degree30 repeats: p13, all 5 singleton determinants and double-hit nodal means nonzero in components 6/12/12')
        c=components(rec,23)
        assert [E.n for E,Z,V in c]==[30]
        for E,Z,V in c:
            assert model_ext(E,Z,V)==[True]*3
        print('degree30 eight distinct: p23, exact fixed data degrees and all 3 divided-wedge affine minors nonzero')
    print(f'all checked; {time.monotonic()-tic:.2f}s, {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss} KB peak')
