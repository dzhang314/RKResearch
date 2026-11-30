#!/usr/bin/env python3
"""Exact two-orientation whole-quartic A/exceptional arithmetic."""
from argparse import ArgumentParser
from importlib.util import module_from_spec,spec_from_file_location
from itertools import combinations
import json,time,resource
from pathlib import Path
import sympy as S
from flint import fmpz_mpoly_ctx, nmod_poly, fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

P=11
KEYS=list(combinations(range(3),2))
TRIPLE=(1,2,6)
prod=lambda xs:xs[0]*xs[1]*xs[2]

def load(research):
    f=research/'strict-sdirk7-eight-real-exceptional-spacing'/'check-exceptional.py'
    sp=spec_from_file_location('base_exc',f); m=module_from_spec(sp);sp.loader.exec_module(m)
    return m

def det3(m):
    a,b,c=m
    return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])

def bez4(p,q):
    def w(r,s):return p[r]*q[s]-p[s]*q[r]
    M=[[w(1,0),w(2,0),w(3,0),w(4,0)],
       [w(2,0),w(3,0)+w(2,1),w(4,0)+w(3,1),w(4,1)],
       [w(3,0),w(4,0)+w(3,1),w(4,1)+w(3,2),w(4,2)],
       [w(4,0),w(4,1),w(4,2),w(4,3)]]
    return sum((-1)**j*M[0][j]*det3([[row[k] for k in range(4) if j!=k] for row in M[1:]])
               for j in range(4))

def H2(s,x):
    return 2*s*s*(s-1)-2*s*(s-2)*(2*s-1)*x+(s-2)*(s-1)**2*x*x

def leg(k,z,x):
    if k==0:return 20*x**3-30*z*x*x+12*z*z*x-z**3
    return 70*x**4-140*z*x**3+90*z*z*x*x-20*z**3*x+z**4

def rawD(z,u,v):
    def D(u,v,j):
        x=[1+i*u for i in range(3)]
        return det3([[H2(u,y)**2,H2(u,y)*H2(v,z-y),leg(j,z,y)] for y in x])
    return D(u,v,0)*D(v,u,1)+D(u,v,1)*D(v,u,0)

def exact_case(m,a):
    q,d,f=m.projection(a); v,z=m.v,m.z
    C=fmpz_mpoly_ctx.get(('v','z'),ordering='lex')
    U,Z=C.gens()
    def cast(e):
        p=S.Poly(e,v,z,domain=S.ZZ)
        return C.from_dict({k:int(x) for k,x in p.terms()})
    Q,D,F=map(lambda p:cast(p.as_expr()),(q,d,f))
    def coeff(T,j):
        return C.from_dict({(i,0):c for (i,k),c in T.terms() if k==j})
    c=coeff(Q,4); assert c==(U-2)*(U-1)**2
    mD=U**3*(1+2*U-U*U)*(-2+U+4*U*U-U**3)*(U-2)**(2*int(a==2))
    qs,qrem=divmod(cast(5040*m.ca('A','A')[0].subs(m.u,a)),Q*Z**int(a==1))
    ds,drem=divmod(rawD(Z,C.constant(a),U),D*mD)
    assert not qrem and not drem and qs.is_constant() and ds.is_constant()
    qscale=int(qs.to_dict()[(0,0)])
    dscale=int(ds.to_dict()[(0,0)])
    assert qscale and dscale
    R=D
    top=D.degrees()[1]
    assert top==(10 if a==1 else 6)
    for j in range(top,3,-1):
        R=c*R-coeff(R,j)*Z**(j-4)*Q
        assert R.degrees()[1]<j
    assert R.degrees()[1]==3
    B=bez4([coeff(Q,j) for j in range(5)],[coeff(R,j) for j in range(5)])
    shift=U**2*(U-1)**4*(U-2)**5 if a==1 else (U-1)**2*(U-2)
    exponent=22 if a==1 else 10
    ns,e=divmod(B,c**exponent*shift*F)
    assert not e and ns.is_constant()
    bscale=int(ns.to_dict()[(0,0)])
    assert bscale
    def asc(t):
        a=t.to_dict()
        return [int(a.get((i,0),0)) for i in range(int(t.degrees()[0])+1)]
    def tab(T,n):
        return [asc(coeff(T,j)) for j in range(n+1)]
    print(f'gap {a}: exact Q scale={qscale}, D scale={dscale}, det scale={bscale}; '
          f'prem deg(v,z)={R.degrees()}, primitive horizon degree={f.degree()}',flush=True)
    return {'a':a,'qScale':qscale,'qZPower':int(a==1),
            'dScale':dscale,'dMask':asc(mD)*1,
            'detScale':bscale,'detLeadPower':exponent,'detMask':asc(shift),
            'q':tab(Q,4),'d':tab(D,top),'r':tab(R,3),'f':asc(F)}

def cleared_pencil(z,u,v,zero,one):
    def Bank(s,rear):
        ys=[one+s*j for j in range(3)]
        xs=[z-y for y in ys] if rear else ys
        h=[H2(s,y) for y in ys]; h0=H2(s,one)
        pairs=[[xs[j] for j in range(3) if i!=j] for i in range(3)]
        ds=[(xs[i]-p)*(xs[i]-q) for i,(p,q) in enumerate(pairs)]
        L=[(p*q,-p-q,one) for p,q in pairs]
        den=prod(ds)*h0*prod(h)
        def other(a,i): return a[(i+1)%3]*a[(i+2)%3]
        F=[[sum((other(ds,i)*other(h,i)*(h[i]*h[i] if k==2 else leg(k,z,xs[i])*h0*h0)*L[i][j]
                 for i in range(3)),zero) for j in range(3)] for k in range(3)]
        return den,F
    lu,F=Bank(u,False); ru,R=Bank(v,True)
    assert lu!=zero and ru!=zero
    A=[[(lu*R[k][j],-ru*F[k][j]) if k<2 else (ru*F[k][j],-lu*R[k][j]) for j in range(3)] for k in range(3)]
    def zprod(a,b):return (a[0]*b[0],a[0]*b[1]+a[1]*b[0],a[1]*b[1])
    def chosen(n):
        i,j=KEYS[n//3]; k,l=KEYS[n%3]
        return [a-b for a,b in zip(zprod(A[i][k],A[j][l]),zprod(A[i][l],A[j][k]))]
    return det3([chosen(n) for n in TRIPLE])

class QMod:
    def __init__(self,C,poly):
        self.C=C;self.poly=poly
    def elt(self,t):return QElem(self,t)
    def raw(self,x):
        if isinstance(x,QElem):
            assert x.Q is self
            return x.v
        return self.C([x])
class QElem:
    def __init__(self,Q,v):self.Q=Q;self.v=v%Q.poly
    def __add__(self,b):return self.Q.elt(self.v+self.Q.raw(b))
    __radd__=__add__
    def __sub__(self,b):return self.Q.elt(self.v-self.Q.raw(b))
    def __rsub__(self,b):return self.Q.elt(self.Q.raw(b)-self.v)
    def __mul__(self,b):return self.Q.elt(self.v*self.Q.raw(b))
    __rmul__=__mul__
    def __neg__(self):return self.Q.elt(-self.v)
    def __pow__(self,k):return self.Q.elt(self.v.pow_mod(k,self.Q.poly))
    def __eq__(self,b):return self.v==self.Q.raw(b)

class WholeQuartic:
    """Four Z coordinates over the full (possibly nonreduced) V ring."""
    def __init__(self,F,qMon):
        self.F=F
        self.low=[-p % F for p in qMon[:4]]
        assert qMon[4]==nmod_poly([1],P)
    def elt(self,x):
        if isinstance(x,Welt):
            assert x.Q is self
            return x
        if isinstance(x,list):
            assert len(x)<=4
            return Welt(self,tuple([nmod_poly([c],P)%self.F if type(c) is int else c%self.F
                 for c in x]+[nmod_poly([],P)]*(4-len(x))))
        return self.elt([x])
class Welt:
    def __init__(self,Q,x):self.Q=Q;self.x=x
    def __add__(self,y):
        y=self.Q.elt(y)
        return self.Q.elt([a+b for a,b in zip(self.x,y.x)])
    __radd__=__add__
    def __neg__(self):return self.Q.elt([-a for a in self.x])
    def __sub__(self,y):return self+-self.Q.elt(y)
    def __rsub__(self,y):return self.Q.elt(y)+-self
    def __eq__(self,y):return self.x==self.Q.elt(y).x
    def __mul__(self,y):
        y=self.Q.elt(y); F=self.Q.F
        s=[nmod_poly([],P) for _ in range(7)]
        for i,a in enumerate(self.x):
            for j,b in enumerate(y.x): s[i+j]=(s[i+j]+a*b)%F
        for k in (6,5,4):
            for j,r in enumerate(self.Q.low):s[k-4+j]=(s[k-4+j]+s[k]*r)%F
        return self.Q.elt(s[:4])
    __rmul__=__mul__
    def __pow__(self,k):
        assert k>=0
        b=self.Q.elt(1)
        for _ in range(k):b=b*self
        return b

def residue_case(d,provided=None):
    a=d['a']; q,d0,f=d['q'],d['d'],d['f']
    pol=lambda b:nmod_poly([int(c)%P for c in b],P)
    F=pol(f)
    assert F.degree()==len(f)-1 and F.degree()==(63 if a==1 else 51)
    lc=int(F[F.degree()])
    F=F*pow(lc,-1,P)
    c,fs=F.factor()
    assert c==1
    tree=pol([1]); rad=tree
    for g,e in fs:tree*=g**e; rad*=g
    assert tree==F
    dims=sorted((g.degree(),e) for g,e in fs)
    dimensions=[g.degree() for g,_ in fs]
    assert sorted(dimensions)==([1,1,1,2,5,21,31] if a==1 else [2,2,22,25])
    assert sum((e-1)*g.degree() for g,e in fs)==int(a==1)
    nilExp=max(e for _,e in fs)
    fc=fmpz_mod_poly_ctx(P)
    n=F.degree()
    ckeys=[t+k+str(j) for k in ('F','R') for t in ('dc','pc') for j in range(4)]
    keys=['lead']+ckeys
    acc={k:pol([]) for k in keys}
    if provided is not None:
        assert provided['a']==a and provided['fInv']==pow(lc,-1,P)
        assert all(len(provided[k])==n and all(type(e) is int and 0<=e<P for e in provided[k]) for k in keys)
        acc={k:pol(provided[k]) for k in keys}
    else:
        for g,_ in fs:
            E=fq_default_ctx(modulus=fc([int(t) for t in g]),var='V')
            C=fq_default_poly_ctx(E); V=E.gen()
            assert V**(P**g.degree())==V
            for ell in S.factorint(g.degree()): assert V**(P**(g.degree()//ell))!=V
            def tp(x): return C([E([int(i)%P for i in row]) for row in x])
            Q,D=tp(q),tp(d0)
            assert Q.degree()==4
            iQ=Q[4].inverse()
            assert iQ*Q[4]==E.one()
            M=Q*iQ; assert M.is_monic()
            gD,_,gdco=M.xgcd(D)
            assert gD.degree()==1 and gD.is_monic()
            Qq=QMod(C,M); zz=Qq.elt(C.gen()); uu=Qq.elt(C([E(a)])); vv=Qq.elt(C([V]))
            z0=Qq.elt(C.zero());one=Qq.elt(C.one())
            results={'lead':iQ}
            for k,(u,v) in zip(('F','R'),((uu,vv),(vv,uu))):
                nPoly=cleared_pencil(zz,u,v,z0,one).v
                nz=nPoly(-gD[0]); assert nz!=E.zero()
                nc=nz.inverse()
                rem,rr=divmod(C.one()-nPoly*nc,gD)
                assert rr.is_zero()
                dc=(gdco*rem)%M
                assert (D*dc+nPoly*nc)%M==C.one()
                for j in range(4):
                    results['dc'+k+str(j)]=dc[j]
                    results['pc'+k+str(j)]=nc if j==0 else E.zero()
            off=rad//g; one,a0,_=off.xgcd(g)
            assert one==pol([1])
            off=(off*a0)%rad
            for k in keys:
                acc[k]=(acc[k]+off*pol(results[k].to_list()))%rad
        err=(1-acc['lead']*pol(q[4]))%F
        assert (err**nilExp % F).is_zero()
        acc['lead']=(acc['lead']*sum((err**j for j in range(nilExp)),pol([])))%F
    # This direct whole-ring validation includes the nilpotent component.
    assert (acc['lead']*pol(q[4]))%F==pol([1])
    M=WholeQuartic(F,[(acc['lead']*pol(t))%F for t in q])
    z=M.elt([0,1]); v=M.elt([pol([0,1])]); c=M.elt(a)
    zero,one=M.elt(0),M.elt(1)
    D=sum((M.elt(pol(row))*z**j for j,row in enumerate(d0)),zero)
    for k,(uu,vv) in zip(('F','R'),((c,v),(v,c))):
        N=cleared_pencil(z,uu,vv,zero,one)
        cd=M.elt([acc['dc'+k+str(j)] for j in range(4)])
        cp=M.elt([acc['pc'+k+str(j)] for j in range(4)])
        if provided is None:
            err=one-(D*cd+N*cp)
            assert err**nilExp==zero
            corr=sum((err**j for j in range(nilExp)),zero)
            cd,cp=cd*corr,cp*corr
        assert D*cd+N*cp==one
        for j in range(4):
            acc['dc'+k+str(j)]=cd.x[j]
            acc['pc'+k+str(j)]=cp.x[j]
    enc=lambda q:[int(q[j]) for j in range(n)]
    print(f'gap {a}: mod11 full V factors {dims}, both full, possibly nonreduced, quartic unit identities',flush=True)
    result={'a':a,'fInv':pow(lc,-1,P),**{k:enc(v) for k,v in acc.items()}}
    if provided is not None:assert result==provided
    return result

def main():
    pa=ArgumentParser();pa.add_argument('research',type=Path)
    g=pa.add_mutually_exclusive_group(required=True);g.add_argument('--write',type=Path);g.add_argument('--verify',type=Path)
    a=pa.parse_args();t=time.monotonic()
    m=load(a.research)
    data=[] if a.verify is None else json.loads(a.verify.read_text())
    out=[]
    for i in (1,2):
        exact=exact_case(m,i)
        if a.verify:assert exact==data[i-1]['exact']
        out.append({'exact':exact,'residue':residue_case(exact,None if not a.verify else data[i-1]['residue'])})
    if a.write:a.write.write_text(json.dumps(out,separators=(',',':'))+'\n')
    print(f'complete exact pseudo-reductions and residue units, {time.monotonic()-t:.2f}s, '
          f'{resource.getrusage(resource.RUSAGE_SELF).ru_maxrss} KiB',flush=True)
if __name__=='__main__':main()
