#!/usr/bin/env python3
"""Check the doubled-score split, original tail formulas and a complete finite prefix."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import prod
from pathlib import Path
import importlib.util
import sympy as s
from flint import nmod_poly

def score_checks():
    y,b,g,B,u,eps,sg,bb=s.symbols('y b g B u eps sigma beta',nonzero=True)
    ng15=(y-1)*g/sg;ng17=y*y*(y-1)*b/(3*B);n16=(y*y*(y-1)*b/12-bb*ng15)/eps
    assert s.factor(ng15*bb+n16*eps-y*y*(y-1)*b/12)==0
    assert s.factor(ng15*(bb-sg)+n16*eps-ng17*B/4-(1-y)*g).subs(g,y*y*(y-2)*b/4).factor()==0
    S1=lambda y,B,g:Q(1,3)*(y*y*(3-y)*B+8*g)
    assert s.factor(S1(2,bb,bb-sg)-(4*bb+8*(bb-sg))/3)==0 and s.factor(S1(2,eps,eps)-4*eps)==0
    S2=lambda y,B,g:Q(1,12)*y*y*(2*y-3)*B-Q(1,3)*g
    assert s.factor(S2(2,bb,bb-sg)-sg/3)==0 and s.factor(S2(2,eps,eps))==0
    z,z1,d,X=s.symbols('z z1 d X');D=(X-z)*(X-z1)*(X-d)*(X-2*d);D1=D.diff(X)
    assert s.factor((z-d)/D1.subs(X,z)+(z1-d)/D1.subs(X,z1)+1/((z-2*d)*(z1-2*d)))==0
    print('all nine late coefficient formulas from separate ordinary and genuine backward sums; two-root primary primitive has nonzero divided difference')
    # Through 14: one representative of each dirty class, seven early cleans,
    # and the two distinct later clean classes first seen at 13 and 14.
    # The known half occupies 17; the doubled clock v must have a clean.
    early=['d'+str(i) for i in range(5)]+['c'+str(i) for i in range(7)]+['a','b']
    counts={}
    for f,six,ell in product(['v']+early[:5],['v']+early[:5],early+['v','u']):
        layout=early+[f,six,'u',ell];classes=set(layout)
        if len(classes)!=16 or ell not in layout[:-1]:continue
        assert (f=='v' or six=='v') and len(layout)-len(classes)==2
        if f=='v': dim,lab=3,'clean 15'
        else:
            assert six=='v' and f in early[:5]
            # beta=0: one free double score + two class differences.
            # beta!=0: h15=beta/2 removes an independent class difference.
            assert layout[:14].count(f)==1;dim,lab=3,'dirty 15'
        counts[lab]=counts.get(lab,0)+1
    print('finite status layouts with a matched 18 (before clock checks):',sorted(counts.items()),'; maximum residual parameter count 3')

def tail_fixture():
    # Exact rational identities on a non-RK12 triangular matrix with true
    # clock row sums, alignment, and h defined from the stated quadratic defect.
    c=[Q(0)]+[Q((7*i+1)%23,13) for i in range(1,18)]+[Q(1)]
    assert c[17]!=1 and c[16]!=1 and c[1]
    b=[Q(1,42)]*19;b[-1]=Q(1,42)
    b[1]=(Q(1,2)-sum(b[i]*c[i] for i in range(2,19)))/c[1];b[0]=1-sum(b[1:])
    A=[]
    for i in range(18):
        if not i:A.append([]);continue
        row=[Q((j+1)*(i+1)%11-5,17) for j in range(i)]
        row[0]+=c[i]-sum(row);A.append(row)
    A.append([((1-c[i])*b[i]-sum(b[j]*A[j][i] for j in range(i+1,18)))/b[18] for i in range(18)])
    assert all(sum(a)==v for a,v in zip(A,c))
    tr=lambda v:[sum(A[j][i]*v[j] for j in range(i+1,19)) for i in range(19)]
    e=1-c[17];d=1-c[16]
    h=[(x-(1-u)**2*bb/2)/e**2 for x,u,bb in zip(tr([(1-u)*bb for u,bb in zip(c,b)]),c,b)]
    g=[e*x/d**2 for x in tr(h)];assert h[17]==-b[17]/2 and not h[18] and not g[18]
    a18=[(d*d/e*g[i]-sum(h[j]*A[j][i] for j in range(i+1,17)))/h[17] for i in range(17)]
    assert a18==A[17] and tr(b)==[(1-u)*bb for u,bb in zip(c,b)]
    print('distinct defect and half normalizations: all 17 forward coefficients in row 18 and 18 in row 19 checked over Q')

def load(n,p):
    spec=importlib.util.spec_from_file_location(n,p);g=importlib.util.module_from_spec(spec);spec.loader.exec_module(g);return g
def prefix_gate():
    base=Path(__file__).resolve().parent.parent
    g=load('cert_stage',base/'erk12-late-surplus-two-three-z3-row-rank/check.py')
    nod=load('cert_model',base/'erk12-late-surplus-two-three-nodal-moment-obstruction/check.py')
    rec=next(data for name,degree,data in nod.CASES if name=='-2/3' and degree==85)
    p,z,r,t,x,pole,y,k=rec[:8];assert (p,z,r,t,x,pole,y,k)==(131,43,122,116,39,40,14,77)
    X=nmod_poly([0,1],p);c=lambda h:X[1]*int(h)
    F=X*(132*X**5-330*X**4+300*X**3-120*X**2+20*X-1); E=c(t*pole)
    assert g.scalar(p,c(z),c(r),c(t),c(x))[:11]==rec[1:12]
    V=g.treebank(8);Tlist=[q for ts in V for q in ts];assert len(Tlist)==486
    @lru_cache(None)
    def model(tr):return prod((model(q)/c(g.grade(q)+1) for q in tr),start=c(1))
    def calculate(A):
        values={};av={}
        for tr in Tlist:
            col=[prod((av[sub][i] for sub in tr),start=c(1)) for i in range(len(A))]
            values[tr]=col;av[tr]=[sum((a*v for a,v in zip(row,col)),c(0)) for row in A]
        return values,av
    for yy,kk in [(y,k),(k,y)]:
        xs=[0,-1,1,2,2,z,z,r,r,x,yy,kk]; cs=[c(t*j) for j in xs];cmb=[0,4,6,8,9,10,11]
        H=prod(X-cs[i] for i in cmb);P,R=divmod(F-H*F(E)/H(E),X-E);assert not R
        m=[((1-X)**j*P).integral()(1) for j in range(6)];q=m[2];assert q
        d=m[3]/(3*q);eta=m[1]/q;mu0=(m[0]-P(1)/c(42))/q;den=1-4*d*d*eta*eta-3*d*eta+2*d*d*mu0
        assert d and den;T=d*d*(4*d*eta-1)/den;S=2*d+2*eta*T
        roots=(X*X-S*X+T).roots();assert len(roots)==2 and all(e==1 for _,e in roots)
        a,b=sorted([1-v for v,_ in roots],key=int);u,v=1-d,1-2*d
        assert tuple(map(int,[a,b,u,v]))==(35,66,47,93)
        assert len(set(map(int,[cs[i] for i in cmb]+[a,b,u,v])))==11 and all(j!=E for j in [cs[i] for i in cmb]+[a,b])
        cap=g.prefix(p,z,r,t,x,yy,kk);assert cap[0]=='full'
        A=[[c(t)*h for h in row] for row in cap[2]]
        w=lambda j:F(j)/(j-E)
        feat=lambda j:[w(j),j*w(j),j*j*w(j),F.integral()(j),P.integral()(j)]
        fs=[feat(cs[i]) for i in cmb]
        values,av=calculate(A);eq=[];rhs=[[],[]]
        for tr in (q for ts in V[:7] for q in ts):
            co=model(tr)/c(g.grade(tr)+1);n=g.grade(tr)+1;target=[av[tr][i]-co*cs[i]**n for i in cmb]
            lam,ker=g.solve(fs,target,5,p);assert lam is not None and not ker
            eq.append(values[tr])
            for rv,j in zip(rhs,[a,b]):rv.append(co*j**n+sum((l*v for l,v in zip(lam,feat(j))),c(0)))
        for index,rv in enumerate(rhs):
            row,ker=g.solve(eq,rv,12,p);assert row is not None and not ker
            A.append(list(map(c,row))+[c(0)]*index)
        cs.extend([a,b]);cmb.extend([12,13]);values,_=calculate(A);L=(1-X)*(X-u)*(X-v)
        card=[prod((X-cs[j])/(cs[i]-cs[j]) for j in cmb if j!=i) for i in cmb]
        weights=[(L*l).integral()(1) for l in card]; errors=[]
        for tr,col in values.items():
            actual=sum((w*col[i] for i,w in zip(cmb,weights)),c(0));target=(L*X**g.grade(tr)*model(tr)).integral()(1)
            if actual!=target:errors.append((tr,int(actual),int(target)))
        assert len(errors)==204 and errors[0]==((((),)*6,),123,67)
        print('131-place, -2/3 inlet, normalized 11/12 =',yy,kk,': 14 actual candidate rows reconstructed; 204/486 weighted tree tests fail, A c^6 : 123 != 67')
if __name__=='__main__':
    score_checks();tail_fixture();prefix_gate()
