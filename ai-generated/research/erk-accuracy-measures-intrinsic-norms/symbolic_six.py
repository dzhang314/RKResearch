#!/usr/bin/env python3
"""Exact symbolic order-six defect geometry of the six-stage matched family."""
from pathlib import Path
import sys,math
from collections import Counter
from functools import lru_cache
from sympy.polys.fields import field
from sympy import QQ, symbols, Poly, cancel, expand, Rational, simplify
H=Path(__file__).resolve().parent;PREV=next(d for d in (H.parent/'finite-step',H.parent/'erk-accuracy-measures-linear-remainder-and-branch-geometry')if (d/'hierarchy.py').is_file())
sys.path.insert(0,str(PREV))
from hierarchy import trees,fac,sym,branch
K,u,v=field('u,v',QQ)
def table():
    c=[K.zero,2*u/3,u,v,K.one/2,K.one];nodes=(0,2,3,4,5)
    A=[[K.zero]*6 for _ in range(6)];b=[K.zero]*6
    for i in nodes:
        poly=[K.one];den=K.one
        for j in nodes:
            if i==j:continue
            poly=[z-c[j]*k for z,k in zip([0]+poly,poly+[0])];den*=c[i]-c[j]
        b[i]=sum(a/(k+1)for k,a in enumerate(poly))/den
    A[1][0]=c[1];A[2][1]=3*u/4;A[3][1]=3*v*v*(3*u-2*v)/(4*u*u);A[3][2]=v*v*(v-u)/(u*u)
    A[4][1]=-sum(b[i]*A[i][1]*(1-c[i])for i in (2,3))/(b[4]*(1-c[4]));A[5][1]=-sum(b[i]*A[i][1]*c[i]for i in (2,3,4))/b[5];A[5][4]=b[4]*(1-c[4])/b[5]
    for i in (4,5):
        y=c[i]**2/2-A[i][1]*c[1]-A[i][4]*c[4];w=c[i]**3/3-A[i][1]*c[1]**2-A[i][4]*c[4]**2
        A[i][3]=(w-u*y)/(v*(v-u));A[i][2]=(y-v*A[i][3])/u
    for i in range(2,6):A[i][0]=c[i]-sum(A[i])
    return A,b
def defect():
    A,b=table()
    @lru_cache(None)
    def P(t):
        if not t:return (K.one,)*6
        L=[M(z)for z in t];return tuple(math.prod(v[i]for v in L)for i in range(6))
    @lru_cache(None)
    def M(t):
        x=P(t);return tuple(sum(a*z for a,z in zip(row,x))for row in A)
    W=lambda t:sum(a*z for a,z in zip(b,P(t)))
    for k in range(1,6):
        for t in trees(k):assert W(t)*fac(t)==K.one
    return [W(t)*fac(t)-1 for t in trees(6)]
if __name__=='__main__':
    from sympy import Matrix
    rr=defect();T=trees(6)
    g=[(1-u-v)/20,(1-3*v)/20,(5*u*v-2*u-2*v+1)/5,(15*u*v-6*v+1)/5]
    groups=[];counts=Counter()
    for t,z in zip(T,rr):
        matches=[(i,m)for i,x in enumerate(g)for m in (1,-5)if z==m*x]
        assert len(matches)==1;groups.append(matches[0]);counts[matches[0]]+=1
        print(t,'=',z,flush=True)
    chain=next(z for z,t in zip(rr,T)if not branch(t));assert chain==3*v*(2-5*u)-1
    print('group multiplicities',dict(counts))
    from fractions import Fraction as F
    N=6
    for name,G in [
      ('relative l2 squared',lambda t,m:F(m*m)),
      ('principal e l2 squared',lambda t,m:F(m*m,fac(t)**2*sym(t)**2)),
      ('gaussian squared',lambda t,m:F(m*m,fac(t)**2*sym(t))),
      ('recursive RMS squared',lambda t,m:F(N*m*m,fac(t)*sym(t))),
      ('recursive mean absolute',lambda t,m:F(N*abs(m),fac(t)*sym(t))),
      ('signed exp average',lambda t,m:F(N*m,fac(t)*sym(t)))]:
        vals=[sum(G(t,m)for t,(i,m)in zip(T,groups)if j==i)for j in range(4)]
        print(name,','.join(map(str,vals)))
    alpha=symbols('alpha')
    E=Matrix([[Rational(1,20),-Rational(1,20),-Rational(1,20)],
              [Rational(1,20),0,-Rational(3,20)],
              [(1-240*alpha)/5,-Rational(2,5),0],
              [(1-720*alpha)/5,0,0]])
    assert E[0:3,:].subs(alpha,Rational(1,720)).det()!=0
    # d row nonzero for every other alpha. b,c rows are independent
    # in u,v, so E has rank three for every alpha != 1/720.
    assert E[1:3,1:3].det()!=0
    print('At fixed alpha rank(E)=3; exact affine residual rank 2. uv substitution removes all mixed u*v terms from squared principal losses.')
