#!/usr/bin/env python3
"""Independent inverse-variational factorization and leading-error replay."""
from split_profiles import *
from pathlib import Path
HOLD=HERE.parent/'erk-near-order-hermite-principal-holdout'
if not HOLD.exists():HOLD=HERE.parent/'hermite-principal-holdout'
sys.path.insert(0,str(HOLD))
from contraction import AnalyticProgram,true_coeff,directional,vadd,vsub,vscale
from run_analytic import lin,norm,dif,lg,stepcheck,cast

def mvm(A,v):
    return tuple(sum(x*y for x,y in zip(row,v))for row in A)
def mm(A,B):
    return tuple(tuple(sum(x*y for x,y in zip(row,col))for col in zip(*B))for row in A)
def madd(A,B):return tuple(vadd(a,b)for a,b in zip(A,B))
def mscale(A,k):return tuple(vscale(v,k)for v in A)
def jacobian_jet(P,t,ys,k):
    """J(h)=D_y f(t+h, y(h)), true along-trajectory coefficients."""
    d=P.d;T=P.tape();cast0=type(ys[0][0]);z=cast0(0);zero=(z,)*d
    for j in range(k+1):T.push(ys[j],t if j==0 else z+1 if j==1 else z)
    cols=[directional(P,T,tuple(cast0(i==j)for i in range(d)),k)for j in range(d)]
    return [tuple(tuple(cols[j][l][i]for j in range(d))for i in range(d))for l in range(k+1)]

def inverse_jet(J):
    d=len(J[0]);cast0=type(J[0][0][0]);zero=tuple((cast0(0),)*d for _ in range(d))
    V=[tuple(tuple(cast0(i==j)for j in range(d))for i in range(d))]
    for k in range(len(J)):
        z=zero
        for j in range(k+1):z=madd(z,mm(V[j],J[k-j]))
        V.append(mscale(z,-cast0(Q(1,k+1))))
    return V

def factorized(P,t,y,p,q,ys=None):
    s,a,ec=spec(p,q);n=p+1
    if ys is None:ys=true_coeff(P,t,y,n)
    V=inverse_jet(jacobian_jet(P,t,ys,s))
    cast0=type(y[0])
    return vscale(mvm(V[-1],ys[q+1]),cast0(-Q(s+1,n)*ec))

def two_terminal_recurrence(P,t,y,p,q,ys=None):
    """Independent heavy-child recurrence with zero all-small terminal."""
    s,a,ec=spec(p,q);n=p+1;d=P.d;cast0=type(y[0]);z=cast0(0);zero=(z,)*d
    if ys is None:ys=true_coeff(P,t,y,n)
    T=P.tape()
    for k in range(s+1):T.push(ys[k],t if k==0 else z+1 if k==1 else z)
    directions={q+1:directional(P,T,vscale(ys[q+1],cast0(ec)),s)}
    for k in range(q+2,n+1):
        v=zero
        for m in range(q+1,k):v=vadd(v,directions[m][k-1-m])
        z0=vscale(v,cast0(Q(1,k)))
        if k<n:directions[k]=directional(P,T,vscale(z0,cast0(-Q(k,n-k))),n-k-1)
    return z0

def check_tree_field():
    """Independent multivariate derivatives: genuinely nonlinear time-dependent polynomial."""
    from itertools import product
    from math import prod
    P=AnalyticProgram(dict(variables=['x','y'],aux=[],equations=[
        '1+x*y+x**3+y*y+t*y',
        '2-x*x+x*y*y+t*x+y**3']))
    polys=(((1,0,0,0),(1,1,1,0),(1,3,0,0),(1,0,2,0),(1,0,1,1)),
           ((2,0,0,0),(-1,2,0,0),(1,1,2,0),(1,1,0,1),(1,0,3,0)),
           ((1,0,0,0),))
    y=(Q(1,3),Q(-2,5));t=Q(1,7);aug=(*y,t);zero=(Q(0),)*3
    @cache
    def partial(a):
        return tuple(sum((Q(c)*prod(factorial(m)//factorial(m-k)*v**(m-k)for m,k,v in zip(ex,a,aug))
                  for c,*ex in row if all(m>=k for m,k in zip(ex,a))),Q(0))for row in polys)
    @cache
    def F(t0):
        if len(t0)>3:return zero
        ff=[F(ch)for ch in t0];ret=zero
        for ii in product(range(3),repeat=len(t0)):
            c=prod((v[i]for v,i in zip(ff,ii)),start=Q(1))
            if c:ret=vadd(ret,vscale(partial(tuple(ii.count(j)for j in range(3))),c))
        return ret
    for p in range(2,21):
        ys=true_coeff(P,t,y,p+1)
        for q in range(max(1,p//2),p):
            z=factorized(P,t,y,p,q,ys);w=two_terminal_recurrence(P,t,y,p,q,ys)
            assert z==w,(p,q,'factor')
            if p<=10:
                s,a,ec=spec(p,q);r=zero
                for t0 in trees(p+1):r=vadd(r,vscale(F(t0),residual(t0,p,q,ec)/fac(t0)/sym(t0)))
                assert r[:2]==z,(p,q,'tree')
        print('p',p,'all splits exact variational factorization matches heavy recurrence'+(' and tree derivatives'if p<=10 else ''),flush=True)

def symbolic_processor():
    # Scalar nonautonomous symbolic check by total derivative, not trajectory integration.
    t,y=S.symbols('t y');f=1+t*y+y*y;J=S.diff(f,y)
    D=lambda x:S.expand(S.diff(x,t)+f*S.diff(x,y))
    v=[y];P=[S.Integer(1)]
    for k in range(10):v.append(D(v[-1]));P.append(S.expand(D(P[-1])-J*P[-1]))
    for p in range(2,10):
        n=p+1
        Z={}
        for q in range(max(1,p//2),p):
            s=p-q-1;Z[q]=(-1)**s*P[s+1]*v[q+1]/factorial(n)
        Z[p]=-v[p+1]/factorial(n) # Taylor
        for q in range(max(1,p//2),p):
            s=p-q-1;G=(-1)**s*P[s]*v[q+1]/factorial(n)
            assert S.expand(D(G)-J*G-Z[q]+Z[q+1])==0
    print('nonautonomous symbolic adjacent processor identity through p=9, including Taylor',flush=True)

if __name__=='__main__':
    check_tree_field()
    symbolic_processor()
