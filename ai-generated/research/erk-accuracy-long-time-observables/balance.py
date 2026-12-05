#!/usr/bin/env python3
"""Signed quadratic flow-balance coefficients. Exact local polynomial replay,
independent reference-state moments, no chaotic pointwise comparison."""
from prepare import BASE,Q,trees,fac,sym,canon,grafts
from pathlib import Path
from functools import cache
import json,math,itertools,gzip
import numpy as np
D=json.loads((BASE/'design.json').read_text());M=json.loads((BASE/'methods.json').read_text())
def add(a,b,c=Q(1)):return tuple(x+c*y for x,y in zip(a,b))
def prod(a,b):return tuple(x*y for x,y in zip(a,b))
def sc(a,c):return tuple(c*x for x in a)
@cache
def visible(t):return len(t)<=2 and all(visible(u)for u in t)
def pairs(n):
    a={k:[canon(t)for t in trees(k)if visible(t)]for k in range(1,n)}
    out=[]
    for k in range(1,n//2+1):
        l=n-k
        for i,t in enumerate(a[k]):
            for j,u in enumerate(a[l]):
                if k==l and j<i:continue
                out.append((t,u,1 if t==u else 2))
    return out
def gettab(name):
    z=M[name];return tuple(tuple(map(Q,a))for a in z['A']),tuple(map(Q,z['b']))
def coeffs(name):
    A,b=gettab(name);s=len(b);p=M[name]['order']
    @cache
    def ph(t):
        if not t:return(Q(1),)*s
        return tuple(math.prod(v)for v in zip(*(ap(u)for u in t)))
    @cache
    def ap(t):return tuple(sum(a*w for a,w in zip(r,ph(t)))for r in A)
    @cache
    def w(t):return sum(a*b0 for a,b0 in zip(b,ph(t)))
    def c(t,u,m):return m*(w(t)*w(u)-w(canon(t+(u,)))-w(canon(u+(t,))))/(sym(t)*sym(u))
    out=[]
    for n in (p+1,p+2):
        out.append([(t,u,v)for t,u,m in pairs(n)if (v:=c(t,u,m))])
    return out

def exactF(model,y):
    x,v,z=y;zero=(Q(0),)*3
    @cache
    def F(t):
        if not visible(t):return zero
        if not t:
            return (10*(v-x),28*x-v-x*z,x*v-Q(8,3)*z)if model==3 else(-v-z,x+v/5,Q(1,5)+z*(x-Q(57,10)))
        a,b,c=F(t[0])
        if len(t)==1:
            return (10*(b-a),(28-z)*a-b-x*c,v*a+x*b-Q(8,3)*c)if model==3 else(-b-c,a+b/5,z*a+(x-Q(57,10))*c)
        aa,bb,cc=F(t[1])
        return (Q(0),-a*cc-c*aa,a*bb+b*aa)if model==3 else(Q(0),Q(0),a*cc+c*aa)
    return F

def rhs_coeff(model,Y,k):
    x,v,z=Y[k];xz=sum(Y[j][0]*Y[k-j][2]for j in range(k+1))
    if model==3:
        xy=sum(Y[j][0]*Y[k-j][1]for j in range(k+1))
        return(10*(v-x),28*x-v-xz,xy-Q(8,3)*z)
    return(-v-z,x+v/5,(Q(1,5)if not k else Q(0))+xz-Q(57,10)*z)

def direct_series(name,model,y):
    A,b=gettab(name);p=M[name]['order'];z=(Q(0),)*3;K=[];S=[]
    for row in A:
        v=[z]*(p+1)
        for j,a in enumerate(row):
            if a:
                for k in range(p+1):v[k]=add(v[k],K[j][k],a)
        Y=[y]+v[:-1];S.append(v)
        K.append([rhs_coeff(model,Y,k)for k in range(p+1)])
    L=[z]*(p+1)
    for j,a in enumerate(b):
        if a:
            for k in range(p+1):L[k]=add(L[k],K[j][k],a)
    T=[]
    for k in range(p+1):
        u=z
        for n in range(k+1):u=add(u,prod(L[n],L[k-n]))
        for i,a in enumerate(b):
            if a:
                for n in range(k+1):u=add(u,prod(S[i][n],K[i][k-n]),-2*a)
        T.append(u)
    assert not any(any(x)for x in T[:p-1])
    return T[p-1:]

def exact_check(C):
    checks=[]
    for model in (3,4):
        y=(Q(7,8),Q(-5,4),Q(11,8));F=exactF(model,y)
        for name,L in C.items():
            ref=direct_series(name,model,y)
            out=[]
            for z in L:
                a=(Q(0),)*3
                for t,u,c in z:a=add(a,prod(F(t),F(u)),c)
                out.append(a)
            assert out==ref,(model,name,out,ref)
            checks.append([model,name])
    return checks

def scalar(q):
    q=Q(q);return np.longdouble(str(q.numerator))/np.longdouble(str(q.denominator))
def arrays(model,X):
    x,v,z=X.T;zero=np.zeros_like(X);s=lambda a,b,c:np.stack((a,b,c),axis=-1)
    @cache
    def F(t):
        if not visible(t):return zero
        if not t:
            return s(10*(v-x),28*x-v-x*z,x*v-scalar(Q(8,3))*z)if model==3 else s(-v-z,x+v/5,scalar(Q(1,5))+z*(x-scalar(Q(57,10))))
        a,b,c=F(t[0]).T
        if len(t)==1:
            return s(10*(b-a),(28-z)*a-b-x*c,v*a+x*b-scalar(Q(8,3))*c)if model==3 else s(-b-c,a+b/5,z*a+(x-scalar(Q(57,10)))*c)
        aa,bb,cc=F(t[1]).T
        return s(np.zeros_like(a),-a*cc-c*aa,a*bb+b*aa)if model==3 else s(np.zeros_like(a),np.zeros_like(a),a*cc+c*aa)
    @cache
    def avg0(t,u):
        return np.mean(F(t)*F(u),axis=0,dtype=np.longdouble)
    def avg(t,u):return avg0(t,u)if repr(t)<=repr(u)else avg0(u,t)
    @cache
    def der(t,u):
        z=np.zeros(3,dtype=np.longdouble)
        for v in grafts(t):
            if visible(v):z+=avg(v,u)
        for v in grafts(u):
            if visible(v):z+=avg(t,v)
        return z
    return avg,der

def moment(C,model,path):
    rr=[]
    for l in path.read_text().splitlines():
        if l.startswith('S\t'):rr.append(l.split('\t')[5:])
    X=np.array(rr,dtype=np.longdouble);assert X.shape[1]==3 and len(X)>3000
    avg,der=arrays(model,X);ans={}
    for name,L in C.items():
        res=[]
        for z in L:
            s=np.zeros(3,dtype=np.longdouble)
            for t,u,c in z:s+=scalar(c)*avg(t,u)
            res.append(s)
        d=np.zeros(3,dtype=np.longdouble)
        for t,u,c in L[0]:d+=scalar(c)*der(t,u)
        ans[name]=dict(leading=list(map(float,res[0])),rawNext=list(map(float,res[1])),
             modifiedNext=list(map(float,res[1]-d/2)),flowDerivativeBoundary=list(map(float,d)),
             sampleStates=len(X))
    return ans

def main():
    names=[name for name,v in M.items()if v['index']<20];C={n:coeffs(n)for n in names}
    checks=exact_check(C);assert len(checks)==40
    D0={}
    for spec in D['chaotic']:
        model=spec['code'];D0[str(model)]={}
        for i,h in enumerate(spec['referenceHs'],1):
            path=BASE/'cache'/f'C-{model}-{h.replace("/","_")}-{i}.tsv'
            D0[str(model)][str(i)]=moment(C,model,path)
            print(spec['id'],'reference',i,'moment states',next(iter(D0[str(model)][str(i)].values()))['sampleStates'],flush=True)
    # The ordered-pair Frobenius norm of the conventional degree-(p+1)
    # quadratic-defect coefficients. Used only as comparator.
    norms={}
    for n,L in C.items():norms[n]=math.sqrt(float(sum(c*c/(1 if t==u else 2)for t,u,c in L[0])))
    ans=dict(exactStageSeriesChecks=checks,referenceMoments=D0,quadraticPairL2=norms)
    (BASE/'balance.json').write_text(json.dumps(ans,sort_keys=True,indent=1,allow_nan=False)+'\n')
if __name__=='__main__':main()
