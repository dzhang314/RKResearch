#!/usr/bin/env python3
"""Exact dyadic stochastic rounding, linear arithmetic tape, expected energy.
No exponent-range cutoffs, independently RNE-quantized tableau; h=1, z
a signed power of two, exact field zY. All calculations before each stochastic
round are rational. The output is the increment, not y plus increment."""
from pathlib import Path
import argparse,sys,json,math,random,statistics,itertools,time
from collections import defaultdict
import gmpy2 as G
import numpy as np
from energy import Q,load,sparse,power2,measures,tape_polys,val,add,sc
H=Path(__file__).resolve().parent
def pow2(n):return Q(1<<n)if n>=0 else Q(1,1<<(-n))
def rne(T,q):
    A,b=T
    with G.context(precision=q,round=G.RoundToNearest):
        return tuple(tuple(Q(G.mpfr(x))for x in row)for row in A),tuple(Q(G.mpfr(x))for x in b)
def near(x,q):
    if not x:return x,x,Q(0)
    a=abs(x);e=int(a.numerator).bit_length()-int(a.denominator).bit_length()
    if a<pow2(e):e-=1
    step=pow2(e+1-q);c=a/step;lo=c.numerator//c.denominator
    if c==lo:return x,x,Q(0)
    if x>0:return lo*step,(lo+1)*step,c-lo
    return -(lo+1)*step,-lo*step,1-(c-lo)
def stochastic_round(x,q,rng):
    lo,hi,p=near(x,q)
    if not p:return lo,Q(0),Q(0)
    # Exact Bernoulli with rational probability. Product/add operands are dyadic.
    v=hi if rng.randrange(int(p.denominator))<int(p.numerator)else lo
    return v,v-x,(x-lo)*(hi-x)
def influence(T,z):
    rows,bw=sparse(T);s=len(rows);b=[Q(0)]*s
    for i,v in bw:b[i]=v
    q=[Q(0)]*s;A=list(map(dict,rows))
    for i in reversed(range(s)):q[i]=z*(b[i]+sum(A[j].get(i,Q(0))*q[j]for j in range(i+1,s)))
    return q
def tape(T,z,q,final_add=False):
    # Represent every real intermediate as its exact (y0=1) value and
    # coefficients of previous absolute rounding errors.
    rows,bw=sparse(T);nodes=[];ub=[];u2=pow2(-2*q)
    def rnd(x):
        assert len(x)<=len(ub)+1
        v=u2*(x[0]**2+sum(a*a*b for a,b in zip(x[1:],ub)))
        nodes.append(tuple(x));ub.append(v)
        return x+[Q(0)]*(len(ub)-len(x))+[Q(1)]
    def dot(row,Y):
        x=[Q(0)]
        for k,(j,a)in enumerate(row):
            v=sc(Y[j],a*z)
            if not power2(a):v=rnd(v)
            x=add(x,v)
            if k:x=rnd(x)
        return x
    ys=[]
    for row in rows:
        x=add([Q(1)],dot(row,ys))
        ys.append(rnd(x)if row else x)
    out=dot(bw,ys)
    if final_add:out=rnd(add([Q(1)],out))
    bound=sum(a*a*b for a,b in zip(out[1:],ub));asym=sum(a*a*x[0]**2 for a,x in zip(out[1:],nodes))
    # The absolute-noise DAG and independently derived relative-noise
    # polynomials must agree exactly on their leading normalized variance.
    chk=sum(val(p,z)**2 for lab,p in tape_polys(T))
    assert asym==z*z*chk+(out[0]**2 if final_add else 0)
    return nodes,out,bound,asym
def one(T,z,q,y,rng,base,inf):
    rows,bw=sparse(T);Y=[];pred=Q(0);vv=Q(0);u=pow2(-q)
    def rnd(x,w):
        nonlocal pred,vv
        v,e,V=stochastic_round(x,q,rng);pred+=w*e;vv+=w*w*V
        return v
    def dot(row,w):
        s=Q(0)
        for j,a in row:
            term=rnd(a*z*Y[j],w);s=rnd(s+term,w)
        return s
    for i,row in enumerate(rows):
        v=y+dot(row,inf[i]);Y.append(rnd(v,inf[i])if row else y)
    out=dot(bw,Q(1));e=out-base*y
    assert e==pred,(z,q,y,e,pred)
    scale=u*z*y
    return float(e/scale),float(vv/(scale*scale))
def enumerate_small(T,z,q):
    nodes,out,bound,asym=tape(T,z,q);m=len(nodes);A=Q(0);V=Q(0);expected=Q(0);nleaf=0
    for k in range(1<<(q-1),1<<q):
        y=Q(k,1<<(q-1));den=(pow2(-q)*z*y)**2
        def rec(i,noise,p,vs):
            nonlocal A,V,expected,nleaf
            if i==m:
                err=sum(c*a for c,a in zip(out[1:],noise));A+=p*err/(pow2(-q)*z*y);V+=p*err*err/den;expected+=p*vs/den;nleaf+=1;return
            x=nodes[i][0]*y+sum(c*a for c,a in zip(nodes[i][1:],noise))
            lo,hi,u=near(x,q);w=out[i+1]if i+1<len(out)else Q(0);vv=(x-lo)*(hi-x)
            if not u:rec(i+1,noise+[Q(0)],p,vs);return
            rec(i+1,noise+[lo-x],p*(1-u),vs+w*w*vv)
            rec(i+1,noise+[hi-x],p*u,vs+w*w*vv)
        rec(0,[],Q(1),Q(0))
    N=1<<(q-1);assert A==0 and V==expected
    assert V/N<=bound/(pow2(-2*q)*z*z)
    return V/N,nleaf
def exact_controls(inv):
    for m in ('Heun','Midpoint','RK2 a=0.1'):
        for q in (3,4,5):
            for z in (Q(-1,2),Q(-1),Q(-2)):
                v,n=enumerate_small(rne(inv[m][2],q),z,q)
                print('exact',m,q,str(z),str(v),'paths',n,flush=True)
def mc(T,z,q,N,seed):
    T=rne(T,q);ns,out,bd,a=tape(T,z,q);u=pow2(-q);bound=bd/(u*u*z*z);pred=a/(z*z);inf=influence(T,z)
    rng=random.Random(seed);vals=[]
    for _ in range(N):
        y=Q(rng.randrange(1<<(q-1),1<<q),1<<(q-1));e,v=one(T,z,q,y,rng,out[0],inf)
        vals.append((e,e*e,v,e*e-v))
    v=np.array(vals);n=v.shape[0];mean=np.mean(v,axis=0);se=np.std(v,axis=0,ddof=1)/math.sqrt(n)
    # A systematic transfer bug would show in this paired zero-mean contrast;
    # every path already passed the independent exact additive identity.
    return {'draws':N,'meanNormalizedBias':float(mean[0]),'biasSE':float(se[0]),
            'meanSquaredError':float(mean[1]),'mseSE':float(se[1]),
            'conditionalVarianceMean':float(mean[2]),'conditionalVarianceSE':float(se[2]),
            'pairedMseMinusVariance':float(mean[3]),'pairedSE':float(se[3]),
            'finiteBound':float(bound),'relativeModel':float(pred),
            'boundExact':str(bound),'relativeModelExact':str(pred),
            'varianceRatioToBound':float(mean[2]/float(bound))if bound else None}
def main():
    p=argparse.ArgumentParser();p.add_argument('table_dir',type=Path);p.add_argument('baseline',type=Path);p.add_argument('--draws',type=int,default=512);p.add_argument('--q',nargs='*',type=int,default=[8,16]);p.add_argument('--all',action='store_true');p.add_argument('--resume',action='store_true');arg=p.parse_args()
    inv=load(arg.table_dir.resolve(),arg.baseline.resolve());exact_controls(inv)
    names=list(inv)if arg.all else ['Euler','Heun','Midpoint','RK2 a=0.1','RK2 a=0.01','RK2 a=100','RK4','RK4 3/8',
      'ERK5 u=0.3','ERK5 u=10','Butcher 5','Higham-Hall 5','Higham-Hall S 5','Bogacki-Shampine 5','Cash-Karp 5','Dormand-Prince 5','Fehlberg 5',
      'Dormand-Prince 65 (6)','DVERK 65 (6)','Butcher 6','midpoint extrap 6','Euler extrap 6','Fehlberg 8','Verner 8']
    resultfile=H/'stochastic-results.json'
    data=json.loads(resultfile.read_text()) if arg.resume and resultfile.is_file() else {}
    Z=(Q(-1,16),Q(-1,2),Q(-1),Q(-2))
    for i,m in enumerate(names):
        p,f,T=inv[m];d=data.setdefault(m,{})
        for q in arg.q:
            for j,z in enumerate(Z):
                if f'{q}|{z}' in d:continue
                rec=mc(T,z,q,arg.draws,71239+100003*i+1009*q+19*j);d[f'{q}|{z}']=rec
        print('mc',m,p,'cells',len(d),flush=True)
        (H/'stochastic-results.json').write_text(json.dumps(data,sort_keys=True,separators=(',',':'))+'\n')
if __name__=='__main__':main()
