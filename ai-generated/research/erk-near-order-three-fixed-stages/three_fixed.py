"""Exact rational verification of the coalescing head + three fixed stages construction. No fitting."""
from pathlib import Path
import sys,json,gzip,hashlib,math,argparse
from functools import cache
from concurrent.futures import ProcessPoolExecutor
import gmpy2 as G
import sympy as S
B=Path(__file__).resolve().parent
for p in (B.parent/'erk-near-order-p-stage-closure',B.parent/'near_order',B.parent.parent/'near_order'):
    if (p/'near_order.py').exists():sys.path.insert(0,str(p));break
from near_order import Q,trees,size,fac,integ,weight
def regular(p):
    r=p-3;v=Q(r+1,r+3);u=v*Q(r+1,r+2);return [u,v,Q(1)]
def poly(P,x):return sum(z*x**k for k,z in enumerate(P))
def prim(P,x):return sum(z*x**(j+1)/(j+1) for j,z in enumerate(P))
def mul(P,x):return [q-x*v for q,v in zip([0]+P,P+[0])]
def hermite(p):
    r=p-3;loc=regular(p)
    @cache
    def Y(t,i):
        rho=size(t);P=[Q(rho*int(rho==d+1),fac(t)) for d in range(r)];W=[Q(0)]*r+[Q(1)]
        for j in range(i):
            x=loc[j];stage=math.prod(Y(k,j) for k in t)
            delta=(stage-poly(P,x))/poly(W,x)
            P=[a+delta*w for a,w in zip(P+[0],W)];W=mul(W,x)
        return prim(P,loc[i] if i<3 else Q(1))
    return lambda t:Y(t,3)
def identities():
    r=S.Symbol('r',positive=True);v=(r+1)/(r+3);u=v*(r+1)/(r+2)
    f=S.factor
    assert f(1/(r+3)-(v+1)/(r+2)+v/(r+1))==0
    assert f(v**(r+1)*(v/(r+2)-u/(r+1)))==0
    # beta_v v^r, beta_1, a_vu u^r/v^r and a_1u u^r -- no nonalgebraic cancellations necessary.
    V=(r+3)/(2*(r+1)*(r+2));C=1/(2*(r+2));L=v/(r+1);N=-1/(r+1)
    assert f(V+C-1/(r+1))==0 and f(v*V+C-1/(r+2))==0
    assert f((1/(r+2)-v/(r+1))/(u-v)-N)==0 and f(V*L+C*N)==0
    const=f(1/r-(1/u+1/v+1)/(r+1)+(1/(u*v)+1/u+1/v)/(r+2)-1/(u*v)/(r+3))
    assert f(const-2/(r*(r+1)**2*(r+2)))==0
    return str(const)
def ordinary(job):
    p,den=job;r=p-3;t=Q(1,den);c=[Q(0)]+[t**(1<<(r-i)) for i in range(2,r+1)]+regular(p)
    A=[integ(c[:i],v) if i else () for i,v in enumerate(c)];b=integ(c,Q(1));W=weight(A,b)
    M=max(abs(x) for row in [*A,b] for x in row);K=(1<<(r-1))-1
    ac=[sum(a*z for a,z in zip(row,c)) for row in A]
    # Here physical stage 2 is an Euler step and only its second-stage defect survives (for any p>=4).
    assert sum(bj*x for bj,x in zip(b,ac))-Q(1,6)==-b[1]*c[1]**2/2
    worst=Q(0);H=hashlib.sha256();out=[];rms=[]
    for n in range(1,p+1):
        peak=Q(0);neq=0;tag=None
        for tau in trees(n):
            z=W(tau)*fac(tau)-1;H.update(G.to_binary(z))
            if z:neq+=1
            if abs(z)>peak:peak=abs(z);tag=str(tau)
        worst=max(peak,worst);out.append([n,len(trees(n)),neq,float(peak),tag])
    if r==1:assert worst==0
    else:assert worst>0 and b[0]!=0
    if den>=10**20:assert worst<Q(2,den)
    return dict(p=p,reciprocal_epsilon=den,max_rel_error=float(worst),max_rel_div_epsilon=float(worst/t),
          chain3_rel_div_epsilon=float(-3*b[1]*c[1]**2/t),entry_max_log10=float(G.log10(M)),
          M_times_epsilon_to_exponent=float(M*t**K),first_output_times_signed_power=float((-1)**(r-1)*b[0]*t**K),
          all_residuals_sha256_gmp_binary=H.hexdigest(),by_grade=out)
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--jobs',type=int,default=2);cfg=ap.parse_args();C=identities();limits={}
    for p in range(4,13):
        W=hermite(p);n=0
        for j in range(1,p+1):
            for tau in trees(j):
                assert W(tau)*fac(tau)==1,(p,j,tau);n+=1
        tau=()
        for _ in range(p):tau=(tau,)
        assert size(tau)==p+1 and W(tau)==0
        limits[p]=dict(all_trees_exact=n,next_chain=0,final_nodes=list(map(str,regular(p))),coefficient_exponent=(1<<(p-4))-1)
    jobs=[(p,k) for p in range(4,11) for k in (10,100,1000)]+[(11,10),(11,1000),(5,10**20),(5,10**30)]
    with ProcessPoolExecutor(max_workers=cfg.jobs) as pool:data=list(pool.map(ordinary,jobs))
    d=dict(symbolic_first_output_constant=C,confluent_checks=limits,ordinary=data,number_of_ordinary_order_residuals=sum(sum(r[1] for r in a['by_grade']) for a in data))
    with gzip.GzipFile(filename='',fileobj=open(B/'three-fixed.json.gz','wb'),mode='wb',mtime=0) as f:
        f.write(json.dumps(d,sort_keys=True,separators=(',',':'),allow_nan=False).encode())
    print('confluent',sum(a['all_trees_exact'] for a in limits.values()),'ordinary',d['number_of_ordinary_order_residuals'])
    for o in data:
        if o['reciprocal_epsilon'] in (1000,10**30):print(o['p'],o['reciprocal_epsilon'],o['max_rel_error'],o['entry_max_log10'],o['chain3_rel_div_epsilon'])
if __name__=='__main__':main()
