"""Uniform Euler head + three fixed Hermite tail. Exact rational replay, no fitting."""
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

def method(p,t):
    r=p-3;v=Q(r+1,r+3);u=v*Q(r+1,r+2)
    c=[i*t for i in range(r)]+[u,v,Q(1)]
    A=[(t,)*i if i<r else integ(c[:i],c[i]) for i in range(p)];b=integ(c,Q(1))
    assert t>0 and all(x<y for x,y in zip(c,c[1:]))
    assert all(sum(row)==ci for row,ci in zip(A,c))
    return c,A,b

def relative(A,b):
    """All componentwise relative derivatives of each elementary weight as exact rationals."""
    keys=[(i,j) for i,row in enumerate([*A,b]) for j,a in enumerate(row) if a];K=len(keys);key={x:j for j,x in enumerate(keys)}
    p=len(b);Z=(Q(0),)*K
    def combine(row,vals,i):
        value=Q(0);d=list(Z)
        for j,a in enumerate(row):
            if not a:continue
            z,g=vals[j];v=a*z;value+=v
            d[key[i,j]]+=v
            for k,h in enumerate(g):
                if h:d[k]+=a*h
        return value,tuple(d)
    @cache
    def ax(t):
        V=ph(t);return [combine(row,V,i) for i,row in enumerate(A)]
    @cache
    def ph(t):
        if not t:return [(Q(1),Z)]*p
        rows=[ax(s) for s in t];ret=[]
        for k in range(p):
            x=Q(1);d=Z
            for r in rows:
                y,g=r[k];d=tuple(a*y+x*b for a,b in zip(d,g));x*=y
            ret.append((x,d))
        return ret
    return lambda t:combine(b,ph(t),p)
def perturb(A,b,t,eta,ts):
    p=len(b)
    def sg(i,j):return 1 if hashlib.sha256(f'{p}:{i}:{j}'.encode()).digest()[0]%2 else -1
    Ap=[tuple(a*(1+eta*sg(i,j)) for j,a in enumerate(row))for i,row in enumerate(A)]
    bp=[a*(1+eta*sg(p,j)) for j,a in enumerate(b)]
    W=weight(A,b);Wp=weight(Ap,bp)
    change=max(fac(tt)*abs(Wp(tt)-W(tt)) for tt in ts)
    leaf_pert=sum(a*(1+eta*(1 if a>=0 else -1)) for a in b)-1
    assert leaf_pert==eta*sum(map(abs,b))
    return change,leaf_pert

def run(job):
    p,D=job;r=p-3;L=r-1;t=Q(1,D);c,A,b=method(p,t);W=weight(A,b)
    assert all(sum(w*x**k for w,x in zip(b,c))==Q(1,k+1) for k in range(p))
    all_t=[tt for n in range(1,p+1) for tt in trees(n)];H=hashlib.sha256()
    dmax=Q(0);by=[]
    for n in range(1,p+1):
        vals=[]
        for tt in trees(n):
            z=fac(tt)*W(tt)-1;H.update(G.to_binary(z));vals.append(abs(z))
        x=max(vals);dmax=max(x,dmax);by.append([n,len(vals),sum(v!=0 for v in vals),float(x)])
    B1=sum(map(abs,b));M=max(abs(a) for row in [*A,b] for a in row)
    F=Q(2,r*(r+1)**2*(r+2));Bc=F*2**(r-1)/math.factorial(r-1)
    bscaled=[b[j]*t**L for j in range(r)];bc_expected=[(-1)**(r-j-1)*F/(math.factorial(j)*math.factorial(r-j-1)) for j in range(r)]
    expected3=-3*(Q(r+1)-Q(r+3,r+1)**r)/Q(2*(r+2));assert expected3<0
    e3=6*W((((),),))-1
    assert e3==-3*t*sum(bj*cj for bj,cj in zip(b[:r],c[:r]))
    if D>=10**12:
        assert abs(e3/t-expected3)<Q(1,10000)
        assert abs(B1*t**L/Bc-1)<Q(1,10000)
        assert max(abs(v-w) for v,w in zip(bscaled,bc_expected))<Q(1,10000)
    out=dict(p=p,reciprocal_epsilon=D,total_checks=len(all_t),by_grade=by,normalized_max=float(dmax),delta_div_t=float(dmax/t),
             max_raw_entry=float(M),max_raw_entry_scaled=float(M*t**L),absolute_output_sum_scaled=float(B1*t**L),absolute_output_sum_scaled_limit=str(Bc),
             relative_chain3_error_div_t=float(e3/t),relative_chain3_limit=str(expected3),hash_exact_gmp_residuals=H.hexdigest())
    if p<=9 and D in (100,10000,10**12):
        Aabs=[tuple(map(abs,row))for row in A];babs=tuple(map(abs,b));Wa=weight(Aabs,babs);Wr=relative(A,b)
        m0=Q(0);m1=Q(0);t0=t1=None;J=hashlib.sha256()
        for tt in all_t:
            v,g=Wr(tt);ft=fac(tt);assert v==W(tt)
            k=ft*sum(map(abs,g));l=ft*Wa(tt);J.update(G.to_binary(k));J.update(G.to_binary(l))
            if k>m0:m0=k;t0=tt
            if l>m1:m1=l;t1=tt
        assert m0>=B1
        eta=t**(L+1);change,leaf=perturb(A,b,t,eta,all_t)
        out['sensitivity']=dict(componentwise_relative_Jacobian_max=float(m0),relative_Jac_scaled=float(m0*t**L),relative_Jac_witness=repr(t0),
                                unsigned_monomial_max_log10=float(G.log10(m1)),unsigned_monomial_scaled=float(m1*t**(L*(p-1))),unsigned_monomial_witness=repr(t1),
                                finite_adversarial_weight_relative_eta=str(eta),deterministic_all_entry_relative_change_scaled=float(change/(eta*t**(-L))),
                                exact_leaf_weight_worst_scaled=float(leaf/(eta*t**(-L))),hash_exact_Jac_abs_mass=J.hexdigest())
    return out

def symbolic():
    r=S.Symbol('r',positive=True);v=(r+1)/(r+3);u=v*(r+1)/(r+2)
    F=S.factor(1/r-(1/u+1/v+1)/(r+1)+(1/(u*v)+1/u+1/v)/(r+2)-1/(u*v)/(r+3))
    assert F==2/(r*(r+1)**2*(r+2))
    Iv=S.factor(1/r-v/((r+1)*u));assert Iv==1/(r*(r+1)**2)
    # r>=7 follows (1+2/(r+1))^r<e^2<8<=r+1; finite remaining cases.
    assert all(Q(n+3,n+1)**n<n+1 for n in range(2,7))
    # Exact discrete summation polynomial leading-coefficient identities in Newton basis.
    i=S.Symbol('i')
    for k in range(20):
        P=math.prod(i-j for j in range(k+1))/(k+1)
        assert S.expand(P.subs(i,i+1)-P-math.prod(i-j for j in range(k)))==0
    return {'output_constant':str(F),'v_stage_integral_scaled':str(Iv),'discrete_antiderivative_checks':20}

def main():
    c=argparse.ArgumentParser();c.add_argument('--jobs',type=int,default=2);op=c.parse_args()
    sym=symbolic()
    jobs=[(p,D)for p in range(5,13)for D in (100,10000,10**12)]+[(5,10**30),(12,10**30)]
    with ProcessPoolExecutor(max_workers=op.jobs)as pool:R=list(pool.map(run,jobs))
    for a in R:
        print(a['p'],a['reciprocal_epsilon'],a['delta_div_t'],a['max_raw_entry_scaled'],a.get('sensitivity',{}).get('relative_Jac_scaled'),flush=True)
    data=dict(symbolic=sym,total_exact_tree_checks=sum(a['total_checks']for a in R),jacobian_and_mass_checks=sum(a['total_checks']for a in R if 'sensitivity'in a),results=R)
    with gzip.GzipFile(filename='',fileobj=open(B/'uniform-head.json.gz','wb'),mode='wb',mtime=0) as f:f.write(json.dumps(data,sort_keys=True,separators=(',',':'),allow_nan=False).encode())
if __name__=='__main__':main()
