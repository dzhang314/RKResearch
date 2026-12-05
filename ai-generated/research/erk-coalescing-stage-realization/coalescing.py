"""Exact replay of a single B-series with m-stage realizations and four-stage approximations through every grade."""
import math,sys,json,hashlib
from functools import cache
from pathlib import Path
from collections import Counter
from sympy.polys.rings import ring
from sympy import QQ
B=Path(__file__).resolve().parent
for p in (B.parent/'erk-accuracy-measures-high-order-trajectory',B.parent,B.parent.parent):
    if (p/'published-tableaux.json').exists():sys.path.insert(0,str(p));break
from tables import Q,table,trees,size,fac,sym
leaf=(); unary=(leaf,)
def finite_stencil(n):
    # Euler samples at 0,...,1; the derivative at 0 on monomials of degrees 0 to n is exactly delta(k=1).
    x=[Q(j,n) for j in range(n+1)];d=[Q(0)]+[Q((-1)**(j+1)*n*math.comb(n,j),j) for j in range(1,n+1)];d[0]=-sum(d)
    assert [sum(w*z**k for w,z in zip(d,x)) for k in range(n+1)]==[0,1]+[0]*(n-1)
    assert sum(w*z**(n+1) for w,z in zip(d,x))==(-1)**(n+1)*math.prod(x[1:])!=0
    A=[[]]+[[z]+[Q(0)]*(j-1) for j,z in enumerate(x[1:],1)]
    s3=[w/8 for w in d];s3[0]+=Q(1,2)
    s4=[-w/2 for w in d];s4[0]-=1;s4.append(2)
    return table(A+[s3,s4],[Q(1,6)]+[Q(0)]*n+[Q(2,3),Q(1,6)])
def weight(tab):
    A,b=tab;s=len(A);nz=[[(j,c) for j,c in enumerate(r) if c] for r in A]
    @cache
    def ph(t):return [math.prod(a) for a in zip(*(ax(u) for u in t))] if t else [Q(1)]*s
    @cache
    def ax(t):
        z=ph(t);return [sum(c*z[j] for j,c in r) for r in nz]
    return cache(lambda t:sum(a*b for a,b in zip(b,ph(t))))
@cache
def third(t):
    return math.prod(Q(1,2)*(u==leaf)+Q(1,8)*(u==unary) for u in t)
@cache
def limiting(t):
    fourth=math.prod(2*third(u)-int(u==leaf)-Q(1,2)*(u==unary) for u in t)
    return Q(1,6)*(t==leaf)+Q(2,3)*third(t)+Q(1,6)*fourth
def polynomials():
    Z,t=ring('t',QQ);c=lambda n,d=1:Z(n)/d
    @cache
    def ph(q):
        # Coordinates in Q[t]; only the one division by t below occurs, and is exact.
        if not q:return (Z.one,)*4
        a=[apply(z) for z in q]
        return tuple(math.prod(row) for row in zip(*a))
    @cache
    def apply(q):
        v=ph(q);dif=(v[1]-v[0]).exquo(t)
        return (Z.zero,t*v[0],v[0]/2+dif/8,2*v[2]-v[0]-dif/2)
    result={}
    for m in range(1,10):
        ds=[]
        for q in trees(m):
            v=ph(q);z=v[0]/6+2*v[2]/3+v[3]/6;constant=z.get((0,),QQ.zero)
            assert str(constant)==str(limiting(q)),(q,constant,limiting(q))
            ds.append(z.degree() if z else -1)
        result[m]=[len(ds),max(ds)]
    return result
def code(t):return '['+''.join(code(c) for c in t)+']'
def main():
    polys=polynomials();samples={}
    for m in range(4,13):
        n=m-3;tab=finite_stencil(n);w=weight(tab)
        for d in range(1,m+1):assert all(w(t)==limiting(t) for t in trees(d)),(m,d)
        # Chain-of-length-two above star n+1 detects first error at tree order n+4=m+1.
        witness=((tuple(leaf for _ in range(n+1)),),);err=w(witness)-limiting(witness)
        assert size(witness)==m+1 and err==((-1)**(n+1)*math.factorial(n)*Q(1,n**n))/24
        samples[m]=dict(stage_count=len(tab[0]),weight_checks=sum(len(trees(d)) for d in range(1,m+1)),
                 first_distinguishing_grade=size(witness),witness_difference=str(err),witness_bracket=code(witness))
    grades5=[]
    for t in trees(5):grades5.append({'tree':code(t),'weight':str(limiting(t)),'exact_flow':str(Q(1,fac(t))),'symmetry':sym(t)})
    assert all(limiting(t)*fac(t)==1 for d in range(1,5) for t in trees(d))
    assert any(q['weight']!=q['exact_flow'] for q in grades5)
    for k in range(1,17):
        w=((tuple(leaf for _ in range(k)),),)
        assert size(w)==k+3 and limiting(w)==(Q(1,24) if k==1 else 0)
    allr=[float((limiting(t)-Q(1,fac(t)))/sym(t)) for t in trees(5)]
    out=dict(polynomials_Qt_to_degree_9=polys,exact_weight_construction_checks=samples,limiting_fifth_grade=grades5,
        limiting_classical_order=4,ordinary_principal_tree_L2=math.sqrt(sum(z*z for z in allr)),grade5_witness='A^2*(c entrywise squared); required by an ordinary order-5 tableau: 1/60; target 0')
    (B/'coalescing.json').write_text(json.dumps(out,indent=1,sort_keys=True)+'\n')
    print('polynomial checks',sum(v[0] for v in polys.values()),'explicit upper realized',samples[12], 'grade5 L2',out['ordinary_principal_tree_L2'])
if __name__=='__main__':main()
