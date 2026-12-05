"""Exact rational tableaux, rooted-tree checks and scalar predictor definitions."""
from fractions import Fraction as F
from functools import cache
from pathlib import Path
from collections import Counter
import json,math,itertools
import gmpy2 as G
B=Path(__file__).resolve().parent
Q=G.mpq
def table(A,b):return tuple(tuple(Q(x) for x in row[:i]) for i,row in enumerate(A)),tuple(Q(x) for x in b)
def assemble(branches):
    A=[];b=[]
    for (rows,w),factor in branches:
        n=len(b)
        A.extend([[Q(0)]*n+list(row) for row in rows]);b.extend(factor*x for x in w)
    return table(A,b)
def double(t):
    A,b=t;s=len(b)
    return table([[x/2 for x in row] for row in A]+[[x/2 for x in b]+[x/2 for x in row] for row in A],[x/2 for x in b]*2)
def richardson(t,p):
    m=2**p
    return assemble([(t,Q(-1,m-1)),(double(t),Q(m,m-1))])
def midpoint_branch(n):
    # Smoothed modified midpoint: U_0=y, U_1=y+h f(U_0)/n,
    # U_{i+1}=U_{i-1}+2h f(U_i)/n; output (U_n+U_{n-1}+h f(U_n)/n)/2.
    A=[[],[Q(1,n)]]
    for i in range(1,n):
        A.append(A[i-1]+[Q(0)]*(i-len(A[i-1]))+[Q(2,n)])
    b=[(x+y)/2 for x,y in zip(A[-1]+[Q(1,n)],A[-2]+[Q(0)]*2)]
    return table(A,b)
def midpoint(p):
    ns=list(range(2,p+1,2))
    return assemble([(midpoint_branch(n),math.prod(Q(n*n,n*n-k*k) for k in ns if k!=n)) for n in ns])
def ee(p):
    ns=range(1,p+1)
    return assemble([(table([[Q(1,n)]*i for i in range(n)],[Q(1,n)]*n),math.prod(Q(n,n-k) for k in ns if n!=k)) for n in ns])
def load():
    pub=json.loads((B/'published-tableaux.json').read_text());raw={k:table(v['A'],v['b']) for k,v in pub.items()}
    opts={}
    def add(n,p,f,t,group='published'):opts[n]={'p':p,'family':f,'tab':t,'group':group}
    for k,n,f in [('BuRK65','Butcher 5','Butcher RK65'),('HH5','Higham-Hall 5','Higham-Hall'),('HH5S','Higham-Hall S 5','Higham-Hall'),('BS5','Bogacki-Shampine 5','Bogacki-Shampine'),('CK5','Cash-Karp 5','Cash-Karp'),('DP5','Dormand-Prince 5','Dormand-Prince 54'),('Fehlberg45','Fehlberg 5','Fehlberg 45')]:
        add(n,5,f,raw[k])
    for key,label in [('rkdp65','Dormand-Prince 65'),('rkv65','Verner 65'),('dverk65','DVERK 65')]:
        add(label+' (5)',5,label,raw[key+'.other']);add(label+' (6)',6,label,raw[key])
    a=[[],['1/3'],['0','2/3'],['1/12','1/3','-1/12'],['-1/16','9/8','-3/16','-3/8'],['0','9/8','-3/8','-3/4','1/2'],['9/44','-9/11','63/44','18/11','0','-16/11']]
    but6=table(a,['11/120','0','27/40','27/40','-4/15','-4/15','11/120']);add('Butcher 6',6,'Butcher RK76',but6)
    for p in (7,8):
        add('Fehlberg '+str(p),p,'Fehlberg 78',raw['RKF78-'+str(p)])
        add('Verner '+str(p),p,'Verner 78',raw['rkv78'+('.other' if p==8 else '')])
    rk4=table([[],['1/2'],[0,'1/2'],[0,0,1]],['1/6','1/3','1/3','1/6'])
    add('RK4 step-doubling 5',5,'step-doubling RK4',richardson(rk4,4),'extrapolation')
    for p in (6,8):add('midpoint extrap '+str(p),p,'midpoint extrapolation',midpoint(p),'extrapolation')
    add('Butcher 6 doubled 7',7,'step-doubling Butcher',richardson(but6,6),'extrapolation')
    for p in (5,6,7,8):add('Euler extrap '+str(p),p,'Euler extrapolation',ee(p),'extrapolation')
    return opts
@cache
def size(t):return 1+sum(map(size,t))
@cache
def trees(n):
    if n==1:return ((),)
    tprev=[t for k in range(1,n) for t in trees(k)]
    def part(r,start):
        if r==0:yield ()
        for j in range(start,len(tprev)):
            x=tprev[j];k=size(x)
            if k>r:break
            for z in part(r-k,j):yield (x,)+z
    return tuple(part(n-1,0))
@cache
def fac(t):return size(t)*math.prod(map(fac,t))
@cache
def sym(t):return math.prod(map(sym,t))*math.prod(map(math.factorial,Counter(t).values()))
def analyze(m):
    A,b=m['tab'];p=m['p'];s=len(b); nz=[[(j,v) for j,v in enumerate(row) if v] for row in A]
    @cache
    def phi(t):return [math.prod(row) for row in zip(*(a_phi(c) for c in t))] if t else [Q(1)]*s
    @cache
    def a_phi(t):
        z=phi(t);return [sum(v*z[j] for j,v in row) for row in nz]
    def wt(t):return sum(x*y for x,y in zip(b,phi(t)))
    for n in range(1,p+1):
        for t in trees(n):assert wt(t)*fac(t)==1,(m['family'],n,t,wt(t))
    order=trees(p+1);e=[(wt(t)-Q(1,fac(t)))/sym(t) for t in order]
    assert any(e),(m['family'],p)
    rel=[wt(t)*fac(t)-1 for t in order];chain=next(i for i,t in enumerate(order) if fac(t)==math.factorial(p+1))
    maj=[]
    for row in nz:maj.append(1+sum(abs(a)*maj[j] for j,a in row))
    out=dict(order=p,stages=s,family=m['family'],group=m['group'],conditions=sum(len(trees(n)) for n in range(1,p+1)),next_order_fails=sum(v!=0 for v in e),
             treeL1=float(sum(map(abs,e))),treeL2=math.sqrt(float(sum(x*x for x in e))),treeLinf=float(max(map(abs,e))),relativeTreeLinf=float(max(map(abs,rel))),chainError=float(abs(e[chain])),branchedL2=math.sqrt(float(sum(x*x for i,x in enumerate(e) if i!=chain))),sumB=float(sum(map(abs,b))),absolutePathMajorant=float(sum(abs(x)*v for x,v in zip(b,maj))))
    # h->0 first two coefficient defects after rounding entire tableau exactly to q bits.
    for q in (11,24,53):
        with G.context(precision=q):
            bt=[Q(G.mpfr(v)) for v in b];ct=[sum(Q(G.mpfr(x)) for x in row) for row in A]
        out[f'roundedConsistency{q}']=float(abs(sum(bt)-1)*2**q)
        out[f'roundedOrder2{q}']=float(abs(sum(x*y for x,y in zip(bt,ct))-Q(1,2))*2**q)
    return out
if __name__=='__main__':
    scores={}
    for k,m in load().items():scores[k]=analyze(m);print(k,scores[k]['conditions'],scores[k]['next_order_fails'],flush=True)
    (B/'scores.json').write_text(json.dumps(scores,indent=1)+'\n')
