"""Exact order-four tableaux, rational near-optima and certified format leakage.
The six algebraic optima use the previously certified rational clock enclosures.
"""
from pathlib import Path
from fractions import Fraction as F
from functools import cache
from collections import Counter
import json,gzip,math,argparse,sys
import gmpy2 as G

RATIONAL_CLOCKS={
 'rational-conventional-lex':('7/20','7/12'),
 'rational-conventional-L1':('3/8','3/5'),
 'rational-conventional-L2':('5/14','71/120'),
 'rational-relative-lex':('9/25','19/30'),
 'rational-relative-L1':('2/5','3/5'),
 'rational-relative-L2':('3/8','13/22')}
BITS=(8,11,16,24,32,53)
FORMAT_SWEEP=tuple(range(4,114))
HI,CHECK=256,352
def reconstruct(x,y):
    D=3-4*x-4*y+6*x*y;k=y*(y-x)/(2*(1-2*x));l=(1-x)*(3-4*y)/(2*D)
    b2=(2*y-1)/(12*x*(y-x)*(1-x));b3=(1-2*x)/(12*y*(y-x)*(1-y));b4=D/(12*(1-x)*(1-y));b1=1-b2-b3-b4
    a32=k/x;a43=b3*(1-y)/b4;a42=(l-a43*y)/x
    return ((),(x,),(y-a32,a32),(1-a42-a43,a42,a43)),(b1,b2,b3,b4)
def qv(x):return G.mpq(x.numerator,x.denominator) if isinstance(x,F) else G.mpq(x)
def casttable(tab):return tuple(tuple(qv(z) for z in row) for row in tab[0]),tuple(qv(z) for z in tab[1])
def flat(tab):return [z for row in tab[0] for z in row]+list(tab[1])
class I:
    """Rational endpoints: reconstruct the exact algebraic coefficient enclosure."""
    __slots__=('l','h')
    def __init__(self,x,y=None):
        if isinstance(x,I):self.l,self.h=x.l,x.h
        else:self.l,self.h=F(x),F(x if y is None else y)
        assert self.l<=self.h
    def __add__(s,v):v=I(v);return I(s.l+v.l,s.h+v.h)
    __radd__=__add__
    def __neg__(s):return I(-s.h,-s.l)
    def __sub__(s,v):return s+-I(v)
    def __rsub__(s,v):return I(v)+-s
    def __mul__(s,v):
        v=I(v);z=[s.l*v.l,s.l*v.h,s.h*v.l,s.h*v.h];return I(min(z),max(z))
    __rmul__=__mul__
    def __truediv__(s,v):v=I(v);assert v.l*v.h>0;return s*I(1/v.h,1/v.l)
    def __rtruediv__(s,v):return I(v)/s
def roundT(tab,q):
    with G.context(precision=q,round=G.RoundToNearest):
        return tuple(tuple(G.mpq(G.mpfr(z)) for z in row) for row in tab[0]),tuple(G.mpq(G.mpfr(z)) for z in tab[1])
@cache
def size(t):return 1+sum(map(size,t))
@cache
def trees(n):
    if n==1:return ((),)
    sub=[t for k in range(1,n) for t in trees(k)]
    def part(r,i):
        if not r:yield ()
        for j in range(i,len(sub)):
            t=sub[j];k=size(t)
            if k>r:break
            for p in part(r-k,j):yield (t,)+p
    return tuple(part(n-1,0))
@cache
def fac(t):return size(t)*math.prod(map(fac,t))
@cache
def sym(t):return math.prod(map(sym,t))*math.prod(math.factorial(k) for k in Counter(t).values())
def residual(tab):
    A,b=tab
    @cache
    def phi(t):
        if not t:return [G.mpq(1)]*len(b)
        return [math.prod(z) for z in zip(*(ap(k) for k in t))]
    @cache
    def ap(t):
        z=phi(t);return [sum(a*w for a,w in zip(row,z)) for row in A]
    r={n:[sum(a*w for a,w in zip(b,phi(t)))*fac(t)-1 for t in trees(n)] for n in (1,2,3,4,5)}
    return r
def normdata(tab):
    rr=residual(tab)
    assert not any(z for n in range(1,5) for z in rr[n])
    r=rr[5];e=[u/(fac(t)*sym(t)) for u,t in zip(r,trees(5))]
    o={}
    for label,u in [('relative',r),('conventional',e)]:
        w=sorted(map(abs,u),reverse=True)
        o[label]={'L1':float(sum(w)),'L2':math.sqrt(float(sum(z*z for z in w))),
                  'Linf':float(w[0]),'thirdAbsolute':float(w[2]),
                  'nonfixedL1':float(sum(w[2:])), 'nonfixedL2':math.sqrt(float(sum(z*z for z in w[2:])))}
    return o
def load(path):
    data=json.loads(path.read_text())['methods'];tabs={};meta={};interval={}
    order=('classical','three-eighths','relative-lex','relative-L1','relative-L2','conventional-lex','conventional-L1','conventional-L2')
    for name in order:
        z=data[name];tabs[name]=casttable(z['tableau'])
        if 'clocks' in z:
            cc=tuple(I(F(lo),F(hi)) for lo,hi in z['clocks']);interval[name]=reconstruct(*cc)
            meta[name]={'kind':'certified near-algebraic','target':name,
                        'clockApprox':[float((i.l+i.h)/2) for i in cc]}
        else:meta[name]={'kind':'traditional','target':name}
    for name,cc in RATIONAL_CLOCKS.items():
        tab=casttable(reconstruct(*map(F,cc)));tabs[name]=tab;meta[name]={'kind':'short rational','target':name[len('rational-'):],'clocks':list(cc)}
    for name,t in tabs.items():
        meta[name]['norms']=normdata(t);meta[name]['nonnegativeWeights']=all(z>=0 for z in t[1])
        assert meta[name]['nonnegativeWeights']
        # Nilpotence and the four chain identities give the same exact degree-four polynomial.
        A,b=t;v=[G.mpq(1)]*4;pol=[]
        for _ in range(4):pol.append(sum(c*z for c,z in zip(b,v)));v=[sum(c*z for c,z in zip(row,v)) for row in A]
        assert pol==[G.mpq(1,math.factorial(n)) for n in range(1,5)] and not any(v)
        if name.startswith('rational-'):
            label,norm=meta[name]['target'].split('-');goal='thirdAbsolute' if norm=='lex' else norm
            ref=meta[meta[name]['target']]['norms'][label][goal]
            meta[name]['targetRatio']=meta[name]['norms'][label][goal]/ref
            meta[name]['tableau']=[[list(map(str,row))for row in t[0]],list(map(str,t[1]))]
    # Exact interval verification for every precision in this study, not a rounded decimal display.
    for name,i in interval.items():
        assert max(z.h-z.l for z in flat(i))<F(1,1<<480)
        for q in set(FORMAT_SWEEP)|(set(BITS))|{HI,CHECK}:
            with G.context(precision=q,round=G.RoundToNearest):
                for a0,bb in zip(flat(tabs[name]),flat(i)):
                    assert G.mpfr(a0)==G.mpfr(qv(bb.l))==G.mpfr(qv(bb.h)),(name,q)
    return tabs,meta

def sweep(tabs,meta):
    out={}
    for name,t in tabs.items():
        z={}
        for q in FORMAT_SWEEP:
            r=residual(roundT(t,q));u=G.mpq(1,1<<q)
            m=[max(abs(x)/(fac(t0)*sym(t0))/u for x,t0 in zip(r[k],trees(k))) for k in range(1,5)]
            # Every dyadic tableau fails at least order3 (1/3 is not dyadic).
            lead=next(i+1 for i,x in enumerate(m) if x);assert lead<=3
            if name=='classical':assert m[0]==G.mpq(1,2)
            if name=='three-eighths':assert m[0]==m[1]==0 and lead==3
            z[str(q)]={'normalizedConventionalMax':list(map(str,m)),'leadingGrade':lead}
        out[name]=z
    return out
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--optima',type=Path,required=True);p.add_argument('--output',type=Path,required=True);OP=p.parse_args()
    tabs,meta=load(OP.optima);z=sweep(tabs,meta)
    for m,o in meta.items():
        g=Counter(v['leadingGrade'] for v in z[m].values())
        print(m,o.get('targetRatio'),g,'Q1,Q2 at 11,24,53',
            [(q,z[m][str(q)]['normalizedConventionalMax'][:2]) for q in (11,24,53)],flush=True)
    with gzip.GzipFile(OP.output,'wb',mtime=0) as f:f.write(json.dumps({'meta':meta,'formats':FORMAT_SWEEP,'leakage':z},separators=(',',':'),allow_nan=False).encode())
