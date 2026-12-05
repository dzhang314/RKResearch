#!/usr/bin/env python3
"""Auditable exact rank reversals, degree-two coefficient/precision mixing,
and a census across the two published benchmarks. No third-party code in
the rank-reversal or constructed-precision tests."""
from fractions import Fraction as F
from pathlib import Path
import argparse, json, math, importlib.util

def direct(tab,f,y,h):
    A,b=tab;sl=[]
    for row in A:
        z=[v+h*sum((a*sl[j][k] for j,a in enumerate(row) if a),F(0)) for k,v in enumerate(y)]
        sl.append(f(z))
    return tuple(v+h*sum(w*sl[j][k] for j,w in enumerate(b)) for k,v in enumerate(y))
def verify_pair():
    m=([[],[F(1,2)]],[0,1]);he=([[],[1]],[F(1,2),F(1,2)])
    for a,b,ex_m,ex_h in ((1,1,F(-1,4),F(0)),(-1,2,F(0),F(1,2))):
        for h in (F(1),F(1,101),F(-3,4)):
            fun=lambda y:(F(1),y[0],a*y[1]+b*y[0]**2)
            exact=h,h*h/2,h**3*(F(a,6)+F(b,3))
            for tab,err in ((m,ex_m),(he,ex_h)):
                y=direct(tab,fun,(F(0),)*3,h)
                assert y[:2]==exact[:2] and y[2]-exact[2]==err*h**3
                for k in range(1,5):
                    y=direct(tab,fun,y,h)
                    assert y[2]==(k+1)**3*exact[2]+(k+1)*err*h**3
def pow2(x):return F(2**x,1) if x>=0 else F(1,2**(-x))
def rounded(x,q):
    x=F(x)
    if not x:return x
    a=abs(x);e=a.numerator.bit_length()-a.denominator.bit_length()
    if a<pow2(e):e-=1
    step=pow2(e+1-q);return step*round(x/step)
def special(a):
    return [[],[F(6)],[8*a,a],[F(3,2),0,0]],[0,-a,a,F(1)]
def verify_round():
    a=F(1,3);T=special(a)
    for q in range(2,129):
        u=F(1,2**q);d=rounded(a,q)-a
        assert abs(d)==u/6
        A,b=special(a+d)
        assert [[rounded(v,q) for v in row] for row in T[0]]==A and list(map(lambda x:rounded(x,q),T[1]))==b
        assert sum(b)==1 and sum(w*sum(row) for w,row in zip(b,A))-F(1,2)==u*u/4
        for z in (F(-1,7),F(3,11),-u,u/8):
            ru=direct((A,b),lambda y:y,(F(1),),z)[0];re=direct(T,lambda y:y,(F(1),),z)[0]
            assert ru-re==9*d*d*z*z+(4*d+6*d*d)*z**3
def corpus(root):
    import profile as pf
    test=pf.load(root)
    B=root/'erk-accuracy-measures-domain-holdout';S=root/'erk-accuracy-measures-first-comparison'
    sp=importlib.util.spec_from_file_location('leakage',S/'quant-leakage.py');L=importlib.util.module_from_spec(sp);sp.loader.exec_module(L)
    bm=json.loads((B/'broad-scores.json').read_text());base=json.loads((S/'quant-leakage-results.json').read_text())
    alltabs={**test.methods,**L.pairs,**{m:t for m,(p,t) in test.suite.items()}}
    k1zero={m for m,v in bm.items() if F(v['quantMeanSquare'])==0}|{m for m,v in base.items() if F(v['order1MeanSquare'])==0}
    n2=[];mixed=[];nondyadic=[]
    for m in sorted(k1zero):
        A,b=alltabs[m];v1,v2=L.spectrum((A,b));assert not v1
        if v2:continue
        n2.append(m);aa=set(map(F,b))|{F(x) for row in A for x in row if x}
        period=math.lcm(*(L.P.data((x,))[1] for x in aa));assert period<=10000
        if period>1:nondyadic.append(m)
        def ev(x,q):
            v,k=L.residue_seq(F(x));return k*v[q%len(v)]
        cross=[sum(ev(w,q)*sum(ev(x,q) for x in row) for w,row in zip(b,A)) for q in range(period)]
        if any(cross):mixed.append(m)
    print('Corpus named tableaux:',len(set(bm)|set(base)), 'K1 zero:',len(k1zero),'K1 and K2 zero:',len(n2),'mixed quadratic leakage at grade two:',mixed)
    print('Joint-zero tableaux:',', '.join(n2),'non-dyadic among them:',', '.join(nondyadic))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('research',type=Path,nargs='?');args=p.parse_args()
    verify_pair();verify_round()
    print('Exact quadratic ODE rank reversal verified; quantization/stability polynomial identities checked at q=2..128.')
    if args.research:corpus(args.research.resolve())
