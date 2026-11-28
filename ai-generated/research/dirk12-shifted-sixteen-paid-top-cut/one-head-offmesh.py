#!/usr/bin/env python3
"""Solve the honest second-body compatibility affine in one released scalar node."""
from fractions import Fraction as Q
from functools import cache
from math import prod,factorial,lcm
from pathlib import Path
from collections import Counter
from runpy import run_path
import early5 as E
import argparse,json
A=run_path(str(Path(__file__).with_name('two-head-ap.py')))
mesh,pc=map(A.get,('mesh','pc'));D=factorial(12)
@cache
def integral(m,T,k,y=0):
    f=pc(T)
    return sum(Q(a*m**j*factorial(y),prod(range(j+k+1,j+k+y+2))) for j,a in enumerate(f))

def second_gate(m,T,h,a,b,v):
    # T consists of all ten proper original AP indices; v is the replaced body.
    base=tuple(sorted([0,m,*(q for q in T if q!=v)])); B=tuple(q for q in T if q not in (h,a,b,v))
    assert len(base)==11 and len(B)==6
    A=tuple(x for x in base if x!=a); F=tuple(x for x in base if x!=b)
    Ca=prod(a-q for q in A); Cb=prod(b-q for q in F)
    Db=prod(b-q for q in B); Da=prod(a-q for q in B)
    p=Q(m-h,m); y=1-Q(b,m)
    k=y*(p*p-y*y)/6
    # J1 − x J0 for each integral, divided by its fixed cardinal denominator.
    g=[]
    for j in (1,0):
        w_A=integral(m,A,j)/Ca
        wb=integral(m,F,j)/Cb
        delta_b=(-Q(m,6)*integral(m,B,1+j,3)+a*p**3*w_A*Da)/(b*Db)
        g.append((delta_b,delta_b-k*wb))
    return g

def weights(nodes):return dict(zip(nodes,[E.prim(r,Q(1)) for r in E.cards(nodes)],strict=True))
def deltas(B,a,w):
    d=-w[a]*(1-a)**3/8; T=tuple(x for x in B if x!=a); L=E.cards(T)
    V={}
    for q,J in zip(T,L,strict=True):
        I=sum(c*Q(6,(j+2)*(j+3)*(j+4)*(j+5)) for j,c in enumerate(J))
        z=sum(c*a**i for i,c in enumerate(J))
        V[q]=(-I/6-a*d*z)/q
    V[a]=d;return V

def run(W,H,cap):
    n=Counter(); A=[]; seen=set()
    for m,T in mesh(D,W):
        if not E.paid(Q(1,m)):continue
        copy=tuple((5*q,3*q) for q in range(-3,4) if q and 5*q in T and 3*q in T)
        if not copy:continue
        for h in T:
            a=2*h-m
            if a not in T:continue
            for z,u in copy:
                if h in (z,u) or a in (z,u):continue
                B=tuple(x for x in T if x not in (h,z,u,a));h0,a0,z0,u0=map(lambda j:Q(j,m),(h,a,z,u));p=1-h0
                for b in B:
                    b0=Q(b,m)
                    for v in B:
                        if b==v:continue
                        n['affine fibres']+=1
                        (q0,q1),(s0,s1)=second_gate(m,T,h,a,b,v)
                        for r,s in ((q0,s0),(q1,s1)):
                            if not s:
                                if not r:n['free fibre']+=1;print('AFFINE FREE',m,T,h,a,b,v,z,u,flush=True)
                                continue
                            x=r/s
                            if x==Q(v,m) or x in (Q(0),Q(1),*(Q(t,m) for t in T if t!=v)):continue
                            if not E.paid(x):continue
                            if H and max(abs(x.numerator),x.denominator)>H:continue
                            n['paid new node']+=1
                            C=tuple(sorted((x,*(Q(t,m) for t in T if t not in (h,v)))))
                            sig=(a0,b0,h0,z0,u0,C)
                            if sig in seen:continue
                            seen.add(sig)
                            w=weights((Q(0),Q(1),h0,*C))
                            if not all(E.paid(v) for v in w.values()):continue
                            n['paid scalar']+=1
                            w0,wh,wa,wb=(w[j] for j in (Q(1),h0,a0,b0))
                            if not w0 or not wh or not wa or not all(E.paid(v) for v in (wh*p/(2*w0),wa*p/(2*w0),wa*p/wh)):continue
                            n['paid first live']+=1
                            d=deltas(C,a0,w)
                            if not all(E.paid(v) for v in d.values()):continue
                            assert not d[b0] or d[b0]==wb*(1-b0)*(p*p-(1-b0)**2)/6
                            mt=lcm(*(q.denominator for q in (*C,h0)))
                            A.append(dict(m=mt,body=[int(q*mt) for q in C],heads=[int(h0*mt)],first=int(a0*mt),second=int(b0*mt),delta={str(int(q*mt)):str(v) for q,v in d.items()},copies=[[str(z0),str(u0),3]],offmesh=str(x),second_offset_zero=not d[b0]))
                            print('PAID first live off-mesh',A[-1],flush=True)
                            if cap and len(A)>=cap:
                                print('halt by cap',n,flush=True); return A
    print('offmesh scout',dict(n),'candidates',len(A),flush=True);return A
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--width',type=int,default=13);p.add_argument('--height',type=int,default=0);p.add_argument('--cap',type=int,default=0);B=p.parse_args();T=run(B.width,B.height,B.cap)
 Path('offmesh-candidates-'+str(B.width)+'.json').write_text(json.dumps(T,separators=(',',':'))+'\n')
