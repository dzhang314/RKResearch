#!/usr/bin/env python3
"""Tune the second dirty rank-three row for an actual seventh-grade whole copy."""
import sympy as S
from fractions import Fraction as Q
from math import lcm
from pathlib import Path
from runpy import run_path
import argparse,json
import early5 as E
N=run_path(str(Path(__file__).with_name('nine-old.py'))); M=N['M'];
append,gauss,bmom,p7,p8,d0,right,ep=map(N.get,('append','gauss','Bmom','p7','p8','d0','right','evalp'))

def fives(A,c):
    return M['deriv'](c[:5],[r[:5] for r in A[:5]])[2:6]

def build7(A0,c0,t,G,amp,pars):
    c=c0+(t,); G=G+[amp]
    h,l,k,m=pars
    row=gauss(bmom(c)[:5]+[G,[x*g for x,g in zip(c,G,strict=True)]],
             [a+b*amp for a,b in zip(right(t,5),[0,0,1,h,k],strict=True)]+[l*amp,m*amp])
    if row is None or not all(E.paid(v) for v in row):return None
    return append(A0,c0,t,row)

def coefficients(A0,c0,z):
    G=d0(A0,c0)
    J=[[S.Rational(t**j) for j in range(6)]+[S.Rational(d*t**j) for j in range(3)] for t,d in zip(c0,G,strict=True)]
    J.extend([[S.Rational(z**j) for j in range(6)]+[0]*3,[*map(S.Rational,right(z,6)),0,0,0]])
    N=S.Matrix(J).nullspace()
    if len(N)!=1:return None
    vec=list(map(Q,N[0]));P,V=vec[:6],vec[6:]
    assert any(P) and any(V)
    return P,V

def scan(A0,c0,H=24,cap=40,max_copy=80):
    U=M['bounded'](H); L=[*map(Q,('1/3','1/2','2/3','5/6','5/9','1/5','1/4','3/4','5/4','7/6','-1/6','2','-1','1/6','1/7','1/9','1/18')),*U]
    Zee=list(dict.fromkeys(z for z in L if z not in (0,1)))[:max_copy]
    es=[M['to_poly'](p) for p in fives(A0,c0)]
    par=lambda t:tuple(M['ev'](p,t) for p in es)
    inputs=[(x,par(x)) for x in [Q(0),Q(1),*U]]
    G=d0(A0,c0)
    assert len(G)==6 and sum(v!=0 for v in G)==4
    count=[0]*6; successes=[]
    for z in Zee:
        co=coefficients(A0,c0,z)
        if co is None:continue
        count[0]+=1;P,V=co
        for x,pa in inputs:
            q=ep(V,x)
            if not q:continue
            g=-ep(P,x)/q
            if not g or not E.paid(g):continue
            count[1]+=1
            R=build7(A0,c0,x,G,g,pa)
            if R is None:continue
            count[2]+=1
            H0=p7(*R,z,G+[g])
            if H0 is None:continue
            count[3]+=1
            print('first actual copy',z,'seventh dirty',x,'cubic',g,'head D',lcm(*(v.denominator for r in H0[0] for v in r)),flush=True)
            for u in Zee:
                if u==z:continue
                C=p8(*H0,u,G+[g])
                if C is None:continue
                A,c=C;F,r=E.rooted_audit(A,c,7)
                assert r[:6]==[0,0,0,1,2,3]
                assert all(not f[j] for f in F for j in (0,7,8))
                D=lcm(*(v.denominator for q in A for v in q)); assert E.paid(Q(1,D))
                m=bmom(c)[:6]+[[v*t**i for v,t in zip(d0(A,c),c,strict=True)] for i in range(3)]
                assert E.rank(m)==9
                DF=[gauss(m,[0]*i+[1]+[0]*(8-i)) for i in range(6)]
                assert DF[0] is not None
                Dmap=lcm(*(v.denominator for d in DF for v in d))
                assert all([E.dot(f,w) for f in DF]==[Q(int(i==j)) for j in range(6)] for i,w in enumerate(m[:6]))
                assert all(not E.dot(f,w) for f in DF for w in m[6:])
                kp=E.rank([[E.dot(f,v) for f in DF] for v in F[37:]])
                print('NINE-ROW BANK',x,z,u,'D',D,'decoder D',Dmap,'top band rank',kp,flush=True)
                successes.append((D,Dmap,(x,z,u),A,c,DF))
                count[4]+=1
                if count[4]>=cap:return successes,count
    return successes,count

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('x',nargs='?',default='7/8');p.add_argument('branch',nargs='?',type=int,default=0);p.add_argument('--height',type=int,default=20);p.add_argument('--cap',type=int,default=12);p.add_argument('--copies',type=int,default=40);ns=p.parse_args()
    result=N['prefix6'](Q(ns.x),ns.branch)
    if result is None:print('raw initial sixth row not paid');raise SystemExit
    A,c=result
    print('initial prefix',ns.x,ns.branch,'D',lcm(*(v.denominator for q in A for v in q)),flush=True)
    P,W=scan(A,c,ns.height,ns.cap,ns.copies)
    print('branch census',W,flush=True)
    if P:
        P.sort(key=lambda d:(not E.paid(Q(1,d[1])),d[0],d[1],d[2]));
        J=[]
        for D,DD,T,B,cc,dec in P:
            J.append(dict(c=list(map(str,cc)),A=[list(map(str,r)) for r in B],decoder=[list(map(str,d)) for d in dec],params=[ns.x,ns.branch,*map(str,T)],D=D,Dmap=DD))
        Path('nine-old-dirty-'+ns.x.replace('/','_')+'-'+str(ns.branch)+'.json').write_text(json.dumps(J,separators=(',',':'))+'\n')
