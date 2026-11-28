#!/usr/bin/env python3
"""Exact implementation of a late zero-offset causal commutator test."""
from fractions import Fraction as Q
from functools import cache
from itertools import permutations,combinations,product
from pathlib import Path
from runpy import run_path
from math import gcd,lcm,prod,factorial
import argparse,json
from affine import poly,I,val,dot,rref,paid,unpaid

ROOT=Path(__file__).resolve().parent
M=run_path(str(ROOT/'search-three-head-body.py'))
C=M['C0'];R=tuple(map(Q,('2/33','2/11','5/6')))
B6=(*C,*R)
assert I(poly(B6),3,1)==I(poly(B6),3,2)==0
Bpol={h:poly(x for x in B6 if x!=h) for h in B6}
BD={h:-I(Bpol[h],3,1)/(6*h*val(Bpol[h],h)) for h in B6}
assert all(BD.values())
assert all(sum(h**k*d for h,d in BD.items())==-I([Q(1)],3,k)/6 for k in range(1,9))

def slow_poly_head_option(C,E,rho):
    # Exact rather than approximate head completions of a reciprocal sum.
    base={0,1,*C,*E}
    basic=tuple(map(Q,('1/6','1/5','1/7','1/8','1/9','1/4','1/12','1/10','1/3',
                       '1/2','3/10','5/12','2/5','-1/2','-1','3/2')))
    for a,b in combinations(basic,2):
        z=rho-1/a-1/b
        if not z:continue
        c=1/z
        head=(a,b,c)
        xs=tuple(1-y for y in head)
        U=base|set(xs)
        if len(U)!=12:continue
        W={x:I(f:=poly(U-{x}),0)/val(f,x) for x in U}
        assert all(sum(x**j*w for x,w in W.items())==Q(1,j+1) for j in range(12))
        if not W[1] or not all(W[x] for x in xs):continue
        yield head,W

def solve_six():
    positives=[];record=set()
    S=tuple(map(Q,('1/6','1/4','3/4','1/12','1/18','7/12','-1/6','7/6','-1/3','4/3','1/10',
                    '-1/10','2/5','3/5','-1/2','3/2','1/8','3/8','5/8','7/8')))
    G=S+tuple(Q(i,d) for d in (12,18,24,30,40,60) for i in range(-d,2*d+1) if gcd(i,d)==1)
    for a,b,c in permutations(R):
        for h in G:
            if h in {0,1,*B6} or (a,b,c,h) in record:continue
            record.add((a,b,c,h))
            f=poly((0,*C,b,c));H=f
            khb=val(f,a)*(1-a)**2*BD[a]/(20*val(f,h)*(b-a)*BD[b])
            kha=-khb*BD[b]/BD[a]
            if not (paid(khb) and paid(kha)):continue
            E=(a,b,h,c)
            B=(*C,*E);D,N=M['offset'](B)
            assert D[h]==0 and {t:D[t] for t in B6}==BD
            v=M['high'](poly((0,*C,h,c)),B,E,D,N)
            if isinstance(v[0],str):continue
            rho=v[0]
            # Require all equations, not merely the selector which gives rho.
            slots,A,u=M['body_sys'](C,E,rho,D,N)
            f0=rref(A,u)
            if f0 is None:continue
            q,K=f0
            indices={(a,b):i for i,(a,b) in enumerate(slots)}
            assert (q[indices[h,a]],q[indices[h,b]])==(kha,khb)
            assert all(not v[indices[h,a]] and not v[indices[h,b]] for v in K)
            positives.append((E,rho,kha,khb,D,q,slots))
            if len(positives)>=16:return positives
    return positives

def reverse_full(E,rho,D,q,slots,heads,Wtab):
    # Forward folds prefer reverse copies u,z,r. Physical scalar row count is 11+origin.
    a,b,h,c=E;hc=tuple(1-y for y in heads);x=(Q(1),*hc,*E,*C[::-1]);assert len(x)==11
    y=[1-u for u in x]; ww=[Wtab[u] for u in x]; DL=[D.get(u,Q(0)) for u in x]
    K=[[Q(0)]*11 for _ in x]; W=[[w*t**j for w,t in zip(ww,y,strict=True)] for j in range(6)]
    for i in (1,2,3):
        K[i][i]=y[i]/2;K[i][0]=ww[i]*y[i]/(2*ww[0])
    R=(W[1],[v/2 for v in W[2]],[a/2+b for a,b in zip(W[3],DL,strict=True)],
                   [(a+3*t*b)/2 for a,t,b in zip(W[4],y,DL,strict=True)])
    for (i,j),z in zip(slots,q,strict=True):K[x.index(i)][x.index(j)]=z
    for i in range(8,11):
        k=x.index(a);assert D[a]
        K[i][k]=y[i]*DL[i]/(4*D[a])
    for i in range(4,11):
        q0=[R[j][i]-dot(K[i],W[j]) for j in range(4)]
        old=[v[:4] for v in W[:4]]
        row=rref(old,q0)
        assert row is not None and not row[1]
        K[i][:4]=row[0]
    for j in range(4):
        assert [dot(L,W[j]) for L in K]==R[j]
    assert [dot(L,DL) for L in K]==[t*v/4 for t,v in zip(y,DL,strict=True)]
    G=[w/6+p for w,p in zip(W[3],DL,strict=True)]
    assert [dot(L,G) for L in K]==[t*v/2 for t,v in zip(y,G,strict=True)]
    assert all(sum(t**i*w for t,w in zip(x,G,strict=True))==0 for i in range(1,9))
    for i in range(3):
        p=[Q(0)]*i+poly((Q(0),*C));f=[val(p,t) for t in x]
        assert dot(f,[dot(L,W[4]) for L in K])==dot(f,W[5])/5
        assert not dot(f,[dot(L,[t*g for t,g in zip(x,G,strict=True)]) for L in K])
    return x,ww,K,DL,G

def fold(x,w,K,DL,G,w0,old,t,xtra):
    s=Q(1,3);A=[[s*Q(v) for v in row] for row in old['A']]
    c=[s*Q(v) for v in old['c']]
    D=[[Q(v)/s**j for v in row] for j,row in enumerate(old['decoder'])]
    copies=(5,7,8);assert [c[i] for i in copies]==list(C)
    for i in (0,*copies):
        assert [sum(c[i]**k*D[k][j] for k in range(6)) for j in range(9)]==[int(i==j) for j in range(9)]
    xf=x[::-1]
    T=[[K[10-j][10-i] if j<=i else Q(0) for j in range(11)] for i in range(11)]
    Raw=[L+[Q(0)]*11 for L in A]
    for i,z in enumerate(xf):
        q=[z**(k+1)/(k+1)-sum(R*t**k for R,t in zip(T[i],xf,strict=True)) for k in range(6)]
        Raw.append([sum(v*t[j] for v,t in zip(q,D,strict=True)) for j in range(9)]+T[i])
    assert [sum(r) for r in Raw]==c+list(xf)
    b0=[w0]+[Q(0)]*8+w[::-1]
    for a,k in enumerate(copies):
        shift=[Q(0)]*20
        for j in range(a+1):
            shift[9+j]+=T[a][j];shift[copies[j]]-=T[a][j]
        assert Raw[9+a]==[q+v for q,v in zip(Raw[k],shift,strict=True)]
    for a,k in enumerate(copies):
        for row in Raw:row[k]+=row[9+a]
        b0[k]+=b0[9+a]
    keep=tuple(j for j in range(20) if j not in (9,10,11))
    A=[[Raw[i][j] for j in keep] for i in keep];b=[b0[j] for j in keep];c=[sum(L) for L in A]
    assert len(A)==17 and not any(r[i+1:] and any(r[i+1:]) for i,r in enumerate(A))
    assert A[0][0]==0 and A[1][1]==Q(1,24)
    D0=lcm(*(v.denominator for v in b),*(v.denominator for L in A for v in L))
    bush=13*dot(b,[z**12 for z in c])-1
    U=[Q(1)]*17
    for _ in range(12):U=[dot(L,U) for L in A]
    tall=factorial(13)*dot(b,U)-1
    mixed=130*dot(b,[z*z*dot(L,[v**9 for v in c]) for z,L in zip(c,A,strict=True)])-1
    assert any((bush,tall,mixed))
    F=dict(order=12,stages=17,A=[list(map(str,L)) for L in A],b=list(map(str,b)),c=list(map(str,c)),common_denominator=D0,
           scaled_next_bush=str(bush),scaled_next_tall=str(tall),scaled_next_mixed=str(mixed),
           next_num_gcd=gcd(bush.numerator,tall.numerator,mixed.numerator),**xtra)
    F0=dict(x=list(map(str,x)),w=list(map(str,w)),K=[list(map(str,L)) for L in K],
            delta=list(map(str,DL)),G=list(map(str,G)),w0=str(w0),**xtra)
    return F,F0

def main():
    P=argparse.ArgumentParser();P.add_argument('out',type=Path);a=P.parse_args()
    U=solve_six()
    print('full rational body candidates with both paid late taps',len(U),flush=True)
    assert U
    E,rho,kha,khb,D,v,S=U[0]
    print('literal candidate E,rho,late two taps:',E,rho,kha,khb,flush=True)
    hh,I0=next(slow_poly_head_option(C,E,rho))
    tdata=reverse_full(E,rho,D,v,S,hh,I0)
    old=json.loads((ROOT/'boole-target-old.json').read_text())
    meta=dict(canonical_six_body=list(map(str,sorted(B6))),late_zero_clock=str(E[2]),
              late_to_first=str(kha),late_to_second=str(khb),rho=str(rho),heads=list(map(str,hh)))
    A,R0=fold(*tdata,I0[0],old,E[2],meta)
    a.out.write_text(json.dumps(A,separators=(',',':'))+'\n')
    a.out.with_name('reverse-late-17.json').write_text(json.dumps(R0,separators=(',',':'))+'\n')
    print({k:v for k,v in A.items() if k not in ('A','b','c')},flush=True)

if __name__=='__main__':main()
