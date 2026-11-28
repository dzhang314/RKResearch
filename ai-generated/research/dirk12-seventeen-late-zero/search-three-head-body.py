#!/usr/bin/env python3
"""Move the last pair of a genuine three-head/seven-body DIRK12 suffix."""
from fractions import Fraction as Q
from math import gcd,factorial,prod
from itertools import combinations,permutations
from collections import Counter
from pathlib import Path
from functools import cache
import argparse,json
from affine import poly,I,val,dot,rref,pay_affine,paid,unpaid

C0=(Q(1,3),Q(1,2),Q(2,3)); C1=(Q(3,8),Q(5,8),Q(3,4))
def unit(x):return unpaid(x.numerator)==unpaid(x.denominator)==1

def smooth_numbers(bound):
    V={1}
    for p in (2,3,5,7,11):
        U=set(V)
        for x in V:
            while (x:=x*p)<=bound:U.add(x)
        V=U
    return sorted(V)
@cache
def signed_census():
    L=smooth_numbers(18225);R=set(L)
    T=[(a,b,a+b) for j,a in enumerate(L) for b in L[j:] if a+b in R and gcd(a,b)==1]
    assert len(T)==190 and max(c for _,_,c in T)==18225
    V={x for a,b,c in T for x in (Q(a,c),Q(b,c),Q(c,a),Q(c,b),Q(-a,b),Q(-b,a))}
    assert len(V)==1137 and all(unit(x) and unit(1-x) for x in V)
    return V

def offset(B):
    D={};m={}
    for x in B:
        L=poly(z for z in B if z!=x)
        q=x*val(L,x)
        m[x]=[I(L,k+1,1)/q for k in range(4)]
        D[x]=-m[x][2]/6
        assert m[x][3]==(1-x)*m[x][2]
    assert all(sum(x**k*z for x,z in D.items())==-I([Q(1)],3,k)/6 for k in range(1,9))
    return D,m

def high(f,B,E,D,M):
    b,c,d,g=E
    if not D[b] or not D[c]:return ('zero earliest paid offset',)
    V,L,W=[I(f,k) for k in range(3,6)]
    t=val(f,c)*(c-b)*D[c]
    assert t
    kbb=(1-b)/4; kcc=(W/30-(1-b)*L/24)/t
    kcb=((1-c)/4-kcc)*D[c]/D[b]
    if not all(map(paid,(kbb,kcc,kcb))):return ('unpaid initial taps',)
    Phi=lambda j: val(f,b)*kbb*M[b][j]+val(f,c)*(kcb*M[b][j]+kcc*M[c][j])
    A=Phi(1)-V/3;Z=Phi(0)-I(f,2)/2
    if not A:return ('free rho entire',) if not Z else ('no rho',)
    rho=Z/A
    return rho,kbb,kcb,kcc

def body_sys(C,E,rho,D,M):
    S=[(x,y) for i,x in enumerate(E) for y in E[:i+1]]
    A=[[D[y] if x==i else Q(0) for x,y in S] for i in E]
    u=[(1-i)*D[i]/4 for i in E]
    Z={x:rho*M[x][1]-M[x][0] for x in E}
    for j in range(3):
        f=[Q(0)]*j+poly((Q(0),*C))
        A.append([val(f,x)*y*D[y] for x,y in S])
        u.append(I(f,5)/30-I(f,4)/24)
        A.append([val(f,x)*Z[y] for x,y in S])
        u.append(rho*I(f,3)/3-I(f,2)/2)
    return S,A,u

def test_family(C,E,D,M):
    f=poly((0,*C,*E[-2:]))
    h=high(f,(*C,*E),E,D,M)
    if isinstance(h[0],str):return h
    rho,kbb,kcb,kcc=h
    S,A,u=body_sys(C,E,rho,D,M)
    B=rref(A,u)
    if B is None:return ('no rational full body',rho)
    a,sp=B
    assert a[:3]==[kbb,kcb,kcc] and all(not z[0] and not z[1] and not z[2] for z in sp)
    fit,why=pay_affine(a,sp)
    if fit is None:return ('unpaid full body',rho,why)
    assert all(dot(r,fit)==y for r,y in zip(A,u,strict=True))
    return ('paid full body',rho,fit,sp)

@cache
def all_c():
    return sorted((2+x)/6 for x in signed_census())

def zero_moment_pairs(bound,counts):
    """Canonical I3=0, finite S-unit t heights but all live body pair clocks."""
    N=smooth_numbers(bound)
    for k,m0 in enumerate(N):
        for n in N[k+1:]:
            if gcd(m0,n)!=1:continue
            for m in (-m0,m0):
                counts['I3=0 S-unit ratios tested']+=1
                if unpaid(33*m*m+334*m*n+33*n*n)!=1:continue
                counts['unit I4']+=1
                t=Q(m,n)
                d,g=(1-t)/10,(1-1/t)/10
                if len({0,1,*C0,d,g})!=7:continue
                f=poly((0,*C0,d,g));I3=I(f,3);I4=I(f,4);I5=I(f,5)
                assert not I3 and unit(I4)
                E=2-I5/I4
                for c in all_c():
                    b=E-c
                    if c<=b or len({0,1,*C0,d,g,b,c})!=9:continue
                    if not all(map(unit,(val(f,b),val(f,c),b-c))):continue
                    B=tuple(sorted((*C0,b,c,d,g)))
                    assert I(poly(B),3,1)==0
                    yield C0,B,((b,c,d,g),(c,b,d,g),(b,c,g,d),(c,b,g,d)),str(t)
def generic_moving_release(C,base,radius,counts):
    gl=[Q(k,base) for k in range(-radius,base+radius+1) if Q(k,base) not in (0,1,*C)]
    closed=set()
    for T in combinations(gl,3):
        counts['generic fixed triples']+=1
        h=poly((*C,*T));den=I(h,3,1);num=I(h,3,2)
        if not den:
            counts['free last body']+=int(not num)
            counts['impossible nodal']+=int(bool(num))
            continue
        v=num/den
        if v in {0,1,*C,*T} or not paid(v):continue
        B=tuple(sorted((*C,*T,v)))
        if B in closed:continue
        closed.add(B);U=tuple(sorted(set(B)-set(C)))
        yield C,B,tuple(permutations(U)),f'{base}:{radius}'
def main(out,zcap,no_generic):
    Cnt=Counter();known=set()
    with out.open('w') as z:
        generator=zero_moment_pairs(zcap,Cnt)
        from itertools import chain
        if not no_generic:
            generator=chain(generator,*(generic_moving_release(C,d,k,Cnt) for C,d,k in
                       [(C0,12,2),(C0,18,2),(C0,24,2),(C1,8,4),(C1,16,2)]))
        for C,B,chron,key in generator:
            Cnt['body grids produced']+=1
            D,M=offset(B)
            if not all(map(paid,D.values())):
                Cnt['outside offset grid']+=1
                continue
            Cnt['all offsets paid']+=1
            for E in chron:
                if (C,E) in known:continue
                known.add((C,E));Cnt['paid offset order tested']+=1
                v=test_family(C,E,D,M)
                Cnt[v[0]]+=1
                if v[0] in ('paid full body','free rho entire','zero earliest paid offset'):
                    print(v[0],key,'copies',C,'chronology',E,'rhos' if len(v)>1 else '',
                          (str(v[1]) if len(v)>1 else ''),flush=True)
                    X=dict(kind=v[0],key=key,copies=list(map(str,C)),unmerged=list(map(str,E)),body=list(map(str,B)))
                    if len(v)==4:
                        X.update(rho=str(v[1]),block=list(map(str,v[2])),nullspace=[list(map(str,t)) for t in v[3]])
                    z.write(json.dumps(X,separators=(',',':'))+'\n')
        print('actual body search exact counts',dict(Cnt),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('out',type=Path)
    p.add_argument('--unit-height',type=int,default=18225);p.add_argument('--no-generic',action='store_true')
    a=p.parse_args();main(a.out,a.unit_height,a.no_generic)
