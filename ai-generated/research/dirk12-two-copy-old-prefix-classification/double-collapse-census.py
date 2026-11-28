#!/usr/bin/env python3
"""Two zero copy clocks force a completely split Jacobi quartic."""
from fractions import Fraction as Q
from pathlib import Path
from math import prod,lcm,gcd
from itertools import permutations
from tangent import ordp,strip,prefix,prefix_general
def primes(maximum):
    pset=bytearray([1])*(maximum+1)
    pset[:2]=b'\0\0'
    for i in range(2,int(maximum**.5)+1):
        if pset[i]:pset[i*i::i]=b'\0'*len(pset[i*i::i])
    return [i for i in range(13,len(pset)) if pset[i]]
def det(A):
    r=Q(0)
    for sig in permutations(range(len(A))):
        parity=sum(sig[i]>sig[j] for i in range(len(A)) for j in range(i+1,len(A)))%2
        r+=(-1)**parity*prod(A[i][j] for i,j in enumerate(sig))
    return r
def moment(j):return Q(6,(j+2)*(j+3)*(j+4)*(j+5))
H=[[moment(i+j) for j in range(4)] for i in range(4)]
D=det(H)
P=(1,-18,90,-165,99)
assert D==Q(1,49289264640000)
assert strip(D.denominator)==1 and all(sum(a*moment(i+j) for j,a in enumerate(P))==0 for i in range(4))
def roots(p):
    return [i for i in range(p) if (99*i**4-165*i**3+90*i*i-18*i+1)%p==0]
def culprit(C,A,lim):
    den=lcm(*(x.denominator for x in C),*(x.denominator for v in A for x in v))
    tested=0
    res=[]
    for p in primes(lim):
        if den%p:continue
        e=ordp(Q(1,den),p)
        m=min(ordp(C[i],p) for i in (0,5,6,7,8))
        if m-e<=0:continue
        rr=roots(p)
        if len(rr)<4:
            res.append((p,-e,m,rr))
    return res
if __name__=='__main__':
    print('Jacobi moment determinant',D,'orthogonal primitive quartic',P)
    print('p,norm paid scale valuation min, least normalized earlier decoder v_p, roots')
    A=[];seen=set()
    for l in Path('tangent45.txt').read_text().splitlines():
        if l.startswith('passing'):break
        a=Q(l.split()[0]);seen.add(a)
        C,M=prefix(a)
        rr=culprit(C,M,2000)
        print('tangent',a,rr[:4],flush=True);A.append((a,rr))
    B=prefix_general(*map(Q,('9/4','15/4','135/56','81/28')))
    rr=culprit(*B,200)
    print('non tangent 9/4',rr,flush=True)
    assert rr and rr[0]==(37,1,0,[32])
    print('five-locally viable tangent seeds safely excluded',sum(bool(r) for _,r in A),'of',len(A))
