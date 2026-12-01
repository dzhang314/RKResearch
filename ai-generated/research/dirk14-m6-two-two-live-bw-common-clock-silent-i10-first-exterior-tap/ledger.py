#!/usr/bin/env python3
"""Exact tap and delayed-match controls, not examples of possible order-14 tableaux."""
from fractions import Fraction as Q
from itertools import product
from math import prod
from sys import argv
direct=argv[1]=="direct"
def dot(x,y):return sum((a*b for a,b in zip(x,y)),Q(0))
def mv(A,x):return tuple(dot(row,x) for row in A)
def mm(A,B):return [list(mv(BT,row)) for row in A for BT in [list(zip(*B))]]
def ident(n):return [[Q(i==j) for j in range(n)] for i in range(n)]
def small_phi(t,a,b):return t**4/4-(a+b)*t**3/3+a*b*t*t/2
def pd(t,a,b,c):return t*(t-a)*(t-b)*(t-c)
raw=tuple(range(19,0,-1))
kept=tuple(i for i in raw if i!=18)
qi={k:i for i,k in enumerate(raw)}
ki={k:i for i,k in enumerate(kept)}
Dstar=(3,10,14,18)
n=19
comp=ghost=live=mismatch=cardinal=0
for amps,entry,shape in product(((2,-3,5,0),(-4,1,-2,0),(1,-3,2,7),(-2,-4,1,5)),
                                map(Q,('0','-2/7','5/9')),
                                ('distinct','raw12-repeat','raw11-repeat')):
    u0=tuple(map(Q,amps));ud=dict(zip(Dstar,u0))
    d={i:Q(0) for i in raw}
    for i in Dstar:d[i]=1/prod(ud[i]-ud[j] for j in Dstar if j!=i)
    if ud[18]:
        b0={i:d[i]/ud[i] for i in Dstar};live+=1
    else:
        b0={i:Q(i==18)*Q(-3,7) for i in Dstar};ghost+=1
    beta0={i:b0.get(i,Q(i+2,11)) for i in raw}
    beta0[2]=0
    ee={i:d[i]*(ud.get(i,Q(0))-ud[18]) for i in raw}
    theta=Q(2,5);s0=1-theta
    v={i:Q(-i,29) for i in raw}
    for i in Dstar:v[i]=s0
    a,b,c=map(Q,('-1','1/4','2/7'))
    x,y,z=map(Q,('1/2','-2/3','3/4'))
    v.update({19:Q(0),17:a,16:b,15:c,13:x,12:y,11:z})
    if shape=='raw12-repeat':v[12]=Q(0)
    if shape=='raw11-repeat':v[11]=Q(0)
    beta_pre={i:beta0[i]-d[i]*beta0[18]/d[18] for i in kept}
    e_pre={i:ee[i] for i in kept}
    assert all(beta_pre[i] for i in (3,10,14))
    sh=ident(18);si=ident(18)
    for i in (10,3):
        sh[ki[i]][ki[14]]=-beta_pre[i]/beta_pre[14]
        si[ki[i]][ki[14]]=-sh[ki[i]][ki[14]]
    b_after=mv(sh,tuple(beta_pre[i] for i in kept));e_after=mv(sh,tuple(e_pre[i] for i in kept))
    assert not b_after[ki[10]] and e_after[ki[10]]
    assert mm(sh,si)==ident(18)
    A=lambda i,j: (entry if (i,j)==(11,10) else Q(3*i-2*j,37)) if j<=i else Q(0)
    Z={i:ud.get(i,Q(0))*(ud.get(i,Q(0))-ud[3]) for i in raw}
    assert Z[10]
    assert dot(tuple(A(11,j) for j in raw),tuple(Z[j] for j in raw))==entry*Z[10]
    if direct:
        # Full d-only compensation and inverse similarity.
        pi=[[Q(i==j)-(d[i]/d[18] if j==18 else Q(0)) for j in raw] for i in kept]
        E=[[Q(i==j) for j in kept] for i in raw]
        N0=[[A(j,i) for j in raw] for i in raw]
        N=mm(mm(sh,mm(mm(pi,N0),E)),si)
    else:
        # Closed retained lookup, then explicit left/right same-clock updates.
        N=[[A(j,i)-d[i]*A(j,18)/d[18] for j in kept] for i in kept]
        for i in (10,3):
            for j in kept:N[ki[i]][ki[j]]-=beta_pre[i]/beta_pre[14]*N[ki[14]][ki[j]]
        for i in kept:N[ki[i]][ki[14]]+=sum(N[ki[i]][ki[j]]*beta_pre[j]/beta_pre[14] for j in (10,3))
    assert all(not z1 for i,row in enumerate(N) for z1 in row[i+1:])
    assert all(N[ki[10]][ki[t]]==A(t,10) for t in (11,12,13))
    if shape=='raw12-repeat':
        slope=Q(2);inter=Q(-1,7)
        m=lambda t:t
        R=lambda t:inter+slope*t
    else:
        m=lambda t:1+t/5
        R=lambda t:3-t/2
    FF=lambda t:m(t)*small_phi(t,a,b)+R(t)*pd(t,a,b,c)
    # Literal terminal and both sheared rows carry zero r. Three exterior
    # tail sources, then s and all actual matched extras are read separately.
    rf={}
    for i in kept:
        t=v[i]
        rf[i]=b_after[ki[i]]*(FF(t)/m(t) if m(t) else Q(-1,3))
    rf[19]=0
    rf[3]=rf[10]=0
    if shape=='raw12-repeat':rf[12]=b_after[ki[12]]*Q(7,3)
    rf[11]=b_after[ki[11]]*(Q(-1,3)+FF(v[11])/m(v[11]) if m(v[11]) else Q(-1,3))
    diff=tuple(b_after[ki[i]]*FF(v[i])-m(v[i])*rf[i] for i in kept)
    assert all(not diff[ki[i]] for i in kept if i>=10 and i!=11)
    if m(v[11]):
        assert diff[ki[11]]
        mismatch+=1
    got=mv(N,diff)
    assert all(not got[ki[i]] for i in kept if i>=12)
    assert got[ki[10]]==entry*diff[ki[11]]
    # Weighted head polynomial shape at the distinct case's deleted numerator site.
    if shape=='distinct':
        sites=(Q(0),a,b,c,s0,x,y,z)
        mm0=lambda t:(t-z)*m(t)
        RR0=lambda t:(t-z)*R(t)
        w=tuple(mm0(t)/prod(t-w0 for w0 in sites if w0!=t) for t in sites)
        assert all(dot(w,(t**k for t in sites))==0 for k in range(5))
        assert w[-1]==0 and mm0(z)==RR0(z)==0
        for t in (s0,x,y):
            assert RR0(t)/(t-z)==R(t) and mm0(t)/(t-z)==m(t)
        cardinal+=1
    comp+=1
print(f"actual d compensation, same-clock shear and unchanged literal first tap = {comp} ({ghost} ghost, {live} fully live signed)")
print(f"delayed physical one-row mismatches = {mismatch}; distinct signed numerator drops = {cardinal}")
print("All three i=10 suffix types preserve the paid zero-tap comparison. Surviving i=10 must have nonzero A[11,10].")
