#!/usr/bin/env python3
from fractions import Fraction as F
from itertools import product
import sys
mode=sys.argv[1]
def add(a,b):
    return [(a[i] if i<len(a) else F(0))+(b[i] if i<len(b) else F(0)) for i in range(max(len(a),len(b)))]
def mul(a,b):
    p=[F(0)]*(len(a)+len(b)-1)
    for i,c in enumerate(a):
        for j,d in enumerate(b):p[i+j]+=c*d
    return p
def sc(a,c):return [c*x for x in a]
def deriv(a):return [i*a[i] for i in range(1,len(a))]
def J(a):return [F(0)]+[x/(i+1) for i,x in enumerate(a)]
def ev(a,x):return sum(c*x**i for i,c in enumerate(a))
def nodal(xs):
    f=[F(1)]
    for x in xs:f=mul(f,[-x,F(1)])
    return f
def rank(A):
    A=[list(map(F,row)) for row in A]
    if not A:return 0
    k=0
    for j in range(len(A[0])):
        i=next((i for i in range(k,len(A)) if A[i][j]),None)
        if i is None:continue
        A[k],A[i]=A[i],A[k]
        for r in range(k+1,len(A)):
            c=A[r][j]/A[k][j]
            A[r]=[x-c*y for x,y in zip(A[r],A[k])]
        k+=1
    return k
for t,a in product((4,5),(1,2)):
    m=t+a-1
    nodes=list(map(F,[2,-1,5,1,-4][:t]))
    V=nodal(nodes)
    for z in nodes[:-1]:
        assert ev(deriv([F(0)]*a+V),z)==z**a*ev(deriv(V),z)
        assert ev(deriv([F(0)]*a+V),z)/z**(a-1)==z*ev(deriv(V),z)
    for d in range(t):
        if mode=='fast':
            assert t+1+max(0,t-3-d)-(t-1)>max(0,t-2-d)
        else:
            D=nodes[:d]
            cols=list(range(a-1,m+1))
            q=list(range(t-3))
            A=[[F(0)]*len(cols)+[z**i for i in q] for z in D]
            A += [[z**i for i in cols]+[-(z+7)*z**(a-1+i) for i in q] for z in nodes[:-1]]
            B=[[z**i for i in range(t-2)] for z in D]
            assert len(cols)+len(q)-rank(A)>t-2-rank(B)
n=list(map(F,[2,-1,5,1]))
V=nodal(n)
bary=[1/ev(deriv(V),z) for z in n]
if mode=='fast':
    assert [sum(w*z**j for w,z in zip(bary,n)) for j in range(4)]==[0,0,0,1]
else:
    M=[[z**j for z in n] for j in range(3)]
    assert rank(M)==3
    for z,w in zip(n,bary):
        rest=nodal([r for r in n if r!=z])
        assert w*ev(rest,z)==1
    assert all(sum(w*p for w,p in zip(row,bary))==0 for row in M)
print('all strict-fourth/fifth charge margins and the common raw-head exponent checked')
for a in (1,2):
    d,e=F(3*(a+4)),F(2*(a+5))
    A=[-1/d,1/d]; R0=[-1/d]; R1=sc(add(mul([-a,d],R0),[F(1),F(-1)]),1/e)
    P2=sc(mul([-a,d],A),1/e)
    if mode=='fast':
        assert add(mul(R0,P2),sc(mul(R1,A),-1))==sc([F(1),F(-2),F(1)],1/(d*e))
        assert d-a-2==e
    else:
        # The exact monic solution of x(x-1)V''+a(x-1)V'=4(a+3)V.
        vv=[F(0)]*4+[F(1)]
        for i in reversed(range(4)):
            vv[i]=F((i+1)*(i+a), i*(i+a-1)-4*(a+3))*vv[i+1]
        B1=J([F(0)]*(a-1)+vv)
        B2=J([F(0)]*a+vv)
        assert B1==[F(0)]*a+add(mul(A,deriv(vv)),mul(R0,vv))
        assert sc(B2,e)==add(mul([-a,d],B1),[F(0)]*a+mul([F(1),F(-1)],vv))
        assert B2==[F(0)]*a+add(mul(P2,deriv(vv)),mul(R1,vv))
        assert all(ev(R0,x)*ev(P2,x)-ev(R1,x)*ev(A,x)==(x-1)**2/(d*e) for x in map(F,[-4,-1,0,1,3]))
    assert d*e==({1:180,2:252}[a])
print('equal-exponent primitive identities and both final residual determinants checked')
