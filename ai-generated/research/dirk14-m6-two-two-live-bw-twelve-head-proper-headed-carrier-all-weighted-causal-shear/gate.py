#!/usr/bin/env python3
from fractions import Fraction as Q
import sys

DIRECT = sys.argv[1]=='direct'
def polmul(a,b):
    c=[Q(0)]*(len(a)+len(b)-1)
    for i,ai in enumerate(a):
        for j,bj in enumerate(b): c[i+j]+=ai*bj
    return c

def matmul(a,b):
    return [[sum(x*y for x,y in zip(row,t)) for t in zip(*b)] for row in a]

def mv(m,v):
    return [sum(x*y for x,y in zip(row,v)) for row in m]

def diag(v):
    return [[x if i==j else Q(0) for j in range(len(v))] for i,x in enumerate(v)]

def difference(a,b):
    return [[x-y for x,y in zip(r,s)] for r,s in zip(a,b)]

nodes=(Q(-2),Q(-1,3),Q(2,3),Q(3))
for tag,f,g,l,b,c in (
        ('regular',Q(7),Q(2),Q(-3),Q(4),Q(9,13)),
        ('pivot root',Q(-6),Q(2),Q(-12),Q(4),Q(5,2)),
        ('zero slope',Q(7),Q(0),Q(-3),Q(4),Q(9,7))):
    d=tuple(1/((x-y)*(x-z)*(x-w)) for x,y,z,w in
            ((nodes[i], *(nodes[j] for j in range(4) if j!=i)) for i in range(4)))
    assert d[-1]*c!=0 and all(x!=0 for x in d)
    ordinary=tuple(di*(l+b*v)/(f+g*v) if i<3 else c*di
                   for i,(di,v) in enumerate(zip(d,nodes)))
    beta=[]; ratio=[]; u=[]
    for i,(di,v) in enumerate(zip(d[:3],nodes[:3])):
        weight=ordinary[i]-c*di
        profile=ordinary[i]*v-c*di*nodes[-1]
        if DIRECT: axis=ordinary[i]*(f+g*v)-ordinary[-1]*(f+g*nodes[-1])*di/d[-1]
        else: axis=b*di*(v-nodes[-1])
        assert weight!=0 and axis!=0 and axis==f*weight+g*profile
        if tag=='regular': assert axis/weight==b*(f+g*v)/(b-c*g)
        if tag=='pivot root': assert axis/weight==b*(v-nodes[-1])/(b/g-c)
        if tag=='zero slope': assert profile/weight==v+nodes[-1]+l/b
        beta.append(weight); ratio.append(profile/weight); u.append(axis)
    assert len(set(ratio))==3
    assert sum(ordinary[i]*v*v for i,v in enumerate(nodes))!=0
    # A six-row retained inverse control with two exterior sites between the carrier raws.
    clocks=[Q(0),Q(1),Q(-3),Q(2),Q(-3),Q(-3)]
    weights=[Q(7),Q(-2),beta[0],Q(2),beta[1],beta[2]]
    r=[Q(0),Q(3),beta[0]*ratio[0],Q(-7),beta[1]*ratio[1],beta[2]*ratio[2]]
    ax=[Q(0),Q(0),u[0],Q(0),u[1],u[2]]
    T=[[Q((i+3)*(j+1)%13-6, 7) if j<=i else Q(0)
        for j in range(len(r))] for i in range(len(r))]
    S=diag([Q(1)]*6); Si=diag([Q(1)]*6)
    for i in (4,5):
        S[i][2]=-weights[i]/weights[2]
        Si[i][2]=-S[i][2]
    Z=diag(clocks)
    assert matmul(S,Z)==matmul(Z,S)
    assert matmul(S,Si)==diag([Q(1)]*6)
    R1,U1,b1=mv(S,r),mv(S,ax),mv(S,weights)
    for i in (4,5):
        assert b1[i]==0 and R1[i]!=0 and U1[i]==g*R1[i]
    if DIRECT:
        That=matmul(matmul(S,T),Si)
    else:
        # Apply inverse change to each standard basis column, then T, then S.
        That=list(map(list,zip(*(mv(S,mv(T,list(col))) for col in zip(*Si)))))
    for i in range(6):
        assert That[i][i]==T[i][i]
        assert That[i][3:]==T[i][3:]
    K=lambda M:difference(difference(matmul(Z,M),matmul(M,Z)),matmul(M,M))
    assert K(That)==matmul(matmul(S,K(T)),Si)
    for j in range(1,7):
        P=[w*c**j for w,c in zip(weights,clocks)]
        J=[w*c**(j+1)/(j+1) for w,c in zip(weights,clocks)]
        assert [x-y for x,y in zip(mv(That,mv(S,P)),mv(S,J))] == mv(S,[x-y for x,y in zip(mv(T,P),J)])
print('Three signed ratio cases: regular, removed-pivot root, G=0. Shear, caps and literal later taps checked.')
for a in (Q(1,17),Q(2,5),Q(1,2),Q(9,10),Q(16,17)):
    if DIRECT:
        w=polmul([0,Q(1)],[a,Q(-1)])
        m=[sum(c*a**(j+k+1)/(j+k+1) for j,c in enumerate(w)) for k in range(4)]
    else:
        m=[a**(k+3)/((k+2)*(k+3)) for k in range(4)]
    d=m[0]*m[2]-m[1]**2
    assert d==a**8/720>0
    s=(m[0]*m[3]-m[1]*m[2])/d
    t=(m[1]*m[3]-m[2]**2)/d
    assert (s,t)==(a,a**2/5) and s*s-4*t==a*a/5>0
    for z in (Q(-3),Q(0),Q(2,9),Q(5)):
        p=polmul(polmul([0,Q(1)],[-a,Q(1)]),[-z,Q(1)])
        assert sum(c*a**(j+1)/(j+1) for j,c in enumerate(p))==a**3*(2*z-a)/12
if DIRECT:
    # Inverse start is terminal, then the three genuine raws, with exactly one earlier pivot removed.
    raws=[i for i in reversed(range(1,20)) if i not in (19,18)]
    assert (raws[:3],raws[1:4])==([17,16,15],[16,15,14])
else:
    assert [18-j for j in range(1,5)]==[17,16,15,14]
print('Actual third-contact and pre-carrier Jacobi ledger: 17/16/15, earliest θ at 16/15/14.')
