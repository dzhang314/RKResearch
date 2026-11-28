#!/usr/bin/env python3
"""Finite left endpoint, dormant 8 / active 9. Requires python-flint 0.9.0."""
import flint
from time import monotonic
from itertools import permutations, count
F=flint.fmpq
P=flint.fmpq_poly
C=flint.fmpq_mpoly_ctx.get(('a','b','s'))
a,b,s=C.gens()
zero=C.from_dict({})
one=C.from_dict({(0,0,0):1})
d=1-b; Y=1-s
W=s*s*(s-a)**2
V=(1-s)**2*(s-d)**2
N=[[3,-32,108,-144,66],[-32,388,-1404,1956,-924],[108,-1404,5316,-7644,3696],
   [-144,1956,-7644,11256,-5544],[66,-924,3696,-5544,2772]]
def dot(l,r):return 210*sum((l[i]*N[i][j]*r[j] for i in range(5) for j in range(5)),zero)
def prim(f):return C.from_dict({(i,j,k+1):c/(k+1) for (i,j,k),c in f.to_dict().items()})
def it(f,shift=0):
 o={}
 for (i,j,k),c in f.to_dict().items():o[(i,j,0)]=o.get((i,j,0),0)+c/(k+shift+1)
 return C.from_dict(o)
def L(t):return [t**(j+1) for j in range(5)]
def R(t):return [(1-t)*t**j for j in range(5)]
def qdiv(p,g):
 q,r=divmod(p,g)
 assert r.is_zero()
 return q
C2d=flint.fmpq_mpoly_ctx.get(('a','b'))
aa,bb=C2d.gens()
one0=C2d.from_dict({(0,0):1})
zero0=C2d.from_dict({})
def dcol(f,k=0):
 return C2d.from_dict({(i,j):v for (i,j,h),v in f.to_dict().items() if h==k})
def fs(poly,u,v,n):
 return sum((dcol(poly,i)*u**i*v**(n-i) for i in range(n+1)),zero0)
def dv(f):
 if f.degrees()[1]!=0:print(f.degrees());assert False
 a0=f.to_dict()
 return P([a0.get((i,0),0) for i in range(f.degrees()[0]+1)])
def rowdot(L,R):return 210*sum((L[i]*N[i][j]*R[j] for i in range(5) for j in range(5)),zero0)
def gcdgeo(f,known):
 for t in known:
  while True:
   h=f.gcd(t)
   if h.total_degree()==0:break
   f=f//h
 return f
qp=P
def monic(f):
    return f/f[f.degree()]



from functools import reduce
from time import monotonic
def project():
    p=prim(W);q=it(V)-prim(V)
    H,C2,J,I0,I1,I2=map(dcol,[it(p*V),it(s*W*q),it(p*q),it(W*V),it(s*W*V),it(s*s*W*V)])
    zD=H*I1-C2*I0;zN=H*I2-C2*I1
    G=[aa,bb,aa-(1-bb),H,J,zD,C2*zD-H*zN,C2,H-C2,
       C2-aa*H,C2-(1-bb)*H,zN-aa*zD,zN-(1-bb)*zD]
    wt=s*(1-s)
    Jgram=[flint.fmpq_mat([[F(1,(i+j+2)*(i+j+3)) for i in range(n)] for j in range(n)]).det() for n in range(1,5)]
    assert all(t>0 for t in Jgram)
    print('rational Jacobi Gram positive principal minors',list(map(str,Jgram)),flush=True)
    J4=1-14*s+56*s**2-84*s**3+42*s**4
    J5=-1+20*s-120*s**2+300*s**3-330*s**4+132*s**5
    assert all(it(wt*J4,k).is_zero() for k in range(4))
    assert all(it(wt*J5,k).is_zero() for k in range(5))
    Ai,Di=[dcol(w.compose(a,b,a)) for w in (J4,J5)],[dcol(w.compose(a,b,d)) for w in (J4,J5)]
    Si=[fs(w,C2,H,5) for w in (J4,J5)]
    pairdet=lambda v,w:v[0]*w[1]-v[1]*w[0]
    A,B,C=[gcdgeo(q,G) for q in (pairdet(Ai,Di),pairdet(Ai,Si),pairdet(Di,Si))]
    norms=[dv(A.resultant(X,'b')) for X in (B,C)]
    print('new Jacobi guards', [v.degrees() for v in (A,B,C)],'norms',[p.degree() for p in norms],
           'gcd',[(f.degree(),m) for f,m in norms[0].gcd(norms[1]).factor()[1]],flush=True)
    return [A,B,C],G,norms[0].gcd(norms[1])

def left_polynomials():
    t=monotonic()
    pp=prim(W); qq=it(V)-prim(V)
    H,S,J,I0,I1,I2=map(dcol,[it(pp*V),it(s*W*qq),it(pp*qq),it(W*V),it(s*W*V),it(s*s*W*V)])
    zd=H*I1-S*I0;zn=H*I2-S*I1
    dd=1-bb
    G=[aa,bb,aa-dd,H,J,zd,S*zd-H*zn,S,H-S,S-aa*H,S-dd*H,zn-aa*zd,zn-dd*zd,1-aa,dd,aa-bb]
    # L = (a^5 H^3 / (s(s-a))) L8. The clock divisions are exact before evaluation.
    L8=[fs(qdiv(a**5*e-30*pp*f,s*(s-a)),S,H,3) for e,f in zip(L(s),L(a))]
    D0=[one0]+[zero0]*4; Da=[(j+1)*aa**j for j in range(5)]
    R0=[one0]*5; Rd=[dd**j-(bb*j*dd**(j-1) if j else zero0) for j in range(5)]
    vr=[bb*dd**j for j in range(5)]
    vs=[(H-S)*S**j*H**(4-j) for j in range(5)]
    vl=[aa**(j+1) for j in range(5)]
    r0,r1=rowdot(L8,R0),rowdot(L8,Rd)
    R11=[r0*x-r1*y for x,y in zip(Rd,R0)]
    l0,l1=rowdot(D0,R11),rowdot(Da,R11)
    L7=[l0*x-l1*y for x,y in zip(Da,D0)]
    A_R,B_R=rowdot(L7,vr),rowdot(L7,vs)
    R8=[A_R*x-B_R*y for x,y in zip(vs,vr)]
    DD=rowdot(L8,R8);AL=rowdot(vl,R11)
    rr=rowdot(L8,vr);u=rowdot(L7,R0)
    G += [r0,r1,l0,l1,A_R,DD,AL]
    G += [reduce(lambda x,y:x.gcd(y),X) for X in (L8,L7,R11,R8)]
    kleft=[zero0]+[sum((210*N[i][j]*R8[j] for j in range(5)),zero0) for i in range(5)]
    def ev(rs,x):
        ans=zero0
        for u in reversed(rs): ans=ans*x+u
        return ans
    temp=kleft[-1];q=[temp]
    for x in kleft[-2:0:-1]:
        temp=x+temp*aa;q.append(temp)
    q=q[::-1]
    v0=ev(kleft,aa)
    term=S*(H-S)*(S-dd*H)*r1*(A_R*r0-u*rr)-aa**5*((S-dd*H)*r1*ev(q,one0)-(H-S)*r0*ev(q,dd))
    print('raw polynomial geometry',v0.degrees(),term.degrees(),'seconds',monotonic()-t,flush=True)
    marker=gcdgeo(v0,G);mark2=gcdgeo(term,G)
    print('live-deflated widths',marker.degrees(),mark2.degrees(),'seconds',monotonic()-t,flush=True)
    assert not marker.is_zero() and not mark2.is_zero()
    print('exact marker factors',[(p.degrees(),m) for p,m in marker.factor()[1]],flush=True)
    print('gcd',marker.gcd(mark2).degrees(),flush=True)
    residue=divmod(mark2,marker)[1]
    print('remainder',residue.degrees(),'seconds',monotonic()-t,flush=True)
    return marker,residue,mark2,G

def left_polynomials_port():
    t=monotonic()
    pp=prim(W); qq=it(V)-prim(V)
    H,S,J,I0,I1,I2=map(dcol,[it(pp*V),it(s*W*qq),it(pp*qq),it(W*V),it(s*W*V),it(s*s*W*V)])
    zd=H*I1-S*I0;zn=H*I2-S*I1
    dd=1-bb
    G=[aa,bb,aa-dd,H,J,zd,S*zd-H*zn,S,H-S,S-aa*H,S-dd*H,zn-aa*zd,zn-dd*zd,1-aa,dd,aa-bb]
    # L = (a^5 H^3 / (s(s-a))) L8. The clock divisions are exact before evaluation.
    L8=[fs(qdiv(a**5*e-30*pp*f,s*(s-a)),S,H,3) for e,f in zip(L(s),L(a))]
    D0=[one0]+[zero0]*4; Da=[(j+1)*aa**j for j in range(5)]
    R0=[one0]*5; Rd=[dd**j-(bb*j*dd**(j-1) if j else zero0) for j in range(5)]
    vr=[bb*dd**j for j in range(5)]
    vs=[(H-S)*S**j*H**(4-j) for j in range(5)]
    vl=[aa**(j+1) for j in range(5)]
    r0,r1=rowdot(L8,R0),rowdot(L8,Rd)
    R11=[r0*x-r1*y for x,y in zip(Rd,R0)]
    A0,B0=rowdot(vl,vr),rowdot(vl,vs)
    R8=[A0*x-B0*y for x,y in zip(vs,vr)]
    l0,l1=rowdot(D0,R8),rowdot(Da,R8)
    L7=[l0*x-l1*y for x,y in zip(Da,D0)]
    A_R=rowdot(L7,vr)
    DD=rowdot(L8,R8);AL=rowdot(vl,R11)
    rr=rowdot(L8,vr);u=rowdot(L7,R0)
    G += [r0,r1,l0,l1,A0,A_R,DD,AL]
    G += [reduce(lambda x,y:x.gcd(y),X) for X in (L8,L7,R11,R8)]
    kleft=[zero0]+[sum((210*N[i][j]*R8[j] for j in range(5)),zero0) for i in range(5)]
    def ev(rs,x):
        ans=zero0
        for u in reversed(rs): ans=ans*x+u
        return ans
    temp=kleft[-1];q=[temp]
    for x in kleft[-2:0:-1]:
        temp=x+temp*aa;q.append(temp)
    q=q[::-1]
    v0=rowdot(L7,R11)
    term=S*(H-S)*(S-dd*H)*r1*A0*(A_R*r0-u*rr)-aa**5*A_R*((S-dd*H)*r1*ev(q,one0)-(H-S)*r0*ev(q,dd))
    print('raw polynomial geometry',v0.degrees(),term.degrees(),'seconds',monotonic()-t,flush=True)
    marker=gcdgeo(v0,G);mark2=gcdgeo(term,G)
    print('live-deflated widths',marker.degrees(),mark2.degrees(),'seconds',monotonic()-t,flush=True)
    assert not marker.is_zero() and not mark2.is_zero()
    print('exact marker factors',[(p.degrees(),m) for p,m in marker.factor()[1]],flush=True)
    print('gcd',marker.gcd(mark2).degrees(),flush=True)
    residue=divmod(mark2,marker)[1]
    print('remainder',residue.degrees(),'seconds',monotonic()-t,flush=True)
    return marker,residue,mark2,G


def verify_jacobi():
    X,Y=aa,bb
    j4=lambda x:1-14*x+56*x**2-84*x**3+42*x**4
    j5=lambda x:-1+20*x-120*x**2+300*x**3-330*x**4+132*x**5
    K=210*sum((N[i][j]*X**i*Y**j for i in range(5) for j in range(5)),zero0)
    assert (X-Y)*K==105*(j5(X)*j4(Y)-j4(X)*j5(Y))
    u=P([0,1]);assert j4(u).gcd(j5(u)).degree()==0
    rows,G,F60=project()
    assert F60.degree()==60 and [(f.degree(),m) for f,m in F60.factor()[1]]==[(60,1)]
    print('exact inverse-Gram Jacobi identity and shared degree-60 width ingress',flush=True)

def main():
    verify_jacobi()
    B,BR,B0,G0=left_polynomials()
    A,R,T,G=left_polynomials_port()
    assert A.degrees()==B.degrees()==(21,18) and A.gcd(B).degrees()==(21,18)
    assert [(f.degrees(),m) for f,m in A.factor()[1]]==[((21,18),1)]
    assert T.degrees()==R.degrees()==(32,29)
    assert A.gcd(R).total_degree()==0
    coeff=A.to_dict()
    C0=reduce(lambda a,b:a.gcd(b),[P([coeff.get((i,j),0) for i in range(22)]) for j in range(19)])
    assert C0.degree()==0
    assert 18*32+29*21==1185
    print('both exact markers coincide up to unit; reduced opposite term (32,29); primitive b content 1',flush=True)
if __name__=='__main__':main()
