#!/usr/bin/env python3
from flint import (nmod_mpoly_ctx,nmod_poly,fmpz_mod_poly_ctx,
                   fq_default_ctx,fq_default_poly_ctx,fmpq_poly)
from functools import reduce
p=103; C=nmod_mpoly_ctx.get(('a','b','x','t'),p); a,b,x,t=C.gens(); Z=C.constant(0)
X=nmod_poly([0,1],p); iv=lambda k:pow(k,-1,p)
def jac(n):
 f=X**n*(1-X)**(n+1)
 for _ in range(n):f=f.derivative()
 q,r=divmod(f,1-X);assert r.is_zero()
 return q*iv(int(q[n]))
A,B=jac(8),jac(7)
assert A.gcd(B).is_one() and B.gcd(B.derivative()).is_one()
assert B(0)!=0 and B(1)!=0
assert [int(B(q)*A.derivative()(q)-A(q)*B.derivative()(q))%p for q in (0,1)]==[79,63]
QX=fmpq_poly([0,1])
for n,J in ((7,B),(8,A)):
 R=QX**n*(1-QX)**(n+1)
 for _ in range(n):R=R.derivative()
 R,rem=divmod(R,1-QX);assert rem.is_zero();R/=R[n]
 assert all((QX**j*(1-QX)*R).integral()(1)==0 for j in range(n))
 assert J==nmod_poly([int(c.numerator)*iv(int(c.denominator))%p for c in R],p)
def ev(f,u):return sum((int(c)*u**i for i,c in enumerate(f)),Z)
def exact(f,g):
 q,r=divmod(f,g);assert not r
 return q
def strip(f,ds):
 for d in ds:
  while f and not f%d:f//=d
 return f
W=exact(ev(B,a)*ev(A,x)-ev(A,a)*ev(B,x),x-a)
nu=W.compose(a,b,b,t); V=exact(W-nu,x-b)
assert W==(x-b)*V+nu and nu.degrees()[2]==0
S=[x*x-6*iv(5)*a*x+3*iv(10)*a*a,
   x**3-6*iv(5)*a*a*x+2*iv(5)*a**3,
   x**4-8*iv(7)*a**3*x+3*iv(7)*a**4]
U=[b*iv(5)-3*a*iv(20),
   b*b*iv(6)+2*b*a*iv(15)-a*a*iv(5),
   b**3*iv(7)+5*b*b*a*iv(42)+2*b*a*a*iv(21)-3*a**3*iv(14)]
for j,s0 in enumerate(S,2):
 assert all(sum((s0[(i,k,n,m)]*a**(i+n)*b**k*t**m*iv(n+power+1)
                 for i,k,n,m in s0.to_dict()),Z)==0 for power in (1,2))
 def mask_at_b(v):
    return sum((c*a**i*b**(k+n+1)*t**m*iv(n+1) for (i,k,n,m),c in v.to_dict().items()),Z)
 assert mask_at_b(x*(x-a)*s0)==b**2*(b-a)**2*U[j-2]
def basis(pivot):
 return [U[pivot]*S[k]-U[k]*S[pivot] for k in range(3) if k!=pivot]
def fs(pivot):
 Q0,Q1=basis(pivot)
 F=V.resultant(Q0+t*Q1,'x')
 d1,d2=F.derivative('t'),F.derivative('t').derivative('t')
 print('generic T degrees',F.degrees()[3],d1.degrees()[3],d2.degrees()[3],flush=True)
 assert [g.degrees()[3] for g in (F,d1,d2)]==[6,5,4]
 E=[strip(F.resultant(d1,'t'),[ev(B,a),U[pivot]]),strip(F.resultant(d2,'t'),[ev(B,a),U[pivot]])]
 ds=[g.degrees()[:2] for g in E]
 assert ds==([(482,270),(448,252)] if pivot==0 else [(488,276),(460,264)])
 print('bidegrees',ds,flush=True)
 P=[nu.resultant(i,'b') for i in E]
 G=P[0].gcd(P[1])
 vals=[0]*(G.degrees()[0]+1)
 for (i,j,k,m),v in G.to_dict().items():
  assert j==k==m==0; vals[i]=int(v)
 g=nmod_poly(vals,p)
 assert [q.degrees()[0] for q in P]==([5264,4900] if pivot==0 else [5348,5068])
 assert g.degree()==[1750,1876][pivot]
 print('projection degrees',[q.degrees()[0] for q in P],'gcd',g.degree(),
       [(f.degree(),e) for f,e in g.factor()[1]],flush=True)
 return E,g
def cooked(f,a,b,K,F):
 out=[F(0)]*(f.degrees()[2]+1)
 ap=[a**i for i in range(f.degrees()[0]+1)];bp=[b**i for i in range(f.degrees()[1]+1)]
 for (i,j,k,l),c in f.to_dict().items():
    assert l==0
    out[k]+=int(c)*ap[i]*bp[j]
 return K(out)
def resultant(A,B):
 if B.is_zero():return A[0]*0
 if B.degree()==0:return B[0]**A.degree()
 m,n=A.degree(),B.degree()
 R=A%B
 if R.is_zero():return A[0]*0
 return (-1)**(m*n)*B[n]**(m-R.degree())*resultant(B,R)
def finite(pivot,E,g):
 M=fmpz_mod_poly_ctx(p)
 passed=[]
 for f,e in g.factor()[1]:
    F=fq_default_ctx(modulus=M([int(c) for c in f]),fq_type='FQ_NMOD',var='w')
    K=fq_default_poly_ctx(F); aa=F.gen()
    def ua(G):
       out=[F(0)]*(G.degrees()[1]+1)
       powers=[aa**i for i in range(G.degrees()[0]+1)]
       for (i,j,k,l),c in G.to_dict().items():
          assert k==l==0
          out[j]+=int(c)*powers[i]
       return K(out)
    if ua(ev(B,a)).is_zero():continue
    c=reduce(lambda lhs,rhs:lhs.gcd(rhs),[ua(nu)]+[ua(q) for q in E])
    assert not c.is_zero()
    uz=ua(U[pivot])
    if uz.is_zero():continue
    while (h:=c.gcd(uz)).degree()>0:c//=h
    if c.degree()==0:continue
    assert c.degree()==1
    bb=-c[0]/c[1]
    VV=cooked(V,aa,bb,K,F)
    assert VV.degree()==6
    WW=cooked(W,aa,bb,K,F)
    assert WW==(K.gen()-bb)*VV
    # No exclusions for zero, unit or colliding marked nodes.
    Q0,Q1=(cooked(pol,aa,bb,K,F) for pol in basis(pivot))
    base=VV.gcd(Q0).gcd(Q1)
    assert base.degree()<3
    VV//=base; Q0//=base;Q1//=base
    VV/=VV[VV.degree()]
    k=3-base.degree()
    yy=K.gen(); dd=VV.degree()
    R=K(0)
    for j in range(dd+1):
       pol=K(1)
       for v0 in range(dd+1):
          if v0!=j:pol=pol*(yy-v0)/F((j-v0)%p)
       R+=pol*resultant(VV,Q0+j*Q1)
    # Monicity makes these the values of a single degree <= dd
    # polynomial even at X-degree drop of Q0+j*Q1.
    assert not R.is_zero()
    gg=R; der=R
    for _ in range(k-1):
       der=der.derivative();gg=gg.gcd(der)
    assert VV.gcd(Q1).degree()<k and gg.is_one()
    passed.append(f.degree())
 want=[[4,5,5,6,12,13,29,145,243],[3,5,5,14,15,81,103,278]][pivot]
 assert sorted(passed)==want
 print('pivot',pivot,'linear-b fibres',sorted(passed),'projective gcd gate passed',flush=True)
if __name__=='__main__':
 for j in (0,1):
  E,g=fs(j); finite(j,E,g)
