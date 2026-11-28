#!/usr/bin/env python3
"""Exact inverse and forward head controls for the regular non-origin one-pair chart."""
from fractions import Fraction as F
from collections import Counter
import sys
sys.path.insert(0,sys.argv[1])
from spectrum import (mul,add,scale,nodes,val,moment,primitive,cubic,delta,late,
                      sqrtq,distinct,require,Reject,head,nonlinear)
import literal

def determinant(M):
 a,b,c=M
 return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])

def replace(M,j,c):return [[u if i!=j else v for i,u in enumerate(row)] for row,v in zip(M,c)]

def outer_pencil(c,f):
  M=mul([0,-c,1],[0,-c,1]);J=primitive(M)
  pols=[mul([-1,1],a)for a in [J,M,[0]+M]]
  mat=[[moment(u,i)for i in range(3)] for u in pols]
  b=determinant(mat)
  V=cubic(c)
  assert V[-1] and b==c*c*V[-1]/80015040000
  W=[determinant(replace(mat,j,[0,1,f]))/b for j in range(3)]
  U=[u/V[-1] for u in V]
  assert [moment(mul(k,U)) for k in pols]==[0,0,0]
  assert [moment(mul(k,W)) for k in pols]==[0,1,f]
  return U,W

def headData(c,Q):
  B=nodes([F(0),F(1),c]);X=[0,-c,1];V=cubic(c);D=delta(c)
  m=[moment(mul(B,Q),j) for j in range(4)]
  H=[sum(m[j]*V[i+j+1] for j in range(3-i)) for i in range(3)]
  n=(val(Q,c)+D*Q[0])/(c*D)
  return dict(c=c,B=B,X=X,V=V,D=D,n=n,m=m,H=H,Q=Q)

def linearF(W,P):
  P=list(P)+[0]*(5-len(P))
  c,B,X,V,n,m,H,Dc=(W[k] for k in ("c","B","X","V","n","m","H","D"))
  F0=mul(B,P)
  L0,L1=moment(F0),moment(F0,1)
  k=L1-c*L0
  l=L0-(Dc+1)*L1/c
  j=moment(mul(F0,X),1)*W["Q"][4]-l*n
  mu=[sum(P[q]*m[q-i-1] for q in range(i+1,5)) for i in range(4)]
  K=add(mul(add(mu,[-j]),V),scale(mul(H,P),-1))
  assert not any(K[4:])
  return K[:4],k,l,j,mu

def setup(c,P,f):
  U,W=outer_pencil(c,f)
  Fbase=mul([-f,1],U)
  Fdir=mul([-f,1],W)
  Hs=[linearF(headData(c,[0]*j+P+[0]*(2-j)),Fdir)[0] for j in range(3)]
  Kbase,k0,l0,*_=linearF(headData(c,[0,0]+P),Fbase)
  Kdir,k1,l1,*_=linearF(headData(c,[0,0]+P),Fdir)
  assert not any(Kbase)
  assert k0==-f*l0 and l0==-c*delta(c)/(840*cubic(c)[-1])
  return U,W,k0,l0,k1,l1,Hs

def linear_head(c,P,f,R):
  U,W,k0,l0,k1,l1,Hs=setup(c,P,f)
  nps,nss,const=[v[0] for v in Hs]
  npr,nsr,cr=[val(v,R)for v in Hs]
  piv=nps*nsr-nss*npr
  p=nss*cr-const*nsr
  s=nps*cr-const*npr
  K=[Hs[0][j]*p-Hs[1][j]*s+Hs[2][j]*piv for j in range(4)]
  assert not K[0] and not val(K,R)
  wr=val(W,R)
  ur=val(U,R)
  kk=k0*wr-k1*ur
  ll=l0*wr-l1*ur
  C=kk*K[3]-ll*(K[2]+R*K[3])
  Td=[x*wr-y*ur for x,y in zip(U,W+[0])]
  F1=Td[2]+R*Td[3]
  F0=Td[1]+R*F1
  assert not (Td[0]+R*F0)
  discs=s*s-4*p*piv
  disct=F1*F1-4*F0*wr
  return C,piv,s,p,K,discs,disct,wr

def roots_g_h(c,f,R,W,U):
  den=val(W,R)
  require(den,"R_W")
  lam=-val(U,R)/den
  require(lam,"f_pivot")
  UU=add(U,scale(W,lam))
  sa=UU[2]+R
  pa=UU[1]+R*sa
  require(not (UU[0]+R*pa),"internal_host")
  disc=sa*sa-4*pa
  v=sqrtq(disc)
  require(v and v!=0,"late_square")
  return (-sa+v)/2,(-sa-v)/2,lam

def with_pinned_head(c,d,a,f):
  w=(delta(c)-1)/c
  require(1+w*d,"e_pivot")
  e=(c-d)/(1+w*d)
  require(distinct([0,1,c,d,e,a,f]),"early_collision")
  Q=nodes([d,e])
  U,W,k0,l0,k1,l1,Hs=setup(c,Q,f)
  psp,sss,cst=[v[0] for v in Hs]
  bp=psp*a-sss
  bn=sss*a-cst
  require(bp, "inverse_b_pivot")
  b=bn/bp
  K=[Hs[0][j]*a*b-Hs[1][j]*(a+b)+Hs[2][j]for j in range(4)]
  assert not K[0]
  if K[3]:
    sq=sqrtq(K[2]**2-4*K[3]*K[1])
    require(sq is not None,"host_square")
    hs={(-K[2]+sg*sq)/(2*K[3]) for sg in (-1,1)}
  else:
    require(K[2],"host_linear")
    hs={-K[1]/K[2]}
  answers=[]
  for R in hs:
    try:
      g,h,lam=roots_g_h(c,f,R,W,U)
      k,l=k0+lam*k1,l0+lam*l1
      require(k+l,"origin")
      require(k*K[3]==l*(K[2]+R*K[3]),"affine_divisibility")
      require((k or l) and (K[3] or K[2]+R*K[3]),"cofactor_zero")
      require(distinct([0,1,c,d,e,a,b,f,g,h,R]),"literal_collisions")
    except Reject as ex:continue
    for g,h in [(g,h),(h,g)]:
      try:
        v=late(c,d,g,R)
        assert v[:3]==(e,f,h)
        s=head(c,d,g,R,a,b,v,origin=False)
        z=nonlinear(s)
        A,w,x=literal.full(s,z)
      except Reject:continue
      err,count=literal.rooted(A,x,w,10)
      assert not err and sum(count.values())==1205
      bush=11*sum(u*z**10 for u,z in zip(w,x))-1
      require(bush,"order11_bush")
      answers.append(dict(A=A,b=w,c=x,clocks=[c,d,e,a,b,f,g,h,R],bush=bush))
  require(answers,"physical_chronology")
  return answers
