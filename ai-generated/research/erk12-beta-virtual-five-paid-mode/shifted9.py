"""Exact live-carrier first-Beta-nine continuation of the paid cubic leakage."""
from mode import *

def carrier2(c,p,C,m=2):
 ix=[0]+list(range(9,19))
 raw=[c[i]for i in ix]
 nd=[pp(raw[:i]+raw[i+1:],v)for i,v in enumerate(raw)]
 a,b,t=c[-3:]
 rt=-T(0,t);rb=m*rt
 Lt=-T(1,t)/rt
 Lb=(t*(T(0,b)+rb)-T(1,b))/rb
 L=interp(t,b,Lt,Lb)
 P=interp(t,b,C(0),rt*(T(0,b)+rb)/rb)
 n=rt*T(0,a)+(rb-rt)*(t*T(0,a)-T(1,a))/(t-b)
 d=rt+(rb-rt)*(t-ev(L,a))/(t-b)-ev(P,a)
 ra=-n/d
 Qr=polyfit([a,b,t],[v*w*q for v,w,q in zip(p[-3:],[ra,rb,rt],nd[-3:],strict=True)])
 R=[C(0)]*19
 for i,dd in zip(ix,nd,strict=True):R[i]=ev(Qr,c[i])/dd
 return R,L,P,Qr

def shifted9(y,C,exact=True):
 A,p,c,h,th,eta=baseline(y,C,exact)
 old=[list(a)for a in A]
 F0=shape(A,V6)
 R,L,P,Qr=carrier2(c,p,C)
 W=[p,[u*v for u,v in zip(p,c,strict=True)],R,
      [u*v*v for u,v in zip(p,c,strict=True)],[u*v for u,v in zip(R,c,strict=True)]]
 Out=[[u*T(0,x)+v for u,x,v in zip(p,c,R,strict=True)],
      [u*T(1,x)+v*ev(L,x)for u,x,v in zip(p,c,R,strict=True)],
      [v*ev(P,x)for x,v in zip(c,R,strict=True)],
      [u*T(2,x)for u,x in zip(p,c,strict=True)],[C(0)]*19]
 dif=[[z-x for z,x in zip(q,tr(A,p0),strict=True)]for q,p0 in zip(Out[:3],W[:3],strict=True)]
 for j in range(19):
  pos=list(range(max(j+1,16),19))
  if not pos:
   if exact:assert all(t[j]==0 for t in dif)
   continue
  n=len(pos)
  x=sol([[w[i]for i in pos]for w in W[:n]],[z[j]for z in dif[:n]])
  if exact:assert all(dot([w[i]for i in pos],x)==z[j]for w,z in zip(W[:3],dif,strict=True))
  for i,t in zip(pos,x,strict=True):A[i][j]+=t
 M=[F0[t][:14]for t in V6]
 def res(k):
  q=[z-x for z,x in zip(Out[k],tr(A,W[k]),strict=True)]
  return [dot(q,F0[t])for t in V6]
 aa,bb=[rect(M,res(j),13,C,exact)for j in (3,4)]
 B=[[row[i]for i in range(14,19)]for row in W]
 for j,(u,v)in enumerate(zip(aa,bb,strict=True)):
  z=sol(B,[C(0)]*3+[u,v])
  for i,t in enumerate(z,14):A[i][j]+=t
 if exact:
  assert [tr(A,w)for w in W[:3]]==Out[:3]
  assert all(not any(res(k))for k in (3,4))
  assert [sum(row,C(0))for row in A]==c
  assert all(sum((u-v)*F0[t][j]for j,(u,v)in enumerate(zip(A[i],old[i],strict=True)))==0
                     for i in range(19)for t in TT)
  assert not any(tr(A,th))
  exact_ranks(A,C)
 defect=6*dot(tr(A,[p0*pw(x,3)for p0,x in zip(p,c,strict=True)]),[pw(x,5)for x in c])-C(Q(1,110))
 return A,p,c,h,th,R,L,P,Qr,defect

if __name__=='__main__':
 y=field();A,p,c,h,th,R,L,P,Qr,d=shifted9(y,F)
 assert d and Qr[-1]
 print('Exact cubic: all 3 full and 2 graded adjoints; paid H model unchanged.')
 y=interval_root()
 A,p,c,h,th,R,L,P,Qr,d=shifted9(y,I,False)
 assert Q('0.00001244235')<d.lo<=d.hi<Q('0.00001244237')
 assert Q('-0.000001000')<Qr[-1].lo<=Qr[-1].hi<Q('-0.000000997')
 assert all((u-v).sign()for i,u in enumerate([c[0],I(E)]+c[9:])
                           for v in ([c[0],I(E)]+c[9:])[i+1:])
 assert all(p[i].sign()for i in [0,6,7,8]+list(range(10,19)))
 assert all(h[i].sign()for i in range(9,19)) and A[10][9].sign()
 print('Oriented y, live A[y,x], penultimate, terminal:',
       c[10].show(),A[10][9].show(),c[-2].show(),c[-1].show())
 print('Oriented coefficient of scalar carrier X²',Qr[-1].show(),'; size-ten defect',d.show())
