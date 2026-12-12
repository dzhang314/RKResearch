"""Residue test when the unique projective pole is the fifth proper debut."""
from itertools import combinations, permutations
import sys

DIRECT=(sys.argv[1:]==["direct"])

def guards(F,p,m,fs,vanishes,units):
 if not DIRECT:return unit_fibres(F,p,m,fs,vanishes=vanishes,units=units)
 a=not vanishes or unit_direct(F,fs,vanishes=vanishes)
 b=not units or unit_direct(F,[*fs,prod(units)])
 return a and b

def far_fifth(F,rs,v,early=False,remaining=()):
 R=fq_default_poly_ctx(F);X=R([0,1]);zero,one=F(0),F(1)
 a,t,u,d=rs
 ve=F(J7[-1])
 def J(f,r):return sum(a*r**(j+1)/F(j+1) for j,a in enumerate(f.coeffs()))
 def card(r,ns):
  p=prod(R([-q,one]) for q in ns if q!=r)
  return p/p(r)
 def basis(first):
  ff=[];mm=[]
  for r in first:
   c=card(r,(zero,*first));w=2*c.derivative()(r)
   ff.append((c*c*R([1+w*r,-w])).derivative())
   mm.append((c*c*R([r,-1])).derivative())
  return ff,mm
 Q=X*prod(R([-r,one]) for r in rs)
 jp=[[J(f,r) for r in rs] for f in (Q,X*Q,X*X*Q)]
 def sr(h,vals):
  M=[[s,r*s,r*r*s,w,p] for s,r,w,p in zip(h,rs,v,vals)]
  return det(M+[[zero,zero,one,zero,zero]]),det(M+[[zero,zero,zero,ve,zero]])
 def cross_first(rows):
  slopes=[];seconds=[];const=[]
  for M in rows:
   slopes.append(det(M+[[zero,zero,one,zero,zero]]))
   seconds.append(det(M+[[zero,one,zero,zero,zero]]))
   const.append(det(M+[[zero,zero,zero,ve,zero]]))
  corr=det(rows[0]+[[zero,zero,zero,zero,one/F(56)]])
  T0,T1,T2=slopes;C0,C1,C2=const
  return ((seconds[0]-T1)*C1+T0*(-C2+corr)-(seconds[1]-T2)*C0+T1*C1)
 def rows(h,p):
  return [[s,r*s,r*r*s,w,z] for s,r,w,z in zip(h,rs,v,p)]
 def R5(h):return cross_first([rows(h,p) for p in jp])
 ff,mm=basis((a,t,u))
 if early:
  G=X*prod(R([-r,one]) for r in (a,t,u))
  q=[J(G*X**i,t) for i in range(3)]
  ph=G*R([-q[1],q[0]]);ps=G*R([-q[2],zero,q[0]])
  u0=(X*J(ph,a)*(u-d)+J(ph,u)*(d-a))/(u-a)
  u1=(X*J(ps,a)*(u-d)+J(ps,u)*(d-a))/(u-a)
  F0,H0,J0,J1=ph(d),ps(d),J(ph,d),J(ps,d)
  N=F0*J1-H0*J0;D=F0*u1-H0*u0;Y=J0*u1-J1*u0
  p0=mm[0]*one;pm=mm[2]*one
  R4=Y*((p0(d)+X*pm(d))*D+X*N)-(J(p0,d)+X*J(pm,d))*D*D
  MM=[]
  for q in jp:
   MM.append([[one,a,a*a,v[0],q[0]], [zero,zero,zero,v[1],q[1]],
     [X,u*X,u*u*X,v[2],q[2]], [X*N,d*X*N,d*d*X*N,D*v[3],D*q[3]]])
  R5r,rm=divmod(cross_first(MM),X**3)
  assert rm==0
  return R4.degree()==3 and R4.gcd(R5r).degree()==0
 f=[q(d) for q in ff];j=[J(q,d) for q in ff];p=[q(d) for q in mm];pj=[J(q,d) for q in mm]
 l=[(r-d)*q for r,q in zip(rs,f)]
 it=[(r-d)*q for r,q in zip(rs,j)]
 pole=cross(f,l);sing=cross(l,it)
 if all(x==0 for x in pole) or all(x==0 for x in sing):return False
 if R5([*pole,-dot(pole,p)])==0:return False
 q=(dot(sing,j)-X)*(dot(sing,p)+X)-dot(sing,pj)*dot(sing,f)
 if q.gcd(R(R5([*sing,X]))).degree()!=0:return False
 k=next(k for k in range(3) if l[k]!=0)
 i,jj=[q for q in range(3) if q!=k]
 x,y=BP(F,{(1,0):one}),BP(F,{(0,1):one})
 h=[None]*3;h[i]=x;h[jj]=y;h[k]=(one-l[i]*x-l[jj]*y)*(one/l[k])
 f0=dot(h,f);I=dot(h,it);H=dot(h,j)-I*f0;Y=dot(h,p)+H
 hh=h+[H]
 q4=I*Y-dot(h,pj)
 lcphi=dot(h,[q[6] for q in ff]);lcchi=dot(h,[(r-d)*q[6] for r,q in zip(rs,ff)])
 Xi=lcphi-f0*lcchi;Ji=Xi*(one/7)
 M=dot(h,[q[6] for q in mm])-Y*lcchi;JM=M*(one/7)
 Ce=(Ji*M-Xi*JM,Ji+f0*M-Xi*Y,f0)
 pairs=[sr(hh,q) for q in jp[:2]]
 (T0,B0),(T1,B1)=pairs
 JxXi=[dot(h,[J(X*f,r) for f in ff])-f0*dot(h,[(s-d)*J(X*f,r) for s,f in zip(rs,ff)]) for r in rs]
 A2=[[h,r*h,r*r*h,w,-j] for r,h,w,j in zip(rs,hh,v,JxXi)]
 T2=det(A2+[[zero,zero,one,zero,f0]])
 B2=det(A2+[[zero,zero,zero,ve,Xi*(one/F(56))]])
 pairs.append((T2,B2))
 Delta=det([[r0,r*r0,r*r*r0,v0] for r0,r,v0 in zip(hh,rs,v)])
 A3=[[h,r*h,r*r*h,w,j] for r,h,w,j in zip(rs,hh,v,jp[2])]
 T3=det(A3+[[zero,zero,one,zero,zero]])
 B3=det(A3+[[zero,zero,zero,ve,one/F(8)]])
 T4=Xi*T3-Delta*f0
 B4=Xi*B3-Delta*Ji
 pairs.append((T4,B4))
 q5=[R5(hh),*[A*D-C*B for (A,B),(C,D) in combinations(pairs,2)]]
 C3=(M*B3-Delta*JM,B3+M*T3-Delta*Y,T3)
 def elm(T,B,q):return q[0]*T*T-q[1]*T*B+q[2]*B*B
 dm=[];mats=[]
 cards=[card(r,(zero,*rs)) for r in rs]
 for k in (0,1):
  mat=[[J(X**k*c,r) for c in cards]+[J(X**(k+1)*Q,r)] for r in rs]
  mats.append(mat)
  vals=[]
  for eta in (zero,one,-one):
   hhh=hh+[eta]
   M0=[[s,r*s,r*r*s,w,-dot(q,hhh)] for r,s,w,q in zip(rs,hh,v,mat)]
   vals.append(det(M0+[[zero,zero,eta,ve,-eta/F(8) if k else zero]]))
  dm.append((vals[0],(vals[1]-vals[2])*(one/2),(vals[1]+vals[2])*(one/2)-vals[0]))
 ns=[q4,*q5,*[elm(T,B,u) for T,B in pairs for u in (Ce,C3,*dm)]]
 A5=[[s,r*s,r*r*s,w,-dot(q,hh)] for r,s,w,q in zip(rs,hh,v,mats[1])]
 M1s=det(A5+[[zero,zero,one,zero,zero]])
 nog=guards(F,17,4,[*ns,f0],[T0],[B0])
 no=unit(F,17,4,[*ns,f0,M1s-Delta*Y])
 def cramer(vals):
  m0=[[hh[i],rs[i]*hh[i],rs[i]*rs[i]*hh[i],v[i]] for i in range(4)]
  return [det([z[:c]+[vv]+z[c+1:] for z,vv in zip(m0,vals)]) for c in range(4)]
 dets=[cramer(vals) for vals in jp]
 Q0,Q1,Q2=dets
 q0,q1=Q0[:3],Q1[:3]
 res=det([q0+[zero],[zero]+q0,q1+[zero],[zero]+q1])
 fin=[
  guards(F,17,4,[*ns,T1],[f0],[]),
  guards(F,17,4,[*ns,Delta],[f0],[]),
  guards(F,17,4,[*ns,res],[f0],[]),
 ]
 for g,vg in remaining:
  def at(q):return sum(w*g**i for i,w in enumerate(q[:3]))
  D=at(Q1)-g*at(Q0)
  V=Delta*(J(X*Q,g)-g*J(Q,g))-vg*(Q1[3]-g*Q0[3])
  U=Delta*J(Q,g)*D-at(Q0)*V-vg*Q0[3]*D
  fin.append(guards(F,17,4,[*ns,D],[f0],[]))
  ch=dot(h,[(r-d)*f(g) for r,f in zip(rs,ff)])
  jch=dot(h,[(r-d)*J(f,g) for r,f in zip(rs,ff)])
  M0=dot(h,[f(g) for f in mm])-Y*ch
  JM0=dot(h,[J(f,g) for f in mm])-Y*jch
  check=U*(M0*D+V)-Delta*Q(g)*D*(JM0*D+Y*(g-d)*V)
  fin.append(guards(F,17,4,[*ns,check],[f0],[]))
 G=d*f0+1
 raw=[]
 for ids in combinations(range(5),4):
  dets=[]
  for eta in (zero,one):
   A0=[[s*(f0*r-G),r*s*(f0*r-G),w,z] for r,s,w,z in zip(rs,hh,v,jp[0])]+[[zero,f0*eta,ve,zero]]
   dets.append(det([A0[i] for i in ids]))
  raw.append(dets)
 for k,mat in enumerate(mats):
  dets=[]
  for eta in (zero,one):
   hhh=hh+[eta]
   Md=[[s,r*s,r*r*s,w,-dot(q,hhh)] for r,s,w,q in zip(rs,hh,v,mat)]
   dets.append(det(Md+[[f0*f0,f0*G,G*G,zero,-Y*(f0 if k==0 else G)]]))
  raw.append(dets)
 es=[q4,*q5]
 for T,B in pairs:
  A,C=[elm(T,B,q) for q in dm]
  es.extend([A,f0*C-G*A,*[(b-a)*B-a*T for a,b in raw]])
 A6=[[h,r*h,r*r*h,w,j] for r,h,w,j in zip(rs,hh,v,jp[0])]
 Bside=det(A6+[[zero,one,zero,zero,zero]])
 mag=guards(F,17,4,es,[f0],[Xi,Delta,Bside,B0])
 mask=unit(F,17,4,[*es,Bside*Xi*((one/7)-Y)+B0])
 return all((no,mask,nog,mag,*fin))


def four_role_orbits(p,rs,early):
 frob={i:next(j for j,y in enumerate(rs) if x**p==y) for i,x in enumerate(rs)}
 def canon(inds):
  a,t,u,d=inds
  if early:return min(a,u),t,max(a,u),d
  return (*sorted((a,t,u)),d)
 rest={canon(x) for x in permutations(range(len(rs)),4)}
 while rest:
  x=min(rest);ys={x};z=canon(tuple(frob[i] for i in x))
  while z!=x:
   assert z not in ys
   ys.add(z);z=canon(tuple(frob[i] for i in z))
  rest-=ys
  yield x,len(ys)

def main():
 F,m,zs=roots_at(17,17);assert m==4
 for early in (True,False):
  n,reps=0,0
  for ids,mult in four_role_orbits(17,[r for r,_ in zs],early):
   rr,vs=zip(*(zs[i] for i in ids))
   others=tuple(zs[j] for j in range(6) if j not in ids)
   assert far_fifth(F,rr,vs,early,others),(early,ids)
   n+=mult;reps+=1
  assert n==(180 if early else 60)
  print(('Early-dead' if early else 'All-live')+f": {n} far-fifth roles in {reps} Frobenius orbits.",flush=True)
if __name__=="__main__":main()
