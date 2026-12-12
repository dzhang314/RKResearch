"""Nearby Lobatto reduction at nineteen, with a distinct lifted root at one."""
from itertools import combinations, permutations
import sys

DIRECT=(sys.argv[1:]==["direct"])

def symbolic_divider():
 # Exact polynomial-in-the-omitted-root pseudo-remainder calculation.
 import sympy as s
 x,r=s.symbols("x r")
 A=sum(c*x**i for i,c in enumerate(J6))
 B=sum(c*x**i for i,c in enumerate(J7))
 D,rem=s.div(B*A.subs(x,r)-A*B.subs(x,r),x-r,x)
 assert rem==0
 H=s.prem(840*s.integrate(x*D,x),D,x)
 V=s.prem(x*A,D,x)
 N=s.expand(V.coeff(x,5)*H-H.coeff(x,5)*V)
 W,rem=s.div(N,(r-1)**2,r)
 assert rem==0
 scale=7940839295923329107812500
 assert scale%19 and s.expand(W.subs(r,1))==scale*(240*x**4-402*x**3+216*x**2-41*x+2)

def integer_jet_divider():
 # Independent arithmetic in Z[z]/z^3, z=R-1. It verifies
 # N(1)=N'(1)=0 and [z^2]N(1+z) coefficient by coefficient.
 zz=(0,0,0);one=(1,0,0);r=(1,1,0)
 def add(a,b):return tuple(x+y for x,y in zip(a,b))
 def sub(a,b):return tuple(x-y for x,y in zip(a,b))
 def mul(a,b):return tuple(sum(a[i]*b[j-i] for i in range(j+1)) for j in range(3))
 def sm(a,b):return tuple(a*x for x in b)
 def ev(q):
  z=zz
  for c in reversed(q):z=add(mul(z,r),(c,0,0))
  return z
 ar,br=ev(J6),ev(J7)
 numerator=[sub(sm(b,ar),sm(a,br)) for a,b in zip(J6+[0],J7)]
 D=[zz]*7
 for i in range(7,0,-1):
  c=numerator[i];D[i-1]=c
  numerator[i-1]=add(numerator[i-1],mul(c,r))
 assert numerator[0]==zz
 d6=D[-1]
 def prem(a):
  a=list(a)
  for i in range(len(a)-1,5,-1):
   top=a[i]
   a=[mul(c,d6) for c in a]
   for j,z in enumerate(D):
    k=i-6+j
    a[k]=sub(a[k],mul(z,top))
   assert a.pop()==zz
  return a
 H=prem([zz,zz]+[sm(840//(i+2),c) for i,c in enumerate(D)])
 V=prem([zz]+[(c,0,0) for c in J6])
 N=[sub(mul(V[5],a),mul(H[5],b)) for a,b in zip(H,V)]
 scale=7940839295923329107812500
 assert scale%19
 assert N==[(0,0,c*scale) for c in (2,-41,216,-402,240,0)]

def near_lobatto_role(F,p,m,rs,v,early_only=False,remaining=()):
 R=fq_default_poly_ctx(F)
 Z=R([0,1])
 one,zero=F(1),F(0)
 def prim(q,r):return sum(a*r**(j+1)/F(j+1) for j,a in enumerate(q.coeffs()))
 def card(i,nodes):
  w=prod(R([-x,one]) for x in nodes if x!=i)
  return w/w(i)
 def basis(a):
  f=[];g=[]
  for r in a:
   c=card(r,(zero,*a))
   w=2*c.derivative()(r)
   f.append((c*c*R([1+w*r,-w])).derivative())
   g.append((c*c*R([r,-one])).derivative())
  return f,g
 def scalar(h,vals):
  rows=[[a,r*a,r*r*a,vv,b] for a,r,vv,b in zip(h,rs,v,vals)]
  e=rs[4]
  return det(rows+[[1,e,e*e,0,0]]),det(rows+[[0,0,0,v[4],vals[4]]])
 a,t,u,d,e=rs
 P=prod(R([-r,one]) for r in (zero,a,t,u,d,e))
 JP=[[prim(probe,r) for r in rs] for probe in (P,Z*P)]
 if all(r!=1 for r in rs):
  B=R([2,-41,216,-402,240])
  JP[1]=[B(r) for r in rs]
 def R5(h):
  A,B=scalar(h,JP[0]);C,D=scalar(h,JP[1])
  return A*D-C*B
 # The first two live labels in the early-dead branch are a,u.
 _,mm=basis((a,t,u))
 G=prod(R([-r,one]) for r in (zero,a,t,u))
 ell=[prim(Z**i*G,t) for i in range(3)]
 ph=G*R([-ell[1],ell[0]])
 ps=G*R([-ell[2],zero,ell[0]])
 fa,fu=prim(ph,a),prim(ph,u);ga,gu=prim(ps,a),prim(ps,u)
 F0,H0,ja,jb=ph(d),ps(d),prim(ph,d),prim(ps,d)
 U=(Z*fa*(u-d)+fu*(d-a))/(u-a)
 V=(Z*ga*(u-d)+gu*(d-a))/(u-a)
 N=F0*jb-H0*ja
 D=F0*V-H0*U
 X=ja*V-jb*U
 p0=mm[0](d)+mm[2](d)*Z
 Jp0=prim(mm[0],d)+prim(mm[2],d)*Z
 ER=X*(p0*D+Z*N)-Jp0*D*D
 pair=[]
 for JPj in JP:
  rows=[[one,a,a*a,v[0],JPj[0]],
        [zero,zero,zero,v[1],JPj[1]],
        [Z,u*Z,u*u*Z,v[2],JPj[2]],
        [Z*N,d*Z*N,d*d*Z*N,D*v[3],D*JPj[3]]]
  pair.append((det(rows+[[one,e,e*e,zero,zero]]),det(rows+[[zero,zero,zero,v[4],JPj[4]]])))
 Q=pair[0][0]*pair[1][1]-pair[1][0]*pair[0][1]
 reduced,rem=divmod(R(Q),Z**3)
 early=rem.is_zero() and ER.degree()==3 and ER.gcd(reduced).degree()==0

 if early_only:return early
 # Restore names used by the all-live check.
 first=(a,t,u);ff,mm=basis(first)
 f=[r(d) for r in ff]
 j=[prim(r,d) for r in ff]
 pc=[r(d) for r in mm]
 jc=[prim(r,d) for r in mm]
 l=[(r-d)*q for r,q in zip(first,f)]
 it=[(r-d)*q for r,q in zip(first,j)]
 pole=cross(f,l); sing=cross(l,it)
 if all(x==0 for x in pole) or all(x==0 for x in sing):return False
 poleok=R5([*pole,-dot(pole,pc)])!=0
 sg=(dot(sing,j)-Z)*(dot(sing,pc)+Z)-dot(sing,jc)*dot(sing,f)
 singok=sg.gcd(R(R5([*sing,Z]))).degree()==0
 if not (poleok and singok):return False
 k=next(k for k in range(3) if l[k]!=0)
 i,jj=[w for w in range(3) if w!=k]
 def heads(a,b):
  h=[None]*3
  h[i],h[jj]=a,b
  h[k]=(one-l[i]*a-l[jj]*b)/l[k] if not isinstance(a,BP) else (one-l[i]*a-l[jj]*b)*(one/l[k])
  return h
 def fourth(h):
  F=dot(h,f); I=dot(h,it)
  H=dot(h,j)-I*F
  Y=dot(h,pc)+H
  return F,H,Y,I*Y-dot(h,jc)

 x=BP(F,{(1,0):one});y=BP(F,{(0,1):one})
 h=heads(x,y)
 F0,H,Y,Q4=fourth(h)
 Hh=h+[H]
 T0,B0=scalar(Hh,JP[0]);T1,B1=scalar(Hh,JP[1])
 Q5=T0*B1-T1*B0
 phie=dot(h,[f(e) for f in ff])
 Jphie=dot(h,[prim(f,e) for f in ff])
 chi=dot(h,[(r-d)*f(e) for r,f in zip(first,ff)])
 Jchi=dot(h,[(r-d)*prim(f,e) for r,f in zip(first,ff)])
 Xi,JXi=phie-F0*chi,Jphie-F0*Jchi
 W=1-F0*(e-d)
 Me=dot(h,[f(e) for f in mm])-Y*chi
 JMe=dot(h,[prim(f,e) for f in mm])-Y*Jchi
 cs=(JXi*Me-Xi*JMe,JXi-W*Me-Xi*Y*(e-d),-W)
 def elim(A,B,cs):return cs[0]*A*A-cs[1]*A*B+cs[2]*B*B
 E0,E1=elim(T0,B0,cs),elim(T1,B1,cs)
 cards=[card(r,(zero,*rs)) for r in rs]
 mats=[[[prim(c if not k else Z*c,r) for c in cards] for r in rs] for k in range(2)]
 def mark(T,B,mat):
  ys=[]
  for y in (zero,one,-one):
   hh=Hh+[y]
   rows=[[h,h*r,h*r*r,vv,-dot(q,hh)] for h,r,vv,q in zip(hh,rs,v,mat)]
   ys.append(det(rows))
  return elim(T,B,(ys[0],(ys[1]-ys[2])*(one/2),(ys[1]+ys[2])*(one/2)-ys[0]))
 ns=[Q4,Q5,E0,E1,*(mark(T,B,U) for T,B in ((T0,B0),(T1,B1)) for U in mats)]
 def mask_eqs(T,Bb,E):
  A,B=(mark(T,Bb,mat) for mat in mats)
  gc=d*F0+1
  Delta=det([[h,r*h,r*r*h,vv] for r,h,vv in zip(rs,Hh,v)])
  aff=lambda a,b:(b-a)*Bb-a*T
  minors=[]
  for cs0 in combinations(range(5),4):
   ds=[]
   for y in (zero,one):
    hv=Hh+[y]
    ds.append(det([[hv[i]*(F0*rs[i]-gc),hv[i]*rs[i]*(F0*rs[i]-gc),v[i],JP[0][i]] for i in cs0]))
   minors.append(aff(*ds))
  for k,mat in enumerate(mats):
   ds=[]
   for y in (zero,one):
    hv=Hh+[y]
    Rr=[[h,r*h,r*r*h,vv,-dot(q,hv)] for r,h,vv,q in zip(rs,Hh,v,mat)]
    ds.append(det(Rr+[[F0*F0,F0*gc,gc*gc,zero,-Y*(F0 if k==0 else gc)]]))
   minors.append(aff(*ds))
  return [F0*B-gc*A,Xi*A+Delta*E,*minors]
 mask=unit(F,p,m,[Q4,Q5,*mask_eqs(T0,B0,E0),*mask_eqs(T1,B1,E1)])
 if not mask:return False
 if e!=one:return unit(F,p,m,ns)
 # Pure band on first four and completed-pair roots.
 matrix=[[h,r*h,r*r*h,vv] for r,h,vv in zip(rs,Hh,v)]
 Delta=det(matrix)
 def cramer(vals):
  return [det([r[:i]+[q]+r[i+1:] for r,q in zip(matrix,vals)]) for i in range(4)]
 c0,c1=map(cramer,JP)
 a,b=c0[:3],c1[:3]
 comp=det([a+[0],[0]+a,b+[0],[0]+b])
 def u0(*fs):return unit(F,p,m,[*ns,*fs])
 good=[u0(T0),u0(T1),u0(Delta),u0(comp)]
 Q0=prod(R([-s,one]) for s in (zero,*rs[:4]))
 CQ=cramer([prim(Q0,r) for r in rs])
 vals=[p*T0 for p in Hh]+[-B0]
 for r,vv in remaining:
  def ev(q):return sum(w*r**i for i,w in enumerate(q[:3]))
  D=ev(c1)-r*ev(c0)
  V=Delta*(prim(Z*P,r)-r*prim(P,r))-vv*(c1[3]-r*c0[3])
  U=Delta*prim(P,r)*D-ev(c0)*V-vv*c0[3]*D
  tau=(r-e)*(Delta*prim(Q0,r)*D-ev(CQ)*V-vv*CQ[3]*D)-U
  ch=dot(h,[(s-d)*f(r) for s,f in zip(first,ff)])
  jch=dot(h,[(s-d)*prim(f,r) for s,f in zip(first,ff)])
  M=dot(h,[f(r) for f in mm])-Y*ch
  JM=dot(h,[prim(f,r) for f in mm])-Y*jch
  lhs1=U*(M*D+V)*Q0(e)*T0+tau*(Me*T0-B0)*D*Q0(r)
  rhs1=Delta*D*P(r)*Q0(e)*T0*(JM*D+Y*(r-d)*V)
  q=[lhs1-rhs1]
  mm0=-dot([c(r) for c in cards],vals)
  for k,mat in enumerate(mats):
   primvals=[-dot(row,vals) for row in mat]
   cr=cramer(primvals)
   Jm=-dot([prim(c*Z**k,r) for c in cards],vals)
   q.append(U*r**k*(mm0*D+T0*V)-P(r)*D*(Delta*Jm*D-ev(cr)*V-vv*cr[3]*D))
  good.append(u0(D))
  good.append(u0(q[0]))
 return all(good)



def roots_at(p,t):
 f=[(a+t*b)%p for a,b in zip(J7,J6+[0])] if t!=p else [a%p for a in J6]
 lc=pow(f[-1],-1,p);f=[a*lc%p for a in f]
 P=nmod_poly(f,p)
 fac=P.factor()[1]
 m=lcm(*(s.degree() for s,e in fac))
 F=fq_default_ctx(p,m,"z",fq_type="FQ_NMOD")
 R=fq_default_poly_ctx(F)
 fac=R(f).factor()[1]
 assert all(g.degree()==1 for g,e in fac)
 rs=[-g[0]/g[1] for g,e in fac]
 v=[]
 for r in rs:
  h=sum(c*r**j for j,c in enumerate(J6 if t!=p else J7))*r
  v.append(h)
 return F,m,[(r,w) for r,w in zip(rs,v) if r!=0 and w!=0]


def reps(F,p,zs,early):
 r=[w for w,v in zs]
 frob={i:next(j for j,y in enumerate(r) if x**p==y) for i,x in enumerate(r)}
 def canon(xs):
  a,t,u,d,e=xs
  if early:return (min(a,u),t,max(a,u),d,e)
  return (*sorted((a,t,u)),d,e)
 remaining=set(canon(x) for x in permutations(range(len(r)),5))
 while remaining:
  x=min(remaining);orbit={x};y=canon(tuple(frob[i] for i in x));k=0
  while y!=x:
   assert y not in orbit
   orbit.add(y);y=canon(tuple(frob[i] for i in y));k+=1
   assert k<=30
  remaining-=orbit
  yield x,len(orbit)

def main():
 (integer_jet_divider if DIRECT else symbolic_divider)()
 print("Exact second-order nearby-Lobatto divider verified.")
 P=nmod_poly(J7,19)-nmod_poly(J6,19)
 _,fac=P.factor()
 assert sorted((q.degree(),e) for q,e in fac)==[(1,1),(2,1),(4,1)]
 F,m,zs=roots_at(19,18);assert m==4 and sum(r==1 for r,_ in zs)==1
 for early in (True,False):
  n,c=0,0;last=0
  for ids,w in reps(F,19,zs,early):
   r,v=zip(*(zs[i] for i in ids))
   om=[zs[i] for i in range(7) if i not in ids]
   assert near_lobatto_role(F,19,m,r,v,early,om),(early,ids)
   last+=w*(not early and r[-1]==1);n+=w;c+=1
  assert n==(1260 if early else 420)
  assert last==(0 if early else 60)
  print(f"{'Early-dead' if early else 'All-live'}: {n} roles in {c} Frobenius orbits; {last} actual sixth-row cases.",flush=True)
if __name__=="__main__":main()
