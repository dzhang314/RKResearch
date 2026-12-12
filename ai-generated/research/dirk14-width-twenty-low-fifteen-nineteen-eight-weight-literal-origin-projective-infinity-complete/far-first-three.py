"""Exact first-three role census at the unique nonintegral clock."""
from flint import nmod_mat
from itertools import combinations, permutations
import sys

DIRECT=(sys.argv[1:]==["direct"])
def affine_unit(F,R,fs):
 fs=[R(f) for f in fs if f!=0]
 if not fs:return False
 if not DIRECT:
  g=R.zero()
  for f in fs:g=g.gcd(f)
  return g.degree()==0
 # Independent affine check via multiplication in a monic quotient
 # and prime-field row reduction. The infinity chart is checked apart.
 q=min(fs,key=lambda f:f.degree())
 n=q.degree()
 if n==0:return True
 q=q/q[n]
 p,m=17,4
 powers=[F.gen()**i for i in range(m)]
 X=R([0,1]);rows=[]
 for f in fs:
  h=f%q
  for _ in range(n):
   for b in powers:
    rows.append([z for j in range(n-1,-1,-1) for z in (h[j]*b).to_list()])
   h=(h*X)%q
 rr,k=nmod_mat(rows,p).rref()
 return k and not any(rr[k-1,j]!=0 for j in range((n-1)*m))

def projective_unit(F,R,laws):
 return affine_unit(F,R,laws(R.one(),R([0,1]))) and any(f!=0 for f in laws(R.zero(),R.one()))

def fifth(F,rs,v,jp,mats):
 zero,one=F(0),F(1)
 def s_pair(h,vals):
  return splitdet(rs,h+[one],[*v[:4],zero],[*vals[:4],zero]),splitdet(rs,h+[zero],v,vals)
 def scalar_row(h):
  (s,t),(u,vv)=[s_pair(h,vals) for vals in jp]
  return s*vv-u*t
 def rules(h,Xi,Ji,P0,JP0,W,Ye,fc,gc,Y,completed):
  pairs=[s_pair(h,z) for z in jp]
  (T0,B0),(T1,B1)=pairs
  Ce=(Ji*P0-Xi*JP0,Ji-W*P0-Xi*Ye,-W)
  dm=[]
  for mat in mats:
   vals=[]
   for y in (zero,one,-one):
    hh=h+[y]
    vals.append(splitdet(rs,hh,v,[-dot(q,hh) for q in mat]))
   dm.append((vals[0],(vals[1]-vals[2])*(one/F(2)),(vals[1]+vals[2])*(one/F(2))-vals[0]))
  def elm(T,B,z):return z[0]*T*T-z[1]*T*B+z[2]*B*B
  out=[T0*B1-T1*B0]
  if not completed:
   return out+[elm(T,B,z) for T,B in pairs for z in (Ce,*dm)]
  Delta=splitdet(rs[:4],h,v[:4])
  raw=[]
  for ids in combinations(range(5),4):
   vv=[]
   for y in (zero,one):
    hh=h+[y]
    vv.append(splitdet([rs[i] for i in ids],[hh[i]*(fc*rs[i]-gc) for i in ids],
                       [v[i] for i in ids],[jp[0][i] for i in ids],headcols=2))
   raw.append(vv)
  for k,mat in enumerate(mats):
   vv=[]
   for y in (zero,one):
    hh=h+[y]
    zz=[-dot(q,hh) for q in mat[:4]]+[-Y*(fc if k==0 else gc)]
    vv.append(splitdet(rs,h,[*v[:4],zero],zz,hom=(fc,gc)))
   raw.append(vv)
  for T,B in pairs:
   A,D=[elm(T,B,u) for u in dm]
   out.extend([fc*D-gc*A,Xi*A+Delta*elm(T,B,Ce),*[(b-a)*B-a*T for a,b in raw]])
  return out
 return scalar_row,rules

def early_farfirst(F,zs,dead):
 R=fq_default_poly_ctx(F);X=R([0,1]);one,zero=F(1),F(0)
 rr,w=zip(*zs)
 if dead:a,u,d,e=rr;t=zero;v=(w[0],F(J7[-1]),*w[1:]);far=1
 else:t,u,d,e=rr;a=zero;v=(F(J7[-1]),*w);far=0
 rs=(a,t,u,d,e)
 G=X*prod(R([-r,one]) for r in (a,t,u) if r!=0)
 def J(q,r):return sum(s*r**(i+1)/F(i+1) for i,s in enumerate(q.coeffs()))
 def mark(r):
  # exactly one zero cardinal root, not the far placeholder
  q=X*prod(R([-s,one]) for s in (a,t,u) if s not in (r,zero))
  q=q/q(r)
  return (q*q*R([r,-1])).derivative()
 if dead:
  ph=G;ps=X*G
  U=(X*J(ph,a)*(u-d)+J(ph,u)*(d-a))/(u-a)
  W=(X*J(ps,a)*(u-d)+J(ps,u)*(d-a))/(u-a)
  m0,m1=mark(a),mark(u)
 else:
  ell=[J(X**i*G,t) for i in range(3)]
  if ell[0]==0:return False
  ph=G*R([-ell[1],ell[0]]);ps=G*R([-ell[2],zero,ell[0]])
  U=J(ph,u);W=J(ps,u)-X*ell[0]*(u-d)/F(42)
  m0,m1=(G*G).derivative(),mark(u)
 P0=ph(d);P1=ps(d);J0=J(ph,d);J1=J(ps,d)
 N=P0*J1-P1*J0;D=P0*W-P1*U;Y=J0*W-J1*U
 R4=Y*((m0(d)+X*m1(d))*D+X*N)-(J(m0,d)+X*J(m1,d))*D*D
 q=X*prod(R([-s,one]) for s in rr)
 jp=[[J(q*X**j,r) for r in rs] for j in (0,1)]
 def c(inds,p):
  l,r=[i for i in range(5) if i not in inds]
  sg=(-1)**(sum(inds)-3)
  if far in inds:
   aa,bb=[k for k in inds if k!=far]
   w0=(-1)**(inds.index(far)+2)*(rs[bb]-rs[aa])
  else:w0=prod(rs[b]-rs[a] for a,b in combinations(inds,2))
  return sg*w0*(v[l]*p[r]-v[r]*p[l])
 B=[N*c((0,2,3),p) for p in jp]
 if dead:
  A=[D*c((0,2,4),p)+N*c((0,3,4),p)+X*N*c((2,3,4),p) for p in jp]
 else:
  A=[X*N*c((2,3,4),p) for p in jp]
 R5=A[0]*B[1]-A[1]*B[0]

 if dead:return affine_unit(F,R,[R4,R5]) and (R4[3]!=0 or R5[1]!=0)
 C=[c((0,2,3),p) for p in jp]
 AA=[c((0,2,4),p) for p in jp]
 BB=[c((0,3,4),p) for p in jp]
 CC=[c((2,3,4),p) for p in jp]
 Uc=CC[0]*C[1]-CC[1]*C[0]
 Ub=BB[0]*C[1]-BB[1]*C[0]
 Ua=AA[0]*C[1]-AA[1]*C[0]
 d0=D[0];x0=Y[0]
 if N==0 or Uc==0:return False
 Z0=-(d0*Ua+N*Ub)/(N*Uc)
 M1=-G*G+(J(G*G,t)/ell[0])*G
 Dmark=-Z0*(u-d)/F(7)-J(M1,u)
 pp=M1+Z0*m1
 proof=d0*(-N*Dmark+x0*pp(d)-d0*J(pp,d))+x0*Z0*N
 return proof!=0 and R5[1]!=0

def all_live_farfirst(F,rows):
 R=fq_default_poly_ctx(F);X=R([0,1]);zero,one=F(0),F(1)
 rr,vv=zip(*rows);t,u,d,e=rr;rs=(zero,*rr);v=(F(J7[-1]),*vv)
 def J(q,r):return sum(a*r**(j+1)/F(j+1) for j,a in enumerate(q.coeffs()))
 def card(r,ns):
  c=prod(R([-s,one]) for s in ns if s!=r)
  return c/c(r)
 w=X*R([-t,one])*R([-u,one])
 mm=[(w*w).derivative()];ff=[R.zero()];qq=[7*mm[0]]
 for r in (t,u):
  c=card(r,(zero,t,u));p=2*c.derivative()(r)
  ff.append((c*c*R([1+p*r,-p])).derivative())
  qq.append(r*ff[-1])
  mm.append((c*c*R([r,-1])).derivative())
 gg=[q-d*f for q,f in zip(qq,ff)]
 f=[q(d) for q in ff];j=[J(q,d) for q in ff]
 l=[q(d) for q in gg];it=[J(q,d) for q in gg]
 p=[q(d) for q in mm];pj=[J(q,d) for q in mm]
 Q=X*prod(R([-r,one]) for r in rr)
 jp=[[J(Q*X**i,r) for r in rs] for i in (0,1)]
 cards=[R.zero()]+[card(r,(zero,*rr)) for r in rr]
 mats=[[[J(X**k*c,r) for c in cards] for r in rs] for k in (0,1)]
 sc,rule=fifth(F,rs,v,jp,mats)
 def phys(h,H):return [zero,*h[1:],H]
 pole=cross(f,l);sing=cross(l,it)
 if all(v==0 for v in pole) or all(v==0 for v in sing):return 'cross'
 if sc(phys(pole,-dot(pole,p)))==0:return 'pole'
 sq=(dot(sing,j)-X)*(dot(sing,p)+X)-dot(sing,pj)*dot(sing,f)
 if not affine_unit(F,R,[sq,sc(phys(sing,X))]):return 'sing'
 k=next(i for i in range(3) if l[i]!=0);i,jj=[s for s in range(3) if s!=k]
 if k!=0:return 'first-piv'
 x=BP(F,{(1,0):one});y=BP(F,{(0,1):one})
 h=[None]*3;h[i]=x;h[jj]=y;h[k]=(one-l[i]*x-l[jj]*y)*(one/l[k])
 F0=dot(h,f);I=dot(h,it);H=dot(h,j)-I*F0;Y=dot(h,p)+H
 Q4=I*Y-dot(h,pj)
 Xi=dot(h,[q(e) for q in ff])-F0*dot(h,[q(e) for q in gg])
 Ji=dot(h,[J(q,e) for q in ff])-F0*dot(h,[J(q,e) for q in gg])
 M=dot(h,[q(e) for q in mm])-Y*dot(h,[q(e) for q in gg])
 JM=dot(h,[J(q,e) for q in mm])-Y*dot(h,[J(q,e) for q in gg])
 W=1-F0*(e-d)
 outs=[]
 for c in (False,True):
  es=[Q4,*rule(phys(h,H),Xi,Ji,M,JM,W,Y*(e-d),F0,d*F0+1,Y,c)]
  outs.append(unit_direct(F,es,origin_only=True) if DIRECT else unit_fibres(F,17,4,es,origin_only=True))
 return tuple(outs)

def pure_farfirst(F,zs):
 R=fq_default_poly_ctx(F);X=R([0,1]);one,zero=F(1),F(0)
 rr,w=zip(*zs);t,u,d,e=rr;rs=(zero,*rr)
 v=(F(J7[-1]),*w)
 def J(f,r):return sum(a*r**(i+1)/F(i+1) for i,a in enumerate(f.coeffs()))
 def card(r,ns):
  c=prod(R([-q,one]) for q in ns if q!=r)
  return c/c(r)
 w=X*R([-t,one])*R([-u,one])
 psi=7*(w*w).derivative()
 if psi(d)==0:return 'psi'
 A0=one/psi(d);psi=psi*A0
 I=J(psi,d)
 Psmall=(-A0*X*w*w/F(7)).derivative()
 C=I*Psmall(d)-J(Psmall,d)
 if C==0:return 'C'
 prof=[]
 for r in (t,u):
  c=card(r,(zero,t,u));l=2*c.derivative()(r)
  f=(c*c*R([1+l*r,-l])).derivative()
  p=(c*c*R([r,-1])).derivative()-r*f/F(7)
  H=J(f,d)-f(d)*I
  Xi=f-f(d)*psi
  S=-(I*(p(d)+H)-J(p,d)-d*H/F(7))/C
  pp=p+S*Psmall
  M=pp-(pp(d)+H)*psi+d*Xi/F(7)
  prof.append((H,Xi,M,A0*S))
 Q=X*prod(R([-r,one]) for r in rr)
 jp=[[J(Q*X**i,r) for r in rs] for i in (0,1)]
 cc=[X*Q]+[card(r,(zero,*rr)) for r in rr]
 mats=[[[J(X**k*c,r) for c in cc] for r in rs] for k in (0,1)]
 def headrows(h):
  return [[z,r*z,r*r*z] if i else [zero,zero,z] for i,(r,z) in enumerate(zip(rs,h))]
 def s_pair(h,vals):
  a=headrows(h);base=[q+[w,j] for q,w,j in zip(a[:4],v,vals)]
  return det(base+[[one,e,e*e,zero,zero]]),det(base+[[zero,zero,zero,v[4],vals[4]]])
 def tests(x,y,comp):
  H=x*prof[0][0]+y*prof[1][0]
  Xi=x*prof[0][1](e)+y*prof[1][1](e)
  Ji=x*J(prof[0][1],e)+y*J(prof[1][1],e)
  M=x*prof[0][2](e)+y*prof[1][2](e)
  JM=x*J(prof[0][2],e)+y*J(prof[1][2],e)
  h=[x*prof[0][3]+y*prof[1][3],x,y,H]
  Ce=(Ji*M-Xi*JM,Ji-M-Xi*(e-d)/F(7),-one)
  pairs=[s_pair(h,vals) for vals in jp]
  (T0,B0),(T1,B1)=pairs
  out=[T0*B1-T1*B0]
  D=[]
  for k,mat in enumerate(mats):
   aa=[]
   for eta in (zero,one,-one):
    hs=h+[eta]
    f=[-dot(row,hs) for row in mat]
    f[0]=-h[0]/F(8) if k else zero
    aa.append(det([z+[w,u] for z,w,u in zip(headrows(hs),v,f)]))
   D.append((aa[0],(aa[1]-aa[2])/F(2),(aa[1]+aa[2])/F(2)-aa[0]))
  def elm(T,B,co):return co[0]*T*T-co[1]*T*B+co[2]*B*B
  if not comp:return out+[elm(T,B,co) for T,B in pairs for co in (Ce,*D)]
  raw=[]
  for ids in combinations(range(5),4):
   aa=[]
   for eta in (zero,one):
    hs=h+[eta]
    aaa=[([-hs[i],-rs[i]*hs[i],v[i],jp[0][i]] if i else [zero,zero,v[i],zero]) for i in ids]
    aa.append(det(aaa))
   raw.append(aa)
  for k,mat in enumerate(mats):
   aa=[]
   for eta in (zero,one):
    hs=h+[eta]
    f=[-dot(row,hs) for row in mat]
    f[0]=-h[0]/F(8) if k else zero
    aa.append(det([p+[w,z] for p,w,z in zip(headrows(h),v,f)]+[[zero,zero,one,zero,-one/F(7) if k else zero]]))
   raw.append(aa)
  Delta=det([p+[w] for p,w in zip(headrows(h),v)])
  for T,B in pairs:
   A=elm(T,B,D[0])
   out.extend([A,Xi*A+Delta*elm(T,B,Ce),*[(b-a)*B-a*T for a,b in raw]])
  return out
 out=[]
 for c in (False,True):
  out.append(projective_unit(F,R,lambda x,y:tests(x,y,c)))
 return tuple(out)


def positions(p,rs,swap):
 frob={i:next(j for j,s in enumerate(rs) if x**p==s) for i,x in enumerate(rs)}
 def canon(t):
  a,b,c,d=t
  return (min(a,b),max(a,b),c,d) if swap else t
 rest={canon(t) for t in permutations(range(len(rs)),4)}
 while rest:
  x=min(rest);ys={x};y=canon(tuple(frob[i] for i in x))
  while y!=x:
   assert y not in ys
   ys.add(y);y=canon(tuple(frob[i] for i in y))
  rest-=ys
  yield x,len(ys)

def run():
 F,m,zs=roots_at(17,17);assert m==4
 for k in range(3):
  n,orbits=0,0
  for ids,j in positions(17,[r for r,_ in zs],k!=1):
   z=[zs[i] for i in ids]
   if k<=1:assert early_farfirst(F,z,k==0),(k,ids)
   else:
    assert all_live_farfirst(F,z)==(True,True),(k,ids,'first scale')
    assert pure_farfirst(F,z)==(True,True),(k,ids,'second scale')
   n+=j;orbits+=1
  assert n==(360 if k==1 else 180)
  print(["Dead far head","Far head live with one other head dead","All-live"][k]
        +f": {n} first-three far roles in {orbits} Frobenius orbits.",flush=True)
if __name__=="__main__":run()
