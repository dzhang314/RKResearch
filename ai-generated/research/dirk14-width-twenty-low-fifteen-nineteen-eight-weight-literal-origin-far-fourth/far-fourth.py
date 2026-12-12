"""Exact fourth-debut residue test for the nonintegral proper root."""
from flint import nmod_mat
from itertools import permutations, combinations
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

def early_far4(F,rs,v):
 R=fq_default_poly_ctx(F);X=R([0,1]);one,zero=F(1),F(0)
 a,t,u,e=rs
 g=X*prod(R([-r,one]) for r in (a,t,u))
 def J(q,r):return sum(s*r**(i+1)/F(i+1) for i,s in enumerate(q.coeffs()))
 L=[J(X**i*g,t) for i in range(3)]
 ell=L[0]
 if ell==0:return False,'ell'
 ph=g*R([-L[1],L[0]]);ps=g*R([-L[2],zero,L[0]])
 # h_a=1,h_u=z, with final projective infinity test.
 U=(J(ph,u)-X*J(ph,a))/(u-a)
 W=(J(ps,u)-X*J(ps,a))/(u-a)
 D=-ell*U
 N=-ell**2/F(42)
 XX=(ell*W-ps[5]*U)/F(42)
 def prec(r):
  c=prod(R([-q,one]) for q in (zero,a,t,u) if q!=r)
  c=c/c(r)
  return (c*c*R([r,-one])).derivative()
 m0,m1=prec(a),prec(u)
 M=m0[6]+X*m1[6]
 q=X*prod(R([-r,one]) for r in rs)
 jp=[[J(q*X**j,r) for r in rs] for j in (0,1)]
 # Write unit head row at R in the third head column only.
 rr=[a,t,u,zero,e]
 vv=[*v[:3],F(J7[-1]),v[3]]
 def c(inds,p):
  u1,v1=[i for i in range(5) if i not in inds]
  p=[*p[:3],zero,p[3]]
  sg=(-1)**(sum(inds)-3)
  if 3 in inds:
   aa,bb=[k for k in inds if k!=3]
   sign=(-1)**(inds.index(3)+2)
   w=sign*(rr[bb]-rr[aa])
  else:
   w=prod(rr[b]-rr[a] for a,b in combinations(inds,2))
  return sg*w*(vv[u1]*p[v1]-vv[v1]*p[u1])
 A=[c((0,2,4),p) for p in jp]
 B=[c((0,3,4),p)+X*c((2,3,4),p) for p in jp]
 C=[c((0,2,3),p) for p in jp]
 U0=A[0]*C[1]-A[1]*C[0]
 V0=B[0]*C[1]-B[1]*C[0]
 if U0==0:return False,'u0'
 G=-V0*M*XX+(U0*XX-N*V0/F(7))*X
 return affine_unit(F,R,[D,G]) and (D[1]!=0 or G[3]!=0),'proj'

def far_fourth_all(F,zs,mode):
 R=fq_default_poly_ctx(F);X=R([0,1]);one,zero=F(1),F(0)
 rr,w=zip(*zs);a,t,u,e=rr
 rs=(a,t,u,zero,e);v=(*w[:3],F(J7[-1]),w[3])
 def J(q,r):return sum(s*r**(i+1)/F(i+1) for i,s in enumerate(q.coeffs()))
 def card(r,ns):
  q=prod(R([-s,one]) for s in ns if s!=r)
  return q/q(r)
 ff=[];mm=[]
 for r in (a,t,u):
  c=card(r,(zero,a,t,u));p=2*c.derivative()(r)
  ff.append((c*c*R([1+p*r,-p])).derivative())
  mm.append((c*c*R([r,-1])).derivative())
 Q=X*prod(R([-r,one]) for r in rr)
 jp=[[J(X**j*Q,r) for r in rs] for j in range(2)]
 cc=[card(r,(zero,*rr)) if r!=0 else R.zero() for r in rs]
 mats=[[[J(c*X**j,r) for c in cc] for r in rs] for j in range(2)]
 sc,rules=fifth(F,rs,v,jp,mats)
 fl=[f[6] for f in ff]
 gl=[r*f[6] for r,f in zip(rr,ff)]
 pl=[f[6] for f in mm]
 if mode=='pole':
  pole=cross(fl,gl)
  if all(x==0 for x in pole):return False
  return sc([*pole,-dot(pole,pl)])!=0
 k=next(k for k in range(3) if fl[k]!=0)
 ii,jj=[q for q in range(3) if q!=k]
 x=BP(F,{(1,0):one});y=BP(F,{(0,1):one})
 h=[None]*3;h[ii]=x;h[jj]=y
 h[k]=(one-fl[ii]*x-fl[jj]*y)*(one/fl[k])
 G=dot(h,gl);P=dot(h,pl)
 f5=dot(h,[f[5] for f in ff]);g5=dot(h,[r*f[5] for r,f in zip(rr,ff)])
 q4=f5*P+(g5-f5*G)*(one/7)-dot(h,[m[5] for m in mm])
 Xi=dot(h,[(r*f(e)) for r,f in zip(rr,ff)])-G*dot(h,[f(e) for f in ff])
 Ji=dot(h,[(r*J(f,e)) for r,f in zip(rr,ff)])-G*dot(h,[J(f,e) for f in ff])
 M=dot(h,[m(e) for m in mm])-P*dot(h,[f(e) for f in ff])
 JM=dot(h,[J(m,e) for m in mm])-P*dot(h,[J(f,e) for f in ff])
 return tuple(unit(F,17,4,[q4,*rules(h+[zero],Xi,Ji,M,JM,e-G,P,one,G,P,c)]) for c in (False,True))

def singular_far4(F,zs):
 R=fq_default_poly_ctx(F);X=R([0,1]);one,zero=F(1),F(0)
 rr,w=zip(*zs);a,t,u,e=rr
 rs=(a,t,u,zero,e);v=(*w[:3],F(J7[-1]),w[3])
 def J(q,r):return sum(s*r**(i+1)/F(i+1) for i,s in enumerate(q.coeffs()))
 def card(r,ns):
  q=prod(R([-s,one]) for s in ns if s!=r)
  return q/q(r)
 ff=[];mm=[]
 for r in (a,t,u):
  c=card(r,(zero,a,t,u));p=2*c.derivative()(r)
  ff.append((c*c*R([1+p*r,-p])).derivative())
  mm.append((c*c*R([r,-1])).derivative())
 Q=X*prod(R([-r,one]) for r in rr)
 jp=[[J(X**j*Q,r) for r in rs] for j in range(2)]
 cc=[card(r,(zero,*rr)) if r!=0 else Q for r in rs]
 mats=[[[J(c*X**j,r) for c in cc] for r in rs] for j in range(2)]
 fl=[f[6] for f in ff];f5=[f[5] for f in ff]
 gl=[r*f[6] for r,f in zip(rr,ff)]
 pl=[f[6] for f in mm]
 def headrows(h):
  return [[z,r*z,r*r*z] if i!=3 else [zero,zero,z] for i,(r,z) in enumerate(zip(rs,h))]
 def exactdet(h,vals):
  return det([q+[w,j] for q,w,j in zip(headrows(h),v,vals)])
 def s_pair(h,vals):
  a=headrows(h);base=[q+[w,j] for q,w,j in zip(a[:4],v,vals)]
  return det(base+[[one,e,e*e,zero,zero]]),det(base+[[zero,zero,zero,v[4],vals[4]]])
 def r5(h):
  (T0,B0),(T1,B1)=[s_pair(h,z) for z in jp]
  return T0*B1-T1*B0
 check=[]
 for q in (f5,[f-g/F(7) for f,g in zip(pl,gl)],gl):
  v0=cross(fl,q)
  check.append(any(x!=0 for x in v0) and r5(v0+[zero])!=0)
 if not all(check):return tuple(check),None,None
 k=next(i for i in range(3) if any(fl[i]*gl[j]-fl[j]*gl[i]!=0 for j in range(3)))
 l=next(j for j in range(3) if fl[k]*gl[j]-fl[j]*gl[k]!=0)
 m=next(i for i in range(3) if i not in (k,l))
 denom=fl[k]*gl[l]-fl[l]*gl[k]
 # F=0, G=1.
 ftarget=-fl[m]*X;gtarget=one-gl[m]*X
 h=[None]*3;h[m]=X
 h[k]=(ftarget*gl[l]-fl[l]*gtarget)/denom
 h[l]=(fl[k]*gtarget-gl[k]*ftarget)/denom
 P=dot(h,pl);H=one/F(7)-P;hh=h+[H]
 phi=dot(h,[f(e) for f in ff]);Jphi=dot(h,[J(f,e) for f in ff])
 M=dot(h,[m(e) for m in mm])-dot(h,[r*f(e) for r,f in zip(rr,ff)])/F(7)
 JM=dot(h,[J(m,e) for m in mm])-dot(h,[r*J(f,e) for r,f in zip(rr,ff)])/F(7)
 Ce=(Jphi*M-phi*JM,Jphi-M-phi*e/F(7),-one)
 pairs=[s_pair(hh,vals) for vals in jp]
 eq=[r5(hh)]
 marks=[]
 for j,mat in enumerate(mats):
  ds=[]
  for eta in (zero,one,-one):
   hs=hh+[eta]
   fs=[-dot(row,hs) for row in mat]
   fs[3]=-H/F(8) if j else zero
   ds.append(exactdet(hs,fs))
  marks.append((ds[0],(ds[1]-ds[2])/F(2),(ds[1]+ds[2])/F(2)-ds[0]))
 def elim(T,B,q):return q[0]*T*T-q[1]*T*B+q[2]*B*B
 no=[*eq,*[elim(T,B,C) for T,B in pairs for C in (Ce,*marks)]]
 q0=affine_unit(F,R,no)
 raw=[]
 for ids in combinations(range(5),4):
  ds=[]
  for eta in (zero,one):
   hs=hh+[eta]
   ds.append(det([([-hs[i],-rs[i]*hs[i],v[i],jp[0][i]] if i!=3
                   else [zero,zero,v[i],zero]) for i in ids]))
  raw.append(ds)
 for j,mat in enumerate(mats):
  ds=[]
  for eta in (zero,one):
   hs=hh+[eta]
   fs=[-dot(row,hs) for row in mat]
   fs[3]=-H/F(8) if j else zero
   prim=[q+[w,b] for q,w,b in zip(headrows(hh),v,fs)]
   ds.append(det(prim+[[zero,zero,one,zero,-one/F(7) if j else zero]]))
  raw.append(ds)
 Delta=det([z+[w] for z,w in zip(headrows(hh),v[:4])])
 co=[*eq]
 for T,B in pairs:
  A=elim(T,B,marks[0])
  co.extend([A,phi*A+Delta*elim(T,B,Ce),*[(b-a)*B-a*T for a,b in raw]])
 q1=affine_unit(F,R,co)
 return tuple(check),q0,q1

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
   data=[zs[i] for i in ids]
   if early:
    rs,v=zip(*data)
    ok,reason=early_far4(F,rs,v)
    assert ok,(ids,reason)
   else:
    assert far_fourth_all(F,data,'pole'),ids
    assert all(far_fourth_all(F,data,'reg')),ids
    lines,no,mask=singular_far4(F,data)
    assert all(lines) and no and mask,(ids,lines,no,mask)
   n+=mult;reps+=1
  assert n==(180 if early else 60)
  print(('Early-dead' if early else 'All-live')+f": {n} far-fourth roles in {reps} Frobenius orbits.",flush=True)
if __name__=="__main__":main()
