"""Exact projective profiles when one proper role reduces to the origin."""
from itertools import combinations
from math import prod
from flint import nmod_mat

FIFTH_DIRECT=("--direct" in sys.argv or "direct" in sys.argv)

def affine_unit(F,R,fs):
 fs=[R(f) for f in fs if f!=0]
 if not fs:return False
 if not FIFTH_DIRECT:
  g=R.zero()
  for f in fs:g=g.gcd(f)
  return g.degree()==0
 # Independent affine check via multiplication in a monic quotient
 # and prime-field row reduction. The infinity chart is checked apart.
 q=min(fs,key=lambda f:f.degree())
 n=q.degree()
 if n==0:return True
 q=q/q[n]
 p,m=17,6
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

def small_bank(F,rs,v):
 R=fq_default_poly_ctx(F);X=R([0,1]);zero,one=F(0),F(1)
 def J(f,r):return sum(a*r**(j+1)/F(j+1) for j,a in enumerate(f.coeffs()))
 def card(r,ns):
  p=prod(R([-q,one]) for q in ns if q!=r)
  return p/p(r)
 P=X*prod(R([-r,one]) for r in rs)
 jp=[[J(f,r) for r in rs] for f in (P,X*P)]
 present=[r for r in rs if r!=0]
 tiny=X*prod(R([-r,one]) for r in present)/prod(-r for r in present)
 cards=[tiny if r==0 else card(r,(zero,*rs)) for r in rs]
 mats=[[[J(c if k==0 else X*c,r) for c in cards] for r in rs] for k in range(2)]
 return R,J,card,jp,mats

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

def basis(F,first,card,R):
 zero=F(0);fs=[];ms=[]
 for r in first:
  if r==0:
   oth=[a for a in first if a!=0]
   X=R([0,1])
   w=X*prod(R([-a,F(1)]) for a in oth)/prod(-a for a in oth)
   fs.append((-2*X*w*w).derivative())
   ms.append(R.zero())
  else:
   q=card(r,(zero,*first));l=2*q.derivative()(r)
   fs.append((q*q*R([1+l*r,-l])).derivative())
   ms.append((q*q*R([r,-1])).derivative())
 return fs,ms

def early_zero(F,rs,v):
 R=fq_default_poly_ctx(F);X=R([0,1]);z=X
 zero,one=F(0),F(1)
 def J(f,r):return sum(a*r**(j+1)/F(j+1) for j,a in enumerate(f.coeffs()))
 a,t,u,d,e=rs
 if u==0:
  rs=(u,t,a,d,e);v=(v[2],v[1],v[0],v[3],v[4]);a,t,u,d,e=rs
 P=prod(R([-r,one]) for r in (zero,*rs))
 jp=[[J(f,r) for r in rs] for f in (P,X*P)]
 slot=next(i for i,r in enumerate(rs) if r==0)
 G=prod(R([-r,one]) for r in (zero,a,t,u))
 if slot==1:ph=G*X;ps=G*X*X
 else:
  L=[J(G*X**k,t) for k in range(3)]
  ph=G*R([-L[1],L[0]])
  ps=G*R([-L[2],zero,L[0]])
 def mprim(r,small=False):
  factors=[zero,t,u] if r==a else [zero,a,t]
  card=prod(R([-g,one]) for g in factors)
  den=prod(r-g for g in factors if g!=0 or not small)
  return (card*card*R([r,-one]))/(den*den)
 mA,mU=mprim(a,slot==0),mprim(u)
 p0=mA.derivative()+z*mU.derivative()
 mark=p0(d)
 Jmark=mA(d)+z*mU(d)
 def coeff(ids,vals):
  l,r=[i for i in range(5) if i not in ids]
  return (-1)**(sum(ids)-3)*prod(rs[j]-rs[i] for i,j in combinations(ids,2))*(v[l]*vals[r]-v[r]*vals[l])
 ca=[coeff((0,2,4),Jp) for Jp in jp]
 cb=[coeff((0,3,4),Jp) for Jp in jp]
 cc=[coeff((2,3,4),Jp) for Jp in jp]
 ce=[coeff((0,2,3),Jp) for Jp in jp]
 pole=None
 if slot==0:
  V=J(ps,u)*d/u; U=J(ph,u)*d/u
 else:
  U=(z*J(ph,a)*(u-d)+J(ph,u)*(d-a))/(u-a)
  V=(z*J(ps,a)*(u-d)+J(ps,u)*(d-a))/(u-a)
 if slot==3:
  s0,s1=ph[1],ph[2]
  t0,t1=ps[1],ps[2]
  Nd=(s1*t0-t1*s0)/F(6)
  D=s0*V-t0*U
  Xd=(t1*U-s1*V)/F(6)
  U0=ca[0]*ce[1]-ca[1]*ce[0]
  V0=(cb[0]+z*cc[0])*ce[1]-(cb[1]+z*cc[1])*ce[0]
  g=Xd*(U0*z-V0*p0[1])
  if Nd==0 or U0==0:return (False,slot)
  return (affine_unit(F,R,[D,g]) and (D[1]!=0 or g[3]!=0),slot)
 F0,H0,j0,j1=ph(d),ps(d),J(ph,d),J(ps,d)
 N=F0*j1-H0*j0
 D=F0*V-H0*U
 XX=j0*V-j1*U
 ER=XX*(mark*D+z*N)-Jmark*D*D
 if slot==0:
  E5=R((cc[0]*ce[1]-cc[1]*ce[0])*N*N)*z
 else:
  ts=[c*D+(b+c1*z)*N for c,b,c1 in zip(ca,cb,cc)]
  E5=N*(ts[0]*ce[1]-ts[1]*ce[0])
 return (affine_unit(F,R,[ER,E5]) and (ER[3]!=0 or E5[1]!=0),slot)


def all_live_small(F,rs,v):
 R,J,card,jp,mats=small_bank(F,rs,v)
 scalar,rules=fifth(F,rs,v,jp,mats)
 zero,one=F(0),F(1);z=R([0,1])
 a,t,u,d,e=rs;first=(a,t,u)
 small0=a==0;small4=d==0;small5=e==0
 ff,mm=basis(F,first,card,R)
 if small4:
  f=[r.derivative()(zero) for r in ff]
  j=[-r.derivative().derivative()(zero)/F(12) for r in ff]
  p=[r.derivative()(zero) for r in mm]
  jp0=[-r.derivative().derivative()(zero)/F(12) for r in mm]
 else:
  f=[r(d) for r in ff];j=[J(r,d) for r in ff]
  p=[r(d) for r in mm];jp0=[J(r,d) for r in mm]
 l=[(r-d)*q for r,q in zip(first,f)]
 it=[(r-d)*q for r,q in zip(first,j)]
 pole,sing=cross(f,l),cross(l,it)
 if all(w==0 for w in pole) or all(w==0 for w in sing):return False
 def phys(h,H):
  return [zero,*h[1:],H] if small0 else [*h,H]
 if scalar(phys(pole,-dot(pole,p)))==0:return False
 if small4:
  if scalar(phys(sing,zero))==0:return False
 else:
  sg=(dot(sing,j)-z)*(dot(sing,p)+z)-dot(sing,jp0)*dot(sing,f)
  if not affine_unit(F,R,[sg,scalar(phys(sing,z))]):return False
 k=next(k for k in range(3) if l[k]!=0)
 i,jj=[q for q in range(3) if q!=k]
 def head(x,y,target):
  h=[None]*3;h[i]=x;h[jj]=y
  h[k]=(target-l[i]*x-l[jj]*y)*(one/l[k])
  return h
 if small4:
  def lost(x,y,comp):
   h=head(x,y,zero);H=-dot(h,p)
   Xi=dot(h,[r*f(e) for r,f in zip(first,ff)])
   Ji=dot(h,[r*J(f,e) for r,f in zip(first,ff)])
   M=dot(h,[f(e) for f in mm]);JM=dot(h,[J(f,e) for f in mm])
   return rules(phys(h,H),Xi,Ji,M,JM,e,zero,one,zero,zero,comp)
  if not all(projective_unit(F,R,lambda x,y:lost(x,y,c)) for c in (False,True)):return False
 x=BP(F,{(1,0):one});y=BP(F,{(0,1):one})
 h=head(x,y,one)
 F0=dot(h,f);I=dot(h,it)
 H=zero if small4 else dot(h,j)-I*F0
 Y=dot(h,p)+H
 Q4=I*Y-dot(h,jp0)
 at_e=(lambda f:f.derivative()(e)) if small5 else (lambda f:f(e))
 j_e=(lambda f:zero) if small5 else (lambda f:J(f,e))
 chi=dot(h,[(r-d)*at_e(f) for r,f in zip(first,ff)])
 jchi=dot(h,[(r-d)*j_e(f) for r,f in zip(first,ff)])
 Xi=dot(h,[at_e(f) for f in ff])-F0*chi
 Ji=dot(h,[j_e(f) for f in ff])-F0*jchi
 M=dot(h,[at_e(f) for f in mm])-Y*chi
 JM=dot(h,[j_e(f) for f in mm])-Y*jchi
 W=1-F0*(e-d)
 for c in (False,True):
  test=[Q4,*rules(phys(h,H),Xi,Ji,M,JM,W,Y*(e-d),F0,d*F0+1,Y,c)]
  if small0 and k!=0:return False
  good=unit_direct(F,test,origin_only=small0) if FIFTH_DIRECT else unit_fibres(F,17,6,test,origin_only=small0)
  if not good:return False
 return (not small0) or pure_first(F,rs,v)

def pure_first(F,rs,v):
 R,J,card,jp,mats=small_bank(F,rs,v)
 _,rules=fifth(F,rs,v,jp,mats)
 X=R([0,1]);a,t,u,d,e=rs;zero,one=F(0),F(1)
 c=X*prod(R([-r,one]) for r in (t,u))/(t*u)
 phi=(-2*X*c*c).derivative()
 if phi(d)==0:return False
 A0=-one/(d*phi(d));phi=A0*phi
 chi=-d*phi;F0=phi(d);I0=J(chi,d)
 Psmall=(-A0*c*c/F(2)).derivative()
 coef=I0*Psmall(d)-J(Psmall,d)
 if coef==0:return False
 ff,mm=basis(F,(a,t,u),card,R)
 def profile(r,f,m):
  G=r*f
  H=G(d)*J(phi,d)-F0*J(G,d)
  S=-(I0*(m(d)+H)-J(m,d))/coef
  Q=m+S*Psmall
  return H,G(d)*phi-F0*G,Q-(Q(d)+H)*chi,A0*S
 b,c=[profile(r,f,m) for r,f,m in zip((t,u),ff[1:],mm[1:])]
 def tests(x,y,comp):
  h=[x*b[3]+y*c[3],x,y,x*b[0]+y*c[0]]
  Xi=x*b[1](e)+y*c[1](e);Ji=x*J(b[1],e)+y*J(c[1],e)
  M=x*b[2](e)+y*c[2](e);JM=x*J(b[2],e)+y*J(c[2],e)
  return rules(h,Xi,Ji,M,JM,e/d,zero,one,zero,zero,comp)
 return all(projective_unit(F,R,lambda x,y:tests(x,y,comp)) for comp in (False,True))

def run_near_zero():
 F,m,zs=roots_at(17,6);assert m==6
 zs=[(F(0),F(7)),*zs]
 for early in (True,False):
  counts=[0]*5;orbits=[0]*5
  for ids,k in reps(F,17,zs,early):
   if 0 not in ids:continue
   rs,v=zip(*(zs[i] for i in ids))
   if early:ok,place=early_zero(F,rs,v)
   else:place=ids.index(0);ok=all_live_small(F,rs,v)
   counts[place]+=k;orbits[place]+=1
   assert ok,(early,ids,place)
  assert counts==([360,180,0,180,180] if early else [180,0,0,60,60])
  print(('Early-dead' if early else 'All-live')+f": {sum(counts)} near-origin roles, {sum(orbits)} Frobenius orbits; per-position {counts}.")
if __name__=="__main__":run_near_zero()
