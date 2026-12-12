from itertools import permutations,combinations
from collections import Counter
from math import prod
from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx,nmod_mat

def audit():
 prime=1609
 Fp=fmpz_mod_poly_ctx(prime);D5=Fp([-1,20,-120,300,-330,132])
 labs=sorted(int(x)for x,m in D5.roots()if m==1)
 assert labs==[256,464,805,1146,1354] and D5.degree()==5
 K=fq_default_ctx(prime,2,'j');C=fq_default_poly_ctx(K)
 X=C([K(0),K(1)])
 iv=lambda a:pow(int(a)%prime,-1,prime)
 dot=lambda a,b:sum(x*y for x,y in zip(a,b))
 cross=lambda a,b:[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]]
 base=lambda x,v:[x,x*x,x**3,v,x**4+(x-1)*v*iv(5)]
 rhs=lambda x,v:[(x*x-v)*iv(2),(x**3-v)*iv(3),(x**4+(x-2)*v)*iv(4),(1-x)*v,(x**5+v*(x*x+x-3))*iv(5)]
 FF=lambda x:x*(132*x**5-330*x**4+300*x**3-120*x*x+20*x-1)
 tally=Counter();bad=[]
 def division(a,b):
  q,r=divmod(a,b);assert r==0
  return q
 for c5,c7 in permutations(labs,2):
  t=c5*iv(2)%prime;S=2*c7*iv(c5)%prime
  if S in [0,1,2] or (3*S*S-15*S+20)%prime==0:bad.append((c5,c7,"S guard"));continue
  p0=FF(t)%prime
  if not p0:bad.append((c5,c7,"F(t) guard"));continue
  ox=[1,2,2,S,S];ov=[1,-4,0,S*S*(2-S)%prime,0]
  ow=[0,0,-4*iv(3)%prime,S*S*(S-1)*(3*S-7)*iv(3)%prime,-S**3*(3*S*S-15*S+20)*iv(12)%prime]
  Mi=nmod_mat([[base(z,v)[i]for z,v in zip(ox,ov)]for i in range(5)],prime).inv()
  fit=lambda row:[sum(row[i]*int(Mi[i,j])for i in range(5))%prime for j in range(5)]
  wc=fit([(a-1)*b for a,b in zip(ox,ov)])
  fs=[fit([a**5 for a in ox]),fit([a*a*b for a,b in zip(ox,ov)]),fit(ow)]
  A=X*X*(2-X)-4*iv(2-S)*(X-1)*(X-S)
  J=(X-1)*(X-2)*(X-S);D=(X-2)*(X-S)
  W=lambda x,v:dot(wc,rhs(x,v))
  def scalar(i,x):
   return x**6*iv(6) if i==0 else K(0)
  L=[];P2=[]
  for i,f in enumerate(fs):
   aa=(dot(f,rhs(2,0))-scalar(i,2))*iv(ow[2]);bb=(dot(f,rhs(S,0))-scalar(i,S))*iv(ow[4])
   ll=((S-X)*aa+(X-2)*bb)*iv(S-2);L.append(ll)
   p=0
   for a,v,w in zip((1,2,S),(1,-4,ov[3]),(0,0,ow[3])):
    h=(dot(f,rhs(a,v))-scalar(i,a)-w*ll(a))*iv(v)
    p+=h*prod((X-b)*iv(a-b)for b in (1,2,S)if a!=b)
   P2.append(p)
  def remaining(i,y,v):
   f=fs[i]
   return dot(f,rhs(y,v))-scalar(i,y)-W(y,v)*(L[i](y) if not isinstance(y,type(X)) else L[i])-v*(P2[i](y) if not isinstance(y,type(X)) else P2[i])
  # A repeated ninth-row clock at one of the older raw rows has a
  # unique extra tap unless all (actual, corrected) donor columns vanish.
  for h0 in (1,2,S):
   denominator=3*S*S-15*S+20
   numerator=-3*S**3+5*S*S*h0+11*S*S-20*S*h0-10*S+20*h0
   rho=K(numerator*iv(denominator)%prime)
   assert all(rho!=K(z)for z in (0,1,2,S))
   h=K(h0)
   E=[]
   for v in (K(0),K(1)):
    bv=base(rho,v);Wv=W(rho,v);wd=(rho-1)*v-dot(wc,bv)
    E.append([fv-dot(fc,bv)-wd*ell(h)for fv,fc,ell in zip((rho**5,rho*rho*v,Wv),fs,L)])
   assert E[0][0]==0 and E[1][0]==0
   b1=E[1][1]-E[0][1];b2=E[1][2]-E[0][2]
   assert E[0][1]*b2-E[0][2]*b1!=0
   tally["repeated ninth"]+=1
  for y0 in [0]+[2*z*iv(c5)%prime for z in labs if z not in [c5,c7]]:
   y=K(y0)
   M=D*(X-y)*K(p0*iv((S-1)*(1-y0)))
   # Equivalent defining scale: M(1)=F(t), since D(1)=S-1.
   assert M(1)==K(p0)
   Z=division(FF(t*X),M)
   kn=division(Z-A,X-1)
   Vy0=A(y);Jy=J(y)
   Vr=Z
   Vy_num=Vy0*D+Jy*kn
   Jval=J(y)
   DD=[division(remaining(i,X,Vr),J)for i in range(3)]
   ecorr=[]
   for i,(f,fr)in enumerate(zip(fs,[X**5,X*X*Vr,W(X,Vr)])):
    bc=base(X,Vr)
    ecorr.append(division(fr-dot(f,bc)-((X-1)*Vr-dot(wc,bc))*L[i](y),J))
   Nc=[]
   for i in range(3):
    d0=remaining(i,y,Vy0)/Jval
    d1=remaining(i,y,Vy0+Jy)/Jval-d0
    NN=division((d0*D+d1*kn)*Vr-DD[i]*Vy_num,y-X)
    Nc.append(NN)
   limits=cross(Nc,ecorr)
   if y0!=0:
    limits=[division(q,X**2)for q in limits]
    gc=limits[0].gcd(limits[1]).gcd(limits[2])
    if gc.degree()!=0 or any(q.degree()!=4 for q in limits):
     bad.append((c5,c7,y0,"nonzero fixed gcd",str(gc),[q.degree()for q in limits]))
    tally["nonzero fixed ninth"]+=1
    continue
   limits=[division(q,Vy_num)for q in limits]
   gc=limits[0].gcd(limits[1]).gcd(limits[2])
   if gc.degree()!=0 or any(q.degree()!=4 for q in limits):bad.append((c5,c7,"origin deflation",str(gc),[q.degree()for q in limits]))
   tally["origin ninth"]+=1
 assert not bad,bad
 assert dict(tally)=={"repeated ninth":60,"nonzero fixed ninth":60,"origin ninth":20}
 print("split prime 1609: all 60 repeated ninth-clock rank guards passed")
 print("60 new nonzero fixed ninth clocks and 20 numerical-origin cases: exact degree-four gcds are constant")
 print("zero marker and V7=0 force both fourth and fifth nonzero cubic reads off the roots of F")
 print("scoped singleton uniform-cubic theorem only; unrestricted real ERK12 remains 19–20")


if __name__=="__main__":
 audit()
