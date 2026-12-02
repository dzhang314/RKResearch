"""Independent full two-donor strict prefix, ordinary and marked transports with free second clocks."""
from math import prod
from pathlib import Path
import sys,types
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sdirk-nine-seven-edge-third-source-only-signed-zero-finite-pairs'))
from wide import curve,fetch,R
raw=curve.raw
ag=fetch('original_sum_quartic',R/'sdirk-nine-seven-edge-third-joint-second-clock-cover/aggregate.py')
from flint import nmod_poly as Pol
def go(p,q):
 iv=lambda v:pow(v%p,-1,p);I=7*q%p;T=(I+2)%p;t,c,nom=[i*q%p for i in(2,3,4)]
 def ev(f,h):return sum(a*pow(h,j,p)for j,a in enumerate(f))%p
 def hi(f):g=[0]+[v*iv(j+1)%p for j,v in enumerate(f)];g[0]=-ev(g,-1)%p;return g
 def n(f):g=hi(f);return [(g[j]-(f[j]if j<len(f)else 0))%p for j in range(len(g))]
 def mu(k,f):
  for _ in range(k):f=n(f)
  return ev(hi(f),T-1)*iv(T)%p
 def solve(A,B,free=1):
  R=[[v%p for v in row]+[w%p]for row,w in zip(A,B)];nc=len(A[0]);idx=[];i=0
  for j in range(nc):
   k=next((k for k in range(i,len(R))if R[k][j]),None)
   if k is None:continue
   R[i],R[k]=R[k],R[i];d=iv(R[i][j]);R[i]=[u*d%p for u in R[i]]
   for k in range(len(R)):
    if i!=k:
     a=R[k][j];R[k]=[(v-a*w)%p for v,w in zip(R[k],R[i])]
   idx.append(j);i+=1
  if any(row[-1]for row in R[i:]):return None
  out=[free]*nc
  for l,h in enumerate(idx):out[h]=(R[l][-1]-sum(R[l][j]*free for j in range(nc)if j not in idx))%p
  return out,len(idx)
 def solve0(A,B):s,r=solve(A,B);assert r==len(A[0]);return s
 P=lambda j:[0]*j+[1];lam=mu(7,[1]);L3=n(n(n([1])));L4=n(L3);u,v=sorted(h for h in range(p)if (h*h-2*h-1)%p==0);Y=lambda h:(h*h-2*h-1)*iv(2)%p
 def prefix(x,y,free):
  H=[0,u,v,x,y,c];sol=solve([[h**k%p for h in H[1:]]for k in range(5)],[mu(4,P(k))for k in range(5)],free)
  if sol is None:raise ValueError('inconsistent early moment')
  r4=[0]+sol[0];F=lam*iv(r4[-1])%p
  wx=lam*(y-t)*iv((y-x)*Y(x))%p;wy=lam*(t-x)*iv((y-x)*Y(y))%p
  w=solve0([[1,1],[u,v]],[(mu(5,P(j))-wx*pow(x,j,p)-wy*pow(y,j,p))%p for j in range(2)])
  r5=[0]+w+[wx,wy,0];assert all(sum(vv*pow(h,j,p)for vv,h in zip(r5,H))%p==mu(5,P(j))for j in range(4))
  N=[[0]*8 for _ in range(8)];N[1][0],N[2][0]=u,v
  for i in (3,4,5):
   h=H[i];bt=[]if i<5 else [wx*iv(r4[-1])%p,wy*iv(r4[-1])%p];z=sum(vv*Y(hh)for vv,hh in zip(bt,[x,y]))%p
   N[i][:3]=solve0([[1,1,1],[0,u,v],[0,u*u,v*v]],[(h-sum(bt))%p,(Y(h)-sum(vv*hh for vv,hh in zip(bt,[x,y])))%p,((z+h*Y(h))*iv(2)-sum(vv*hh*hh for vv,hh in zip(bt,[x,y])))%p])
   if bt:N[i][3:5]=bt;assert z==F and all(bt)
  return H,r4,r5,N,F
 leading=[]
 def trial(x,y,r,s,free):
  H,r4,r5,N,Fc=prefix(x,y,free);old=H[1:]+[r,s];Ma=[[pow(h,j,p)for h in old]+[0,0]for j in range(6)]+[[0]*4+[Fc*pow(c,j,p),0,0,pow(r,j,p),pow(s,j,p)]for j in range(3)]
  rhs=[mu(3,P(j))for j in range(6)]+[mu(3,[0]*j+L3)for j in range(3)];sp=solve(Ma,rhs,3)
  if sp is None:return None
  sol,rank=sp;R3=[0]+sol[:7];w1,w2=R3[6:8]
  if not w1*w2%p:return None
  for j in range(6):
   a=(r4[j]-sum(R3[i]*N[i][j]for i in range(6)))%p;v1=(((I+3*H[j])*r4[j]-r5[j])*iv(4)-sum(H[i]*R3[i]*N[i][j]for i in range(6)))%p
   N[6][j]=(s*a-v1)*iv((s-r)*w1)%p;N[7][j]=(v1-r*a)*iv((s-r)*w2)%p
  H+= [r,s];assert [sum(row)%p for row in N]==H and N[6][5]*N[7][5]%p
  g=[1]*8
  for j in range(4):
   g=[sum(v*w for v,w in zip(row,g))%p for row in N]
   if j==1:assert g[5:]==[Y(h) for h in H[5:]]
   if j==2:f3=g[1:]
  f4=g[1:];assert (sol[7]%p==w1*f3[5]%p and sol[8]%p==w2*f3[6]%p)
  basis=[[pow(h,j,p)for h in old]for j in range(4)]+[f3,[h*g%p for h,g in zip(old,f3)],f4];models=[P(j)for j in range(4)]+[L3,[0]+L3,L4]
  # An invertible literal seven-feature matrix also on fourth/early coincident shifts.
  co=solve0(list(map(list,zip(*basis))),[-h**4%p for h in old]);prof=P(4)
  for f,v in zip(models,co):
   for j,g in enumerate(f):prof[j]=(prof[j]+g*v)%p
  assert mu(3,prof)==mu(3,[0]+prof)==mu(2,prof)==0;D=mu(2,[0]+prof);YY=mu(2,[0,0]+prof)
  aa,ab,ba,bb={191:(117,162,120,67),233:(24,42,68,10)}[p]
  assert (D,YY)==((ab-aa*(x+y))%p,(bb-ba*(x+y))%p)
  Pp=lambda x:Pol([x],p)
  F,Q=raw(Pp(q),Pp(u),Pp(x),Pp(y),Pp,lambda v:Pp(iv(int(v[0]))))
  gd=curve.head(Pp(q),Pp(u),Pp(x),Pp(y),Pp,lambda t:Pp(iv(int(t[0]))))
  ar=types.FunctionType(ag.samples.__code__,dict(ag.samples.__globals__,hull=lambda *_:(None,gd)))
  Qsum=ar(Pp(q),Pp(u),Pp(y),Pp,lambda t:Pp(iv(int(t[0]))))
  def evaltensor(m,tau):
   return [[sum((int(v[0])+tau*int(w[0]))*z for (v,w),z in zip(e,(1,r*s,-r-s)))%p for e in col]for col in m]
  def mul(f,g):
   z=[0]*(len(f)+len(g)-1)
   for j,v in enumerate(f):
    for k,w in enumerate(g):z[j+k]=(z[j+k]+v*w)%p
   return z
  U=[1]
  for zt in old[:4]:U=mul(U,[-zt,1])
  Uc=ev(U,c);sc=mu(4,U)*iv(lam)%p
  # Direct actual seven-feature solves determine both tau coefficients before any place.
  g=[D*h*h-YY*h for h in old];alpha=solve0(basis,[mu(2,f)for f in models]);w0=solve0(basis,[mu(2,mul([0,-YY,D],f))for f in models]);kap=[(w-a*k)%p for w,a,k in zip(w0,alpha,g)]
  assert sum(a*h**4 for a,h in zip(alpha,old))%p==mu(2,P(4)) and all(sum(k*h**j for k,h in zip(kap,old))%p==0 for j in range(3))
  hpk=[[1]*7,old,f3];hp=[[1],[0,1],L3];a0,a1=[-sum(k*h**j*f for k,h,f in zip(kap,old,f3))%p for j in (0,1)];m1,m2=[sum(k*h**j*v for k,h,v in zip(kap,old,g))%p for j in(1,2)];q0=(mu(2,mul(L3,L3))-sum(a*f*f for a,f in zip(alpha,f3)))%p
  pol=lambda a:Pol(a,p);rr=[pol([a]+[k*(-d)**j%p for j in range(4)])for a,k,d in zip(alpha,kap,g)]
  gram=[[pol([mu(2,mul(hp[i],hp[j]))])-sum(rr[k]*hpk[i][k]*hpk[j][k]for k in range(7))for j in range(3)]for i in range(3)]
  delta=sum(gram[0][i]*(gram[1][(i+1)%3]*gram[2][(i+2)%3]-gram[1][(i+2)%3]*gram[2][(i+1)%3])for i in range(3));assert all(int(delta[i])==0 for i in range(4));zt=(-m1*m1*q0-m2*a0*a0+2*m1*a0*a1)%p;assert int(delta[4])==zt;leading.append(zt)
  for tau in (0,1,3):
   S=[tau,-YY,D];W=solve0(basis,[mu(2,mul(S,f))for f in models]);lit=[];quart=[];rs=[];agg=[]
   for j,(h,w,v,f)in enumerate(zip(old,R3[1:],W,f3)):
    l=(I-h)%p;ll=Y(l);z0=ev(S,h);V=((2*l-(l-4)*ll)*v+3*ll*z0*w)%p;A=4*l*v;B=(l-4)*v-3*z0*w;g=(f-ev(L3,h))%p;rr=[V,l*V,A*g,B*g];rs.append(rr)
    b4=2*l*z0*(r4[j+1]if j<5 else 0);l4=ev(L4,l);c4=ev(L4,h);ff=f4[j]-c4
    agg.append([V,l*V,l*l*V,2*ll*b4-l4*A,b4-l4*B,ff*A,ff*B])
    if j>=5:continue
    inc=Uc*(prod(h-old[k] for k in range(4)if k!=j)if j<4 else 1)*(h-r)*(h-s)%p
    lit.append([inc*(sc if j==4 else 1)*vv%p for vv in rr])
    b4=2*l*z0*r4[j+1];l4=ev(L4,l);c4=ev(L4,h)
    quart.append([inc*z%p for z in (V,l*V,l*l*V,2*ll*b4-l4*A,b4-l4*B,-c4*A,-c4*B)])
   lit.append([sum(h*v[j]for h,v in zip(old,rs))%p for j in range(4)])
   assert lit==evaltensor(F,tau) and quart==evaltensor(Q,tau)
   assert [sum(col)%p for col in zip(*agg)]==evaltensor([Qsum],tau)[0]
  return x,y,r,s,rank,D,YY
 # Include x=c: its companion is determined by the four-node scalar R4 consistency, not freely sampled.
 def elig_y(x):
  S=list(dict.fromkeys([u,v,x,c]));f=[1]
  for h in S:
   f=[((f[j-1]if j else 0)-h*(f[j]if j<len(f)else 0))%p for j in range(len(f)+1)]
  return mu(4,[0]+f)*iv(mu(4,f))%p
 y0=elig_y(c);ans=[]
 examples={191:[(2,3,47,1),(2,4,u,73),(2,4,2,167),(2,4,c,120),(c,y0,47,1)],233:[(2,3,47,1),(2,3,u,221),(2,3,2,186),(2,3,c,43),(c,y0,47,1)]}[p]
 for kind,(x,y,r,s) in zip(('generic','first-fourth','second-fourth','singleton-fourth','singleton-second'),examples):
  assert x!=y and r!=s and t not in (x,y) and nom not in (r,s)
  found=None
  for free in (3,7,21):
   try:found=trial(x,y,r,s,free)
   except (TypeError,ValueError):continue
   if found:break
  assert found,(p,kind);ans.append((kind,found))
 assert any(leading);print('direct two-fifth Gram determinant Laurent coefficient at order four; every lower coefficient literally zero',p,leading);print('literal aggregate whole-seven-site quartic equals original for 3 distinct products at each fixture',p)
 print('literal free two-donor × three product sections; all 24 cubic and 35 quartic row entries equal, including true second and fourth collisions:',p,q,[(k,v[:4])for k,v in ans])
if __name__=='__main__':go(191,138);go(233,35)
