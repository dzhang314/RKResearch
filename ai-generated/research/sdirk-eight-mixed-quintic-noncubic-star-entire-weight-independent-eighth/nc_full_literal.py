"""Birationally independent evaluation: four literal predecessor reads and integrated node cardinals, over ordinary prime fields."""
from flint import nmod_poly,nmod_mpoly_ctx
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
def dg(z):return sha256(repr(sorted((k,int(a)) for k,a in z.to_dict().items())).encode()).hexdigest()
def interp(xs,ys,p):
 X=nmod_poly([0,1],p);f=1+0*X;z=0*X
 for a,b in zip(xs,ys):z+=f*((int(b)-int(z(a)))*pow(int(f(a)),-1,p)%p);f*=X-a
 return z
def det4(M,p):
 if len(M)==1:return M[0][0]
 return sum((-1)**i*z*det4([v[:i]+v[i+1:] for v in M[1:]],p) for i,z in enumerate(M[0]))%p
def res(a,b,p):
 A,B,C=(int(a[i]) for i in (2,1,0));d,e,f=(int(b[i]) for i in (2,1,0));return ((A*f-C*d)**2-(A*e-B*d)*(B*f-C*e))%p
def section(p,v,u,t,detail=True):
 X=nmod_poly([0,1],p);A=(2+2*v)%p;B=(2-2*v)%p;U=(t+1)%p;c=(t-u)%p;k=(1+2*u-u*u)%p
 if not U or len({A,B,c,t})!=4:return
 iv=lambda a:pow(int(a)%p,-1,p);i2,i3,i4,i7,i8=map(iv,[2,3,4,7,8]);L=nmod_poly([U**4*iv(70),-2*U**3*i7,9*U*U*i7,-2*U,1],p);C=nmod_poly([-U**3*iv(20),3*U*U*iv(5),-3*U*i2,1],p);H=nmod_poly([6,-18,9,-1],p)*i8;E=(X-A)*(X-B);l=interp((A,B),[int(L(j))*iv(H(j)) for j in (A,B)],p);lC=interp((A,B),[int(C(j))*iv(H(j)) for j in (A,B)],p)
 def weights(ns):
  f=1+X*0
  for j in ns:f*=X-j
  h=[f//(X-j) for j in ns];return [[int(a)*iv(q(j))%p for a in q.coeffs()] for q,j in zip(h,ns)]
 def taps(M,wt):return [sum(a*b for a,b in zip(w,M))%p for w in wt]
 def I(f,j=0):return sum(int(a)*pow(U,j+i,p)*iv(j+i+1) for i,a in enumerate(f.coeffs()))%p
 def at(s):
  y=(3*s-1)*i2%p;ns=(A,B,s,y);h0=int(H(s))
  if not h0 or len(set([*ns,t,c]))<6:return
  d=(int(L(s))-int(l(s))*h0)*iv(E(s))%p
  if not d:return
  hs=[int(H(j)) for j in ns[:3]];W3=weights(ns[:3])
  def mismatch(h):
   w=taps((y-1-2*h,y*y*i2-y-2*h,y**3*i3-y*y-4*h*i3),W3);return (sum(a*b for a,b in zip(hs,w))-(int(L(y))-int(l(y))*h)*iv(4*d))%p
  m0=mismatch(0);sl=(mismatch(1)-m0)%p
  if not sl:return
  h5=-m0*iv(sl)%p;F=4*d*sl%p;hF=h5*F%p;chs=hs+[h5]
  if not h5 or h5==int(H(y)):return
  sc=(y-s)*d*hF%p;N4=E*(X-s)*(X-y);N6=N4*(X-c)*(X-t);W4=weights(ns);pts=[j for j in range(17) if j not in ns][:5];Sr=[];Tr=[];R2=[];P6=[];G=[[],[],[]];coords=[]
  for r in range(4):
   nu=(r*(int(L(y))-int(l(y))*h5)+int(C(y))-int(lC(y))*h5)*iv(int(E(y))*h5)%p;coords.append(nu);w=(int(C(s))-h0*int(lC(s)))*iv(E(s))%p;r0=(nu*h0-w)*iv(d)%p;P=interp((s,y),(r0,r),p);S=(P*L+C)*sc;T=(P*l+lC+nu*E)*sc;assert all(S(j)==T(j)*h for j,h in zip(ns,chs))
   Sr.append(S*iv(s-y));Tr.append(T*iv(s-y));G[0].append((2*int(S(c))*int(T(t))-k*int(S(t))*int(T(c)))*iv((s-y)**2)%p)
   J=interp(ns,[int(T(j))*int(L(j))*iv(h) for j,h in zip(ns,chs)],p);K,rem=divmod(T*T*L-S*J,N4);assert rem.is_zero();K*=(y-s)*h0*hF*iv((s-y)**3*d)%p;G[1].append(int(K(t)));G[2].append(int(K(c)));R2.append(K//((X-t)*(X-c)));vals=[]
   for j in pts:
    sn,tn=int(S(j)),int(T(j));m=(int(L(j))*tn-int(l(j))*sn)*iv(4*d)%p
    V=((j-1)*tn-2*sn,(j*j*i2-j)*tn-2*sn,(j**3*i3-j*j)*tn-4*sn*i3,(j**4*i4-j**3)*tn+(2*j-2)*sn+m)
    W=taps(V,W4);vals.append(4*F*(m-sum(a*b for a,b in zip(W,chs)))*iv((s-y)*int(N4(j)))%p)
   q=interp(pts[:3],vals[:3],p);assert all(q(j)==a for j,a in zip(pts,vals));P6.append(q)
  assert all(ls[3]==ls[0]+3*(ls[1]-ls[0]) for ls in (Sr,Tr,P6));Mt=[]
  for j,h in zip(ns,chs):
   q,rr=divmod(N6,X-j);assert rr.is_zero();Mt.append([h*I(q,k)%p for k in (2,1,0)]+[-int(Tr[0](j))%p,-int((Tr[1]-Tr[0])(j))%p])
  change=F*iv((B-A)*int(E(s))*(y-s)*int(E(y))*U*U)%p
  a,b,g,mu,tau=[(-1)**k*change*det4([v[:k]+v[k+1:] for v in Mt],p)%p for k in range(5)];D8=(a*X*X+b*X+g)*N6;S,T,P=[ls[0]*mu+(ls[1]-ls[0])*tau for ls in (Sr,Tr,P6)];q,rm=divmod(D8,X-c);assert rm.is_zero()
  M0=(2*int(S(c))*int(T(t))-k*int(S(t))*int(T(c)))*iv(U**8*hF**2*d**2)%p;M1=(int(S(c))*I(q)-int(T(c))**2)*iv(U**8*hF**2*d**3*int(E(c))*(s-c)*(y-c))%p;M6=res(a*X*X+b*X+g,P,p)*iv(U**8*hF**4*d**4)%p
  gg=[interp((0,1,2),row[:3],p) for row in G];assert all(a(3)==v[3] for a,v in zip(gg,G))
  rp=[res(gg[i],gg[j],p)*iv(w)%p for i,j,w in ((0,1,hF**4*d**5*int(E(t))*(s-t)*(y-t)),(0,2,hF**4*d**5*int(E(c))*(s-c)*(y-c)),(1,2,h0*hF**5*d**5))]
  out=[M0,M1,M6,*rp]
  if not detail:return out
  ans=[]
  for j in range(8):
   h=R2[0]+j*(R2[1]-R2[0])+(j*(j-1)//2)*(R2[2]-2*R2[1]+R2[0]);f=P6[0]+j*(P6[1]-P6[0]);ans.append(res(h,f,p))
  r6=interp(list(range(7)),ans[:7],p);assert r6(7)==ans[7];gg.append(r6)
  for row,dr in zip(gg,[2,2,2,6]):out.extend(int(row[i]) for i in range(dr+1))
  sl=(coords[1]-coords[0])%p
  if not sl:return
  Dy=sl*hF%p;C0=Dy*iv(d)%p
  for j,(f,dr,cut) in enumerate(zip(gg,[2,2,2,6],[0,1,1,2])):
   vals=[int(f((k-coords[0])*iv(sl)%p))*pow(Dy,dr,p)*iv(pow(d*hF,dr,p)*pow(C0,cut,p))%p for k in range(dr+2)];q=interp(list(range(dr+1)),vals[:dr+1],p);assert q(dr+1)==vals[-1];out.extend(int(q[i]) for i in range(dr+1))
  return out
 ds=[28,24,54,34,34,37]+(([16]*3+[21]*6+[60]*7+[10]*3+[12]*6+[36]*7) if detail else []);top=max(ds)+2;ss=[];vv=[]
 for s in range(2,3*top+32):
  vv0=at(s)
  if vv0 is None:continue
  ss.append(s);vv.append(vv0)
  if len(ss)==top:break
 assert len(ss)==top;rr=[]
 for i,d in enumerate(ds):
  q=interp(ss[:d+1],[v[i] for v in vv[:d+1]],p);assert all(q(s)==v[i] for s,v in zip(ss,vv)),(p,t,i,d);rr.append(q)
 return rr
def full(p,v,u):
 ts=[];vv=[];grades=[(56,28),(48,24),(114,54),(61,34),(61,34),(60,37)];K=nmod_mpoly_ctx.get(('t','r','p'),p)
 for t in range(170):
  row=section(p,v,u,t,False)
  if row is None:continue
  ts.append(t);vv.append(row)
  if len(ts)==116:break
 assert len(ts)==116;ans=[]
 for j,(dt,ds) in enumerate(grades):
  cf={}
  for i in range(ds+1):
   q=interp(ts[:dt+1],[row[j][i] for row in vv[:dt+1]],p);assert all(q(t)==row[j][i] for t,row in zip(ts,vv));cf.update({(k,0,i):int(a) for k,a in enumerate(q.coeffs())})
  ans.append(K.from_dict(cf))
 print('all six directly reconstructed noncubic mass and clock parent digests',p,v,u,[dg(z) for z in ans],flush=True);return ans
