"""Literal weighted four-predecessor comparison, not the compact fifth or sixth geometry."""
from flint import nmod_poly,nmod_mpoly_ctx
from itertools import combinations
from hashlib import sha256
def dg(q):return sha256(repr(sorted((k,int(a)) for k,a in q.to_dict().items())).encode()).hexdigest()
def interp(xs,ys,p):
 X=nmod_poly([0,1],p);r=0*X;f=1+r
 for x,y in zip(xs,ys):r+=f*((int(y)-int(r(x)))*pow(int(f(x)),-1,p)%p);f*=X-x
 return r
def res2(v,w,p):
 a,b,c=[int(v[j]) for j in (2,1,0)];d,e,f=[int(w[j]) for j in (2,1,0)];return ((a*f-c*d)**2-(a*e-b*d)*(b*f-c*e))%p
def solve(p,v0,u,t,extra=False):
 X=nmod_poly([0,1],p);A=(2+2*v0)%p;B=(2-2*v0)%p;U=(t+1)%p;c=(t-u)%p;k=(1+2*u-u*u)%p
 if not U or len({A,B,c,t})<4:return
 iv=lambda a:pow(int(a)%p,-1,p);I=[iv(i) for i in (2,3,4,7,8,20,70)];L=nmod_poly([U**4*I[6],-2*U**3*I[3],9*U*U*I[3],-2*U,1],p);C=nmod_poly([-U**3*I[5],3*U*U*iv(5),-3*U*I[0],1],p);H=nmod_poly([6,-18,9,-1],p)*I[4];E=(X-A)*(X-B);l=interp((A,B),[int(L(i))*iv(H(i)) for i in (A,B)],p);lc=interp((A,B),[int(C(i))*iv(H(i)) for i in (A,B)],p)
 def taps(M,ns):
  P=X*0+1
  for j in ns:P*=X-j
  ans=[]
  for j in ns:
   Pj,rem=divmod(P,X-j);assert rem.is_zero();ans.append(sum(int(a)*m for a,m in zip(Pj.coeffs(),M))*iv(Pj(j))%p)
  assert all(sum(z*pow(j,k,p) for z,j in zip(ans,ns))%p==m%p for k,m in enumerate(M));return ans
 def at(s):
  y=(3*s-1)*I[0]%p;pegs=(A,B,s,y);h0=int(H(s));d=(int(L(s))-int(l(s))*h0)*iv(E(s))%p if s not in (A,B) else 0
  if not d or not h0 or len(set([*pegs,t,c]))<6:return
  hs=[int(H(i)) for i in pegs[:3]]
  def residual(z):
   mu=taps((y-1-2*z,y*y*I[0]-y-2*z,y**3*I[1]-y*y-4*z*I[1]),pegs[:3]);mat=sum(a*b for a,b in zip(mu,hs));return (mat-(int(L(y))-int(l(y))*z)*iv(4*d))%p
  r0=residual(0);slope=(residual(1)-r0)%p
  if not slope:return
  h5=-r0*iv(slope)%p
  if not h5 or h5==int(H(y)):return
  Ef=4*d*slope%p;hF=h5*Ef%p;h=hs+[h5];Hq=interp(pegs,h,p);N4=E*(X-s)*(X-y);tilt=(int(Hq[3])+I[4])%p;V=Ef*tilt%p;Q0=Ef*(int(L(y))-int(l(y))*h5)*iv(int(E(y))*d)%p;Q1=8*Ef*int(Hq[3])%p;G0=[];G1=[];G2=[];K2=[];K6=[]
  for z in range(4):
   zz=(z*(int(L(y))-int(l(y))*h5)+int(C(y))-int(lc(y))*h5)*iv(int(E(y))*h5)%p;w=(int(C(s))-h0*int(lc(s)))*iv(E(s))%p;ps=(zz*h0-w)*iv(d)%p;coef=interp((s,y),(ps,z),p);sc=(y-s)*d*hF%p;S=(coef*L+C)*sc;T=(coef*l+lc+E*zz)*sc;assert all(S(j)==T(j)*h[e] for e,j in enumerate(pegs))
   G0.append((2*int(S(c))*int(T(t))-k*int(S(t))*int(T(c)))*iv((s-y)**2)%p);J=interp(pegs,[int(T(j))*int(L(j))*iv(h[e]) for e,j in enumerate(pegs)],p);rr,rem=divmod(T*T*L-S*J,N4);assert rem.is_zero();rr*=(y-s)*h0*hF*iv((s-y)**3*d)%p;G1.append(int(rr(t)));G2.append(int(rr(c)))
   if not extra:continue
   K2.append(rr//((X-c)*(X-t)));nodes=[j for j in range(12) if j not in pegs][:5];ar=[]
   for i in nodes:
    a,b=int(S(i)),int(T(i));ma=(int(L(i))*b-int(l(i))*a)*iv(4*d)%p;M=( (i-1)*b-2*a,(i*i*I[0]-i)*b-2*a,(i**3*I[1]-i*i)*b-4*a*I[1],(i**4*I[2]-i**3)*b+(2*i-2)*a+ma )
    A4=taps(M,pegs);ar.append(4*Ef*(ma-sum(ak*hv for ak,hv in zip(A4,h)))*iv((s-y)*int(N4(i)))%p)
   pp=interp(nodes[:3],ar[:3],p);assert all(pp(t)==y for t,y in zip(nodes,ar));K6.append(pp)
  gs=[interp((0,1,2),a[:3],p) for a in (G0,G1,G2)];assert all(a(3)==v[3] for a,v in zip(gs,(G0,G1,G2)))
  if not extra:
   vals=[res2(gs[i],gs[j],p)*iv(n)%p for i,j,n in ((0,1,hF**4*d**5*int(E(t))*(s-t)*(y-t)),(0,2,hF**4*d**5*int(E(c))*(s-c)*(y-c)),(1,2,h0*hF**5*d**5))]
   return [Q0,Q1,*vals]
  WW=[]
  for j in range(8):
   a=K2[0]+j*(K2[1]-K2[0])+j*(j-1)//2*(K2[2]-2*K2[1]+K2[0]);b=K6[0]+j*(K6[1]-K6[0]);WW.append(res2(a,b,p))
  w=interp(list(range(7)),WW[:7],p);assert w(7)==WW[7];return [int(z[j]) for z in gs for j in range(3)]+[int(w[j]) for j in range(7)]
 # Correct choose(j,2) on integers before polynomial multiplication.
 degs=([16]*3+[21]*6+[60]*7) if extra else [3,3,34,34,37];size=max(degs)+2;xs=[];vs=[]
 for s in range(2,4*size+20):
  v=at(s)
  if v is None:continue
  xs.append(s);vs.append(v)
  if len(xs)==size:break
 assert len(xs)==size;out=[]
 for j,d in enumerate(degs):
  q=interp(xs[:d+1],[a[j] for a in vs[:d+1]],p);assert all(q(s)==a[j] for s,a in zip(xs,vs));out.append(q)
 return out
def full(m,v,u):
 C=nmod_mpoly_ctx.get(('t','r','p'),m);ts=[];vs=[]
 for t in range(82):
  z=solve(m,v,u,t)
  if z is None:continue
  ts.append(t);vs.append(z)
  if len(ts)==63:break
 out=[]
 for j,(dd,ds) in enumerate(((4,3),(4,3),(61,34),(61,34),(60,37))):
  di={}
  for i in range(ds+1):
   z=interp(ts[:dd+1],[q[j][i] for q in vs[:dd+1]],m);assert all(z(t)==a[j][i] for t,a in zip(ts,vs));di.update({(k,0,i):int(h) for k,h in enumerate(z.coeffs())})
  out.append(C.from_dict(di))
 print('direct full two-cut and three true ratio-parent digests',m,v,u,[dg(f) for f in out],flush=True);return out
