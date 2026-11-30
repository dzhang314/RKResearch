"""Literal four-node interpolation, integrated cardinals and true sixth tap response.
No characteristic-zero head algebra, symbolic matrix, nodal adjugate or minors imported here.
"""
from flint import nmod_poly,nmod_mpoly_ctx
from itertools import combinations
from hashlib import sha256
def digest(z):return sha256(repr(sorted((k,int(a)) for k,a in z.to_dict().items())).encode()).hexdigest()
def interp(xs,ys,m):
 X=nmod_poly([0,1],m);p=X*0;g=p+1
 for x,y in zip(xs,ys):p+=g*((int(y)-int(p(x)))*pow(int(g(x)),-1,m)%m);g*=X-x
 return p
def cdet(A,m):
 if len(A)==1:return A[0][0]
 return sum((-1)**i*A[0][i]*cdet([r[:i]+r[i+1:] for r in A[1:]],m) for i in range(len(A)))%m
def res2(a,b,c,d,e,f,m):return ((a*f-c*d)**2-(a*e-b*d)*(b*f-c*e))%m
def pres(a,b,m):
 n,k=len(a)-1,len(b)-1;M=[[0]*j+a+[0]*(k-1-j) for j in range(k)]+[[0]*j+b+[0]*(n-1-j) for j in range(n)];det=1
 for i in range(n+k):
  j=next((s for s in range(i,n+k) if M[s][i]%m),None)
  if j is None:return 0
  if i!=j:M[i],M[j]=M[j],M[i];det=-det
  a=M[i][i]%m;det=det*a%m;iv=pow(a,-1,m)
  for j in range(i+1,n+k):
   q=M[j][i]*iv%m
   if q:
    for r in range(i,n+k):M[j][r]=(M[j][r]-q*M[i][r])%m
 return det
def build(m,v,u,t,extra=False):
 X=nmod_poly([0,1],m);iv=lambda a:pow(int(a)%m,-1,m);c=(t-u)%m;U=(t+1)%m;k=(1+2*u-u*u)%m;a=(2+2*v)%m;b=(2-2*v)%m;E=(X-a)*(X-b);H=nmod_poly([6,-18,9,-1],m)*iv(8);L=nmod_poly([U**4*iv(70),-2*U**3*iv(7),9*U*U*iv(7),-2*U,1],m);C=nmod_poly([-U**3*iv(20),3*U*U*iv(5),-3*U*iv(2),1],m)
 if len({a,b,t,c})<4 or not U:return
 la=interp([a,b],[int(L(i))*iv(H(i)) for i in (a,b)],m);lc=interp([a,b],[int(C(i))*iv(H(i)) for i in (a,b)],m)
 # Three test stages fix the physical quadratic D independently of the symbolic quotient.
 ns=[j for j in range(8) if j not in (a,b)][:4];dv=lambda i:(int(L(i))-int(la(i))*int(H(i)))*iv(E(i))%m;D=interp(ns[:3],[dv(i) for i in ns[:3]],m);assert all(int(D(i))==dv(i) for i in ns)
 if D.degree()!=2:return
 d2=int(D[2]);su=-int(D[1])*iv(d2)%m
 def moment(f,n=0):return sum(int(g)*pow(U,i+n,m)*iv(1+i+n) for i,g in enumerate(f.coeffs()))%m
 def at_s(s,y,p):
  nd=[a,b,s,y];P4=E*(X-s)*(X-y);d=iv(1)*int(D(s));Hn=int(H(s))*int(H(y))%m;SC=d*d2*d2%m;Slist=[];Tlist=[];V6=[];missing=[];gr=[];rt=[];rc=[];qhs=(X-s)*(X-y)*d2
  if not d or not Hn or len(set([*nd,t,c]))<6:return
  assert D(s)==D(y)
  w=lambda i:(int(C(i))-int(lc(i))*int(H(i)))*iv(E(i))%m;N6=P4*(X-t)*(X-c)*d2
  for zz in (0,1,2,3):
   P=interp((s,y),[(zz*int(H(i))-w(i))*iv(d) for i in (s,y)],m);S=(P*L+C)*SC;T=(P*la+lc+zz*E)*SC;Slist.append(S);Tlist.append(T);assert all(S(i)==T(i)*H(i) for i in nd)
   J=interp(nd,[int(T(i))*int(L(i))*iv(H(i))%m for i in nd],m);qq,rem=divmod((T*T*L-S*J),P4);assert rem.is_zero();Q4=qq*(Hn*iv(d)%m);missing.append(Q4//((X-t)*(X-c)));gr.append((2*int(S(c))*int(T(t))-k*int(S(t))*int(T(c)))%m);rt.append(int(Q4(t)));rc.append(int(Q4(c)))
   pts=[i for i in range(18) if i not in nd][:5];arr=[]
   for i in pts:
    sv,tv=int(S(i)),int(T(i));ma=(int(L(i))*tv-int(la(i))*sv)*iv(4*d)%m
    m0=(i-1)*tv-2*sv;m1=(i*i*iv(2)-i)*tv-2*sv;m2=(i**3*iv(3)-i*i)*tv-4*sv*iv(3);m3=(i**4*iv(4)-i**3)*tv+(2*i-2)*sv+ma
    arr.append(4*(8*ma+m3-9*m2+18*m1-6*m0)*iv(int(P4(i))*d2)%m)
   P6=interp(pts[:3],arr[:3],m);assert all(int(P6(i))==z for i,z in zip(pts,arr));V6.append(P6)
  assert Slist[3]==Slist[0]+3*(Slist[1]-Slist[0]) and Tlist[3]==Tlist[0]+3*(Tlist[1]-Tlist[0]) and V6[3]==V6[0]+3*(V6[1]-V6[0])
  M=[]
  for i in nd:
   e,rem=divmod(N6,X-i);assert rem.is_zero();M.append([int(H(i))*moment(e,j)%m for j in (2,1,0)]+[-int(Tlist[0](i))%m,-int((Tlist[1]-Tlist[0])(i))%m])
  shell=pow(d2,2,m)*int(E(s))*int(E(y))%m;sc=d2*iv((b-a)*(y-s)*U*U*shell)%m
  cs=[(((-1)**i)*sc*cdet([r[:i]+r[i+1:] for r in M],m))%m for i in range(5)];m0,m1,m2,mu,tau=cs;As=Slist[0]*mu+(Slist[1]-Slist[0])*tau;At=Tlist[0]*mu+(Tlist[1]-Tlist[0])*tau;n6=V6[0]*mu+(V6[1]-V6[0])*tau;D8=N6*(X*X*m0+X*m1+m2);gms=(2*int(As(c))*int(At(t))-k*int(As(t))*int(At(c)))%m
  cA=qhs(c);Mcs=[]
  for i in (c,t):
   x,rm=divmod(D8,X-i);assert rm.is_zero();Mcs.append((int(As(i))*moment(x)-int(At(i))**2)*iv(pow(U,8,m)*pow(d2,4,m)*d*int(qhs(i))*int(E(i)))%m)
  R6=res2(m0,m1,m2,int(n6[2]),int(n6[1]),int(n6[0]),m)*iv(pow(U,8,m)*pow(d2,8,m))%m
  rr=[]
  for V in (gr,rt,rc):
   z=interp((0,1,2),V[:3],m);assert int(z(3))==V[3];rr.append([int(z[j]) for j in (2,1,0)])
  rp=[res2(*rr[i],*rr[j],m)*iv(dd)%m for i,j,dd in ((0,1,d2**4*d*int(E(t))*int(qhs(t))),(0,2,d2**4*d*int(E(c))*int(qhs(c))),(1,2,d2**2*d*pow(d2,3,m)*Hn))]
  if extra:
   m0,m1,m2=missing[:3];WW=[]
   for j in range(8):
    h=m0+(m1-m0)*j+(m2-2*m1+m0)*(j*(j-1)//2);g=V6[0]+j*(V6[1]-V6[0]);WW.append(res2(*(int(h[k]) for k in (2,1,0)),*(int(g[k]) for k in (2,1,0)),m))
   Wz=interp(list(range(7)),WW[:7],m);assert int(Wz(7))==WW[7];RZ=pres(rr[0],list(reversed([int(Wz[i]) for i in range(7)])),m)
   return [RZ,*[x for row in rr for x in reversed(row)],*[int(Wz[i]) for i in range(7)]]
  return [gms*iv(pow(U,8,m)*pow(d2,4,m))%m,Mcs[0],R6,*rp]
 pp=[];vals=[]
 for s in range(90):
  y=(su-s)%m;p=s*y%m
  if s==y or p in pp or s in (a,b,c,t) or y in (a,b,c,t):continue
  z=at_s(s,y,p)
  if z is not None:pp.append(p);vals.append(z)
  if len(pp)==(26 if extra else 14):break
 assert len(pp)==(26 if extra else 14);out=[]
 for j,dp in enumerate(([24]+[2]*3+[3]*6+[6]*7) if extra else (8,6,12,8,8,8)):
  q=interp(pp[:dp+1],[v[j] for v in vals[:dp+1]],m);assert all(q(x)==v[j] for x,v in zip(pp,vals));out.append(q)
 return out
def full(m,v,u):
 C=nmod_mpoly_ctx.get(('t','r','p'),m);st=[];vv=[]
 for t in range(200):
  z=build(m,v,u,t)
  if z is not None:st.append(t);vv.append(z)
  if len(st)==124:break
 assert len(st)==124;out=[]
 for i,(dt,dp) in enumerate(((72,8),(60,6),(122,12),(81,8),(81,8),(76,8))):
  cf={}
  for j in range(dp+1):
   y=[v[i][j] for v in vv];q=interp(st[:dt+1],y[:dt+1],m);assert all(q(t)==z for t,z in zip(st,y));cf.update({(k,0,j):int(h) for k,h in enumerate(q.coeffs())})
  out.append(C.from_dict(cf))
 print('direct literal full-array digests',m,v,u,[digest(f) for f in out],flush=True);return out
