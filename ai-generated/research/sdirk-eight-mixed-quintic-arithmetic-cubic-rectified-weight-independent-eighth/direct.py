"""Recompute both entire degree-12 parents from direct split clock pairs and original integrated masses."""
from certify import *
def interp(xs,ys,m):
 X=NP([0,1],m);v=0*X;f=v+1
 for a,b in zip(xs,ys):v+=f*((int(b)-int(v(a)))*pow(int(f(a)),-1,m)%m);f*=X-a
 return v
def det0(A,m):
 if len(A)==1:return int(A[0][0])
 return sum((-1)**i*int(x)*det0([r[:i]+r[i+1:] for r in A[1:]],m) for i,x in enumerate(A[0]))%m
def syl(a,b,m):
 return det0([[a[2],a[1],a[0],0],[0,a[2],a[1],a[0]],[b[2],b[1],b[0],0],[0,b[2],b[1],b[0]]],m)
def direct(m,v,u,g):
 X=NP([0,1],m);iv=lambda x:pow(int(x)%m,-1,m);U=iv(g);t=(U-1)%m;c=(t-u)%m;k=(1+2*u-u*u)%m;A=(2+2*v)%m;B=(3+4*v)%m;a=(6+4*v)%m;h=(1+6*v)*iv(2)%m;ha=(A-1)*iv(2)%m;hb=(B-1-h)*iv(2)%m
 L=NP([U**4*iv(70),-2*U**3*iv(7),9*U*U*iv(7),-2*U,1],m);C=NP([-U**3*iv(20),3*U*U*iv(5),-3*U*iv(2),1],m);l=interp((A,B),[int(L(A))*iv(ha),int(L(B))*iv(hb)],m);lc=interp((A,B),[int(C(A))*iv(ha),int(C(B))*iv(hb)],m);E=(X-A)*(X-B)
 def H(i):return (A*B-(A+B+A*B)*i+(1+(A+B)*iv(2))*i*i-i**3*iv(3))*iv(-4*iv(3)+2*(A+B)-2*A*B)%m
 assert (ha,hb)==(H(A),H(B));I=lambda q,i:sum(int(v)*pow(U,j+i,m)*iv(1+j+i) for j,v in enumerate(q.coeffs()))%m
 ps=[];ms=[];rs=[]
 for s in range(2,120):
  y=(a-s)%m;p=s*y%m;heads=[A,B,s,y];ns=[*heads,c,t]
  if len(set(ns))!=6 or p in ps or not H(s)*H(y):continue
  D=lambda j:(int(L(j))-int(l(j))*H(j))*iv(E(j))%m;d=D(s)
  if not d:continue
  assert D(y)==d;w=lambda j:(int(C(j))-int(lc(j))*H(j))*iv(E(j))%m;N4=E*(X-s)*(X-y);N6=N4*(X-c)*(X-t);ss=[];tt=[];g1=[];g2=[]
  for z in range(4):
   P=interp((s,y),[z*H(j)-w(j) for j in (s,y)],m);S=P*L+d*C;T=P*l+d*(lc+z*E);assert all(S(j)==H(j)*T(j) for j in heads);J=interp(heads,[int(T(j))*int(L(j))*iv(H(j)) for j in heads],m);K,rm=divmod(T*T*L-S*J,N4);assert rm.is_zero();K*=H(s)*H(y)%m;ss.append(S);tt.append(T);g1.append((2*int(S(c))*int(T(t))-k*int(S(t))*int(T(c)))%m);g2.append(int(K(t)))
  gf,hf=[interp([0,1,2],z[:3],m) for z in (g1,g2)];assert gf(3)==g1[3] and hf(3)==g2[3];ord=syl(gf,hf,m);Mt=[]
  for j in heads:
   q,rm=divmod(N6,X-j);assert rm.is_zero();Mt.append([H(j)*I(q,k)%m for k in (2,1,0)]+[-int(tt[0](j))%m,-int((tt[1]-tt[0])(j))%m])
  A0,B0=[(-1)**j*det0([r[:j]+r[j+1:] for r in Mt],m)*iv((B-A)*(y-s))%m for j in (3,4)]
  S,T=[w[0]*A0+(w[1]-w[0])*B0 for w in (ss,tt)];mass=(2*int(S(c))*int(T(t))-k*int(S(t))*int(T(c)))%m;ps.append(p);ms.append(mass);rs.append(ord)
  if len(ps)==16:break
 assert len(ps)==16;fl=[interp(ps[:13],v[:13],m) for v in (ms,rs)];assert all(all(z(x)==v for x,v in zip(ps,vv)) for z,vv in zip(fl,(ms,rs)));return fl
def main():
 out=[]
 for m,v,u,gg in PL:
  check(m,v,u,gg);f,h=direct(m,v,u,gg);out.append((m,data(m,f,h)))
 store(out);print('directly interpolated 13 split clock products with 3 holdouts at each independent place',flush=True)
if __name__=='__main__':main()
