"""Literal fifth tap responses, four-node cofactor interpolation and integrated mass minors at test heights."""
from certify import *
def interp(xs,ys,m):
 X=NP([0,1],m);f=1+0*X;v=f*0
 for a,b in zip(xs,ys):v+=f*((int(b)-int(v(a)))*pow(int(f(a)),-1,m)%m);f*=X-a
 return v
def det(A,m):
 if len(A)==1:return int(A[0][0])
 return sum((-1)**i*int(a)*det([z[:i]+z[i+1:] for z in A[1:]],m) for i,a in enumerate(A[0]))%m
def full(j,m,v,u,s):
 X=NP([0,1],m);iv=lambda a:pow(int(a)%m,-1,m);i2,i3,i4=iv(2),iv(3),iv(4);A=(2+2*v)%m;B=(3+4*v)%m;b0=(1+6*v)*i2%m;ha=(A-1)*i2%m;hb=(B-1-b0)*i2%m;H=NP([A*B,-A-B-A*B,1+(A+B)*i2,-i3],m)*iv(-4*i3+2*(A+B)-2*A*B);hs=int(H(s));E=(X-A)*(X-B);C3=E*(X-s);assert H(A)==ha and H(B)==hb;L0=NP([iv(70),-2*iv(7),9*iv(7),-2,1],m)
 vA=interp([A,B],[1,(hb+b0*ha)*iv(hb)],m);vT=interp([A,B],[(A**3+A-1-A**4*i4)*iv(ha),(B**3+B-1-b0+b0*A**3-B**4*i4)*iv(hb)],m)
 moms=lambda x,h:(x-1-2*h,x*x*i2-x-2*h,x**3*i3-x*x-4*h*i3);M0,M1,M2=moms(s,hs);aa=(B*M0-M1)*iv(B-A)%m;bb=(M0-aa)%m;assert (aa*A*A+bb*B*B-M2)%m==0;ra=(hs+aa*ha+bb*hb-int(vA(s))*hs)*iv(E(s))%m;rt=(s**3-s**4*i4+2*hs+aa*A**3+bb*B**3-int(vT(s))*hs)*iv(E(s))%m;heads0=[A,B,s];hs0=[ha,hb,hs]
 def resp(y,h):
  V=moms(y,h);ww=[]
  for i,a in enumerate(heads0):
   b,c=[z for k,z in enumerate(heads0) if k!=i];ww.append((V[2]-(b+c)*V[1]+b*c*V[0])*iv((a-b)*(a-c))%m)
  assert all((sum(w*x**k for w,x in zip(ww,heads0))-V[k])%m==0 for k in range(3));a=h+sum(w*z for w,z in zip(ww,hs0))-int(vA(y))*h;b=y**3-y**4*i4+2*h+sum(w*z**3 for w,z in zip(ww,heads0))-int(vT(y))*h;return a%m,b%m
 ys=[i for i in range(10) if i not in heads0][:4];js=[];ks=[]
 for y in ys:
  a,b=resp(y,0);c,d=resp(y,1);e,f=resp(y,int(H(y)));js.append((rt*(c-a)-ra*(d-b))%m);ks.append((rt*e-ra*f)*iv(C3(y))%m)
 J,K=[interp(ys[:2],w[:2],m) for w in (js,ks)];assert all(J(y)==a and K(y)==b for y,a,b in zip(ys,js,ks));assert J((6+4*v-s)%m)==0 and K((6+4*v-s)%m)==0;ta=-int(K[1])*iv(J[1])%m;HH=H+C3*ta;assert HH.degree()==3
 ts=[];Lval=[];Pval=[]
 for U in range(1,4*160):
  g=iv(U);t=(U-1)%m;c=(t-u)%m;k=(1+2*u-u*u)%m
  if len({*heads0,c,t})<5:continue
  lp=interp((A,B),[int(L0(g*x%m))*iv(h) for x,h in zip(heads0[:2],hs0[:2])],m);d0=(int(L0(g*s%m))-int(lp(s))*hs)*iv(E(s))%m;w=[]
  for yu in ys:
   h=int(HH(yu));an,_=resp(yu,h);w.append(pow(U,4,m)*(d0*an-ra*(int(L0(g*yu%m))-int(lp(yu))*h))*iv(C3(yu))%m)
  q=interp(ys[:2],w[:2],m);assert all(q(y)==v for y,v in zip(ys,w));den=int(q[1]);num=-int(q[0])
  if not den:continue
  y=num*iv(den)%m;nodes=[A,B,s,y];hy=int(HH(y))
  if not hy or len(set([*nodes,c,t]))<6:continue
  L=NP([U**4*iv(70),-2*U**3*iv(7),9*U*U*iv(7),-2*U,1],m);C=NP([-U**3*iv(20),3*U*U*iv(5),-3*U*i2,1],m);l=interp((A,B),[int(L(x))*iv(h) for x,h in zip(nodes,hs0)],m);lc=interp((A,B),[int(C(x))*iv(h) for x,h in zip(nodes,hs0)],m);hs0y=[*hs0,hy];ds=(int(L(s))-int(l(s))*hs)*iv(E(s))%m
  if not ds:continue
  D=lambda j:(int(L(j))-int(l(j))*int(HH(j)))*iv(E(j))%m;W=lambda j:(int(C(j))-int(lc(j))*int(HH(j)))*iv(E(j))%m;scale=(y-s)*ds*hy%m;ss=[];tt=[];gq=[];nc=[];n4=C3*(X-y);n6=n4*(X-c)*(X-t)
  for z in range(4):
   nu=(z*D(y)+W(y))*iv(hy)%m;P=interp([s,y],[(nu*hs-W(s))*iv(ds),z],m);S=(P*L+C)*scale;T=(P*l+lc+nu*E)*scale;assert all(S(i)==h*T(i) for i,h in zip(nodes,hs0y));ss.append(S);tt.append(T);P3=interp(nodes,[int(T(j))*int(L(j))*iv(h) for j,h in zip(nodes,hs0y)],m);K4,rm=divmod(T*T*L-S*P3,n4);assert rm.is_zero();K4*=(y-s)*hs*hy%m;nc.append(int(K4(c)));gq.append((2*int(S(c))*int(T(t))-k*int(S(t))*int(T(c)))%m)
  q0,q1=[interp([0,1,2],w[:3],m) for w in (gq,nc)];assert q0(3)==gq[3] and q1(3)==nc[3];coef=lambda q:[int(q[i]) for i in (2,1,0)];a,b=coef(q0),coef(q1);sy=det([a+[0],[0]+a,b+[0],[0]+b],m)
  W8=[]
  for j,h in zip(nodes,hs0y):
   n,rm=divmod(n6,X-j);assert rm.is_zero();I=lambda k:sum(int(x)*pow(U,i+k,m)*iv(i+k+1) for i,x in enumerate(n.coeffs()))%m;W8.append([h*I(k)%m for k in (2,1,0)]+[-int(tt[0](j))%m,-int((tt[1]-tt[0])(j))%m])
  a,b=[(-1)**i*det([z[:i]+z[i+1:] for z in W8],m)*iv((B-A)*(y-s))%m for i in (3,4)];S,T=[w[0]*a+(w[1]-w[0])*b for w in (ss,tt)];mass=(2*int(S(c))*int(T(t))-k*int(S(t))*int(T(c)))%m;G=(s-y)**4*hy**2*ds**2;ts.append(U);Lval.append(mass*pow(den,12,m)*iv(G)%m);Pval.append(sy*pow(den,24,m)*iv(G)%m)
  if len(ts)==161:break
 assert len(ts)==161;f=interp(ts[:101],Lval[:101],m);g=interp(ts[:158],Pval[:158],m);assert all(f(t)==x and g(t)==y for t,x,y in zip(ts,Lval,Pval));return f,g
def main():
 data=[]
 for j,ls in PL.items():
  for m,v,u,s in ls:data.append((j,m,gate(j,m,v,u,s,*full(j,m,v,u,s))))
 store(data);print('both original terminal parents rebuilt coefficientwise by literal taps and split-node integration at all four places',flush=True)
if __name__=='__main__':main()
