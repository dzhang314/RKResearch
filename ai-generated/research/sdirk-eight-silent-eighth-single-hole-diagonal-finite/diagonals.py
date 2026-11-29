"""Exact two-front shared ordinary hole shape, seven-site monic law, and diagonal finiteness."""
import argparse,sys
from hashlib import sha256
from pathlib import Path
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('--graph',type=Path,default=Path(__file__).resolve().parent.parent/'sdirk-eight-silent-one-eight-reverse-live-quadratic-T-regular-fifth-slope-closed')
ap.add_argument('--vectors',action='store_true')
arg=ap.parse_args();sys.dont_write_bytecode=True;sys.path.insert(0,str(arg.graph))
from fifth_graph import geometry,Q,L3,L4
from flint import fmpq_mpoly_ctx,nmod_mpoly_ctx,nmod_poly,fmpz
K=fmpq_mpoly_ctx.get(('t','u','g','s','y','R','X'))
t,u,g,s,y,R,X=K.gens();zero=K.constant(0);one=K.constant(1);z=g*R
def red(f):return f if not hasattr(f,'to_dict') else (f%(t*t-Q(1,2)))%(u**3-4*u*u-u+2)
def coeff(f,i,n):return K.from_dict({k[:i]+(0,)+k[i+1:]:v for k,v in f.to_dict().items() if k[i]==n})
def at(f,v,i=6):
 h=zero
 for n in reversed(range(f.degrees()[i]+1)):h=red(h*v+coeff(f,i,n))
 return h
def I(f):return red(sum((coeff(f,6,j)/Q(j+1) for j in range(f.degrees()[6]+1)),zero))
def lift(f):return K.from_dict({(i,j,k,s,y,0,x):a for (i,j,k,x,s,y),a in f.to_dict().items()})
def monic(f,d,i):
 assert coeff(d,i,d.degrees()[i])==1
 Q0=zero;n=d.degrees()[i]
 while f and f.degrees()[i]>=n:
  j=f.degrees()[i];a=coeff(f,i,j)*K.gen(i)**(j-n);Q0+=a;f=red(f-a*d)
 assert not f
 return Q0
def div(f,d):
 # All denominators used here belong to Q(t)[g,s,y]. Clear the conjugate
 # before ordinary multivariate division; source and residue ranks stay separate.
 assert all(not (a[1] or a[5] or a[6]) for a in d.to_dict())
 dc=K.from_dict({k:v*(-1)**k[0] for k,v in d.to_dict().items()})
 n=red(d*dc)
 assert all(not(k[0] or k[1]) for k in n.to_dict())
 v,r=divmod(red(f*dc),n)
 assert not r and red(v*d)==f
 return v
def poly(co,z):
 f=zero
 for c in reversed(co):f=red(f*z+c)
 return f
def deg(f):return f.degrees()[2:6]
def src(front):
 group,front0=geometry(front)
 A,B,m,ha,hb,H,D,ra,rt,L,_,_=map(lift,front0)
 EA,ET,PA,PT,Q5,J,rs=map(lift,group)
 a,b,q=g*A,g*B,g*s; x=1-g;c=x-g*u;k=red(1+2*u-u*u)
 e2=red((s-A)*(s-B));h=at(H,s,3); e3=red((y-A)*(y-B)*(y-s))
 l4,l3=poly(L4,X),poly(L3,X)
 phi=monic(red(at(l4,z)*l3-at(l3,z)*l4),X-z,6)
 def fit(U):return red((b-X)*div(at(U,a),ha)+(X-a)*div(at(U,b),hb))
 def shp(U):return div(red((b-a)*at(U,q)-h*at(fit(U),q)),red(g*e2))
 s0,s1=shp(l4),shp(phi)
 assert red(s0-(B-A)*D)==0
 U=red(s0*phi-s1*l4);V=fit(U);Ur=at(U,z);U0=I(U)
 assert not red(2800*U0+s0)
 T=div(red(2*at(U,c)*at(V,x)-k*at(U,x)*at(V,c)),g)
 if front=='star':
  yf=(3*s-1)/2;eq5=red((yf-A)*(yf-B)*(yf-s));D1=coeff(D,3,1);D2=coeff(D,3,2)
  ep=red(Q(4,3)*D*(5-s)+at(L,yf,4));vv=red(D2*(s+yf)+D1)
  mh=red(ep*at(H,yf,3)+vv*eq5);q5=g*yf
  assert not red(ep-4*at(EA,yf,4)) and not red(mh-4*(at(EA,yf,4)*at(H,yf,3)-eq5*at(PA,yf,4)))
  raw=red((b-a)*ep*at(U,q5)-mh*at(V,q5))
  # g^2(s-1)(yf-A)(yf-B)*s0, with s-1=2(yf-s).
  FF=div(raw,red(g**2*(s-1)*(yf-A)*(yf-B)*s0));FT=FF
 else:
  q5=g*y
  def fifth(ep,pp):
   raw=red((b-a)*ep*at(U,q5)-(ep*at(H,y,3)-e3*pp)*at(V,q5))
   return div(raw,red(g**2*e3*s0))
  FF,FT=fifth(EA,PA),fifth(ET,PT)
 P4=red((X-a)*(X-b)*(X-q)*(X-q5));P6=red(P4*(X-c)*(X-x))
 def Jm(P):return red(Ur*I(P)-U0*at(P,z))
 Bc=red(k*at(V,x)*at(P4,c));Bx=red(2*at(V,c)*at(P4,x))
 N=div(red(Jm(red(X*P6))*red(Bc+Bx)-Jm(P6)*red(Bc*c+Bx*x)),g**2)
 out=(FF,FT,T,N,Q5)
 print(front,'exact parents (gamma,s,y,R):',*[deg(f) for f in out],flush=True)
 return out

def mod(f,place):
 p,t,u,g=place;P=nmod_mpoly_ctx.get(('s','y','R'),p);d={}
 for (j,k,i,s,y,r,x),a in f.to_dict().items():
  assert x==0 and int(a.q)%p
  e=s,y,r;d[e]=(d.get(e,0)+int(a.p)*pow(int(a.q),-1,p)*pow(t,j,p)*pow(u,k,p)*pow(g,i,p))%p
 return P.from_dict(d)

def coeff_bounds(f,i):return [max(k[2] for k in f.to_dict() if k[i]==j) for j in range(1+f.degrees()[i])]
def assignment(A,B):
 # Tropical determinant upper degree for any Sylvester whose coefficient
 # degrees are bounded by A,B. Contest-free primal/dual Hungarian algorithm.
 n,m=len(A)-1,len(B)-1;L=n+m;bad=-1000000
 mat=[[bad]*i+A[::-1]+[bad]*(m-i-1) for i in range(m)]+[[bad]*i+B[::-1]+[bad]*(n-i-1) for i in range(n)]
 u=[0]*(L+1);v=[0]*(L+1);p=[0]*(L+1);w=[0]*(L+1)
 for i in range(1,L+1):
  p[0]=i;j0=0;mini=[10**20]*(L+1);used=[False]*(L+1)
  while True:
   used[j0]=True;i0=p[j0];delta=10**20;j1=0
   for j in range(1,L+1):
    if not used[j]:
     h=-mat[i0-1][j-1]-u[i0]-v[j]
     if h<mini[j]:mini[j]=h;w[j]=j0
     if mini[j]<delta:delta=mini[j];j1=j
   for j in range(L+1):
    if used[j]:u[p[j]]+=delta;v[j]-=delta
    else:mini[j]-=delta
   j0=j1
   if not p[j0]:break
  while j0:
   j1=w[j0];p[j0]=p[j1];j0=j1
 # Explicit dual and primal agreement proves optimality, not just a greedy bound.
 assert all(-u[i+1]-v[j+1]>=mat[i][j] for i in range(L) for j in range(L))
 upper=-sum(u[1:])-sum(v[1:]);actual=sum(mat[p[j]-1][j-1] for j in range(1,L+1))
 assert actual==upper
 return upper

def specs(system,front):
 FA,FT,T,N,Q5=system
 def sy(Z):return max(k[3]+k[4] for k in Z.to_dict())
 if front=='arithmetic':
  assert [(f.degrees()[3],f.degrees()[4],sy(f)) for f in (Q5,FA,FT,T,N)]==[(2,2,3),(2,2,3),(2,2,3),(4,0,4),(6,2,8)]
 else:
  assert [(f.degrees()[3],f.degrees()[4],sy(f)) for f in (FA,T,N)]==[(3,0,3),(4,0,4),(8,0,8)]
 gcaps=[assignment(coeff_bounds(a,5),coeff_bounds(b,5)) for a,b in ((FA,T),(FT,N))]
 if front=='star':scaps=(30,54)
 else:
  # y-degree n; coefficients in s have simultaneous degree and total-degree bounds.
  # Q5 has s-caps 2,2,1, B:(24,30-s_y), G:(38,54-s_y).
  assert [max(k[3] for k in Q5.to_dict() if k[4]==j) for j in range(3)]==[2,2,1]
  scaps=tuple(assignment([2,2,1],[min(s0,total-j) for j in range(n+1)]) for n,s0,total in ((12,24,30),(26,38,54)))
  assert scaps==(66,118)
  gcaps=[12*Q5.degrees()[2]+2*gcaps[0],26*Q5.degrees()[2]+2*gcaps[1]]
 gc=gcaps[0]*scaps[1]+gcaps[1]*scaps[0]
 print(front,'source outer (g,s) degree caps:',list(zip(gcaps,scaps)),'diagonal degree <=',gc,flush=True)
 return scaps
def finite(system,front,place,scaps):
 p,t,u,g=place
 assert fmpz(p).is_prime() and (2*t*t-1)%p==(u**3-4*u*u-u+2)%p==0 and 4*t%p and (3*u*u-8*u-1)%p
 FA,FT,T,N,Q5=[mod(f,place) for f in system]
 assert [f.degrees()[2] for f in (FA,FT,T,N)]==[3,3,6,10]
 B=FA.resultant(T,2);Z=FT.resultant(N,2)
 if front=='arithmetic':
  assert (Q5.degrees()[1],B.degrees()[1],Z.degrees()[1])==(2,12,26)
  B,Z=(Q5.resultant(B,1),Q5.resultant(Z,1))
 def uni(f):
  assert f.degrees()[1:]==(0,0)
  return nmod_poly([f.to_dict().get((i,0,0),0) for i in range(f.degrees()[0]+1)],p)
 B,Z=map(uni,(B,Z))
 assert (B.degree(),Z.degree())==scaps
 h,a,b=B.xgcd(Z);assert h==1 and a*B+b*Z==1
 seq=[[int(x) for x in f.coeffs()] for f in (B,Z,a,b)]
 dig=sha256((';'.join(','.join(map(str,v)) for v in seq)).encode()).hexdigest()
 print(front,place,'leading',B.leading_coefficient(),Z.leading_coefficient(),'resultant',B.resultant(Z),'Bezout digest',dig,flush=True)
 return seq
def emit(seq,front):
 f,q,a,b=seq;x=[0]*(max(len(f)+len(a),len(q)+len(b))-1)
 for A,B in ((f,a),(q,b)):
  for i,v in enumerate(A):
   for j,w in enumerate(B):x[i+j]+=v*w
 x[0]-=1;assert all(0<=n<2**32 and n%193==0 for n in x)
 for k,l in zip(('f','q','a','b','quot'),(*seq,[i//193 for i in x])):
  print('def '+front+k+' : List Nat := '+str(l))
if __name__=='__main__':
 for fr in ('star','arithmetic'):
  f=src(fr);ss=specs(f,fr)
  for place in ((193,167,88,1),(1201,168,566,1)):
   seq=finite(f,fr,place,ss)
   if arg.vectors and place[0]==193:emit(seq,fr)
