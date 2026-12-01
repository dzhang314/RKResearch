from flint import fmpq_mpoly_ctx,fmpq
from functools import lru_cache
from math import prod
from itertools import permutations
R=fmpq_mpoly_ctx.get(('q','r','g'));q,r,g=R.gens();o=R.constant(1);z=o-1
def co(f,i):return R.from_dict({(0,r,g):n for (j,r,g),n in f.to_dict().items() if j==i})
def div(w,d):h,rm=divmod(w,d);assert not rm and h*d==w;return h
def hor(cs,t):return sum((a*t**i for i,a in enumerate(cs)),z)
def det(a):
 return sum(((-1)**sum(t[i]>t[j] for i in range(3) for j in range(i+1,3))*prod((a[i][t[i]] for i in range(3)),start=o) for t in permutations(range(3))),z)
@lru_cache(None)
def sources():
 pi=1400*g**4-840*g**3+180*g**2-20*g+1
 d2=(1680*g**4-840*g**3+180*g*g-20*g+1)/4;d1=-1680*g**4+1050*g**3-270*g*g+35*g-2;d0=(2520*g**4-1680*g**3+540*g*g-120*g+11)/4
 E=[2*g*g,-4*g,o];cc=[6*g**3,-18*g*g,9*g,-o,z];moment=lambda l,i:sum((a*(fmpq(1,i+j+2)-r/(i+j+1)) for j,a in enumerate(l)),z)
 mat=[[moment(E,i+j) for j in range(3)] for i in range(3)];rhs=[-moment(cc,i) for i in range(3)]
 h=det(mat);A,B,C=[det([[rhs[i] if j==k else row[j] for j in range(3)] for i,row in enumerate(mat)]) for k in range(3)]
 adj=[A,B,C];H=[div(h*t+sum((E[j]*adj[i-j] for j in range(3) if 0<=i-j<3),z),g*g) for i,t in enumerate(cc)]
 Q=A+B*q+C*q*q; yp=(3*q-g)/2;N=B+C*(q+yp);D=d2*q*q+d1*g*q+d0*g*g;Up=fmpq(4,3)*(1-2*d0)*g**3+8*(d2-70*g**4)*yp*g*g+fmpq(4,3)*D*(5*g-q);Vp=d2*(q+yp)+g*d1;F=Up*N-8*g*g*h*Vp
 S=div(d2*B-g*d1*C,pi);assert S.degrees()==(0,3,6);raw=Q.resultant(F,0);Cf=div(C,g*g);K=raw
 for nm,d in [('g',g),('quarter',pi),('quartic lead',Cf)]:
  e=0
  while True:
   qt,rest=divmod(K,d)
   if rest:break
   K=qt;e+=1
  assert e=={'g':6,'quarter':2,'quartic lead':1}[nm];print('true affine-fifth raw q-resultant exact division',nm,e,flush=True)
 assert K.degrees()==(0,15,29)
 u=q;x=1-g;c=x-g*u;d=x-2*g*u;k=1+2*u-u*u;ar=-2+u+4*u*u-u**3;jr=2+3*u-12*u*u+4*u**3
 Phi=div(ar*hor(H,d)+2*jr*hor(H,c)-k*jr*hor(H,x),u*u);Yp=1-r;a0=2*u*u*(u-1);a1=-2*u*(u-2)*(2*u-1);a2=(u-2)*(u-1)**2;G=6*a0*g*g*(Yp-g)+3*a1*g*(Yp*Yp-2*g*Yp)+2*a2*(Yp**3-3*g*Yp*Yp)
 U=div(G.resultant(Phi,0),g*g);assert G.degrees()==(3,3,3) and Phi.degrees()==(5,3,7) and U.degrees()==(0,24,34)
 return S,K,G,Phi,U,H,pi
@lru_cache(None)
def original(aff):
 S,K,G,Phi,U,H,pi=sources();K=K if aff else S;A=K.resultant(U,1);assert A.degrees()==(0,0,1154 if aff else 237)
 rem=div(A,pi**27) if aff else A
 print('original marked seventh head/rear g projection',aff,K.degrees(),A.degrees(),rem.degrees(),flush=True);assert rem.degrees()[2]==(1046 if aff else 237)
 return K,G,Phi,U,H,rem,pi
if __name__=='__main__':
 for a in (False,True):original(a)
