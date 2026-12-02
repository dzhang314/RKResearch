from pathlib import Path
import sys,itertools
R=Path(__file__).resolve().parent.parent;sys.path.insert(0,str(R/'sdirk-nine-seven-edge-third-signed-zero-sink-matches'));import certify as data
curve=data.curve
from flint import nmod_poly as NP
def perm(n):
 for pp in itertools.permutations(range(n)):
  yield pp,(-1)**sum(1 for i,a in enumerate(pp)for b in pp[i+1:]if a>b)
def det(A):
 r=0
 for pm,s in perm(len(A)):
  y=s
  for j,k in enumerate(pm):y=y*A[j][k]
  r=r+y
 return r
def run(q,u,x,cn,iv):
 z,e=cn(0),cn(1);I=7*q;c=3*q
 h=lambda a:data.head(q,u,I,a,cn,iv)[0];a=h(z);s=I-a*iv(h(e)-a);y=s-x
 v,g,S,B=data.head(q,u,x,y,cn,iv);assert v==z;D,Y=g['D'],g['Y'];f=Y*iv(D)-I;b=B[1]
 old=[u,2-u,x,y,c];U=curve.fac(old[:4]);L=g['L'];M=g['m'];w=g['sc'];Uc=curve.ev(U,c)
 psi=lambda v:M(2,curve.mul(S,v))-M(3,curve.mul(B,v))
 def at(r):
  E=curve.fac([I,r]);v0=M(3,curve.mul(E,L(3)));Z=psi(L(3));out=[]
  for j,h in enumerate(old):
   if j==4:A,delta=v0,Z;gstar,gm=Uc-w*curve.ev(L(3),c),w
   else:
    V=curve.fac(old[:j]+old[j+1:4]); vc=curve.ev(V,c);A=Uc*M(3,curve.mul(E,V))-w*v0*vc
    delta=Uc*psi(V)-w*Z*vc;gstar,gm=-curve.ev(L(3),h),e
   W=b*A+(h-r)*delta
   l=I-h;ll=curve.ev(L(2),l);V=(2*l-(l-4)*ll)*W+3*ll*D*(h-f)*A
   out.append((4*gstar*W,-gm*V))
  return out
 a,b=at(z),at(e);M=[[p,r-p,q,s-q]for (p,q),(r,s)in zip(a,b)]
 ms=[det([M[j]for j in C])for C in itertools.combinations(range(5),4)]
 return s,M,ms,(c,I,f,w,old)
def build24(q,u,y,cn,iv):
 O,e=cn(0),cn(1);I=7*q;c=3*q;old=[u,2-u,I,y,c];g=curve.head(q,u,I,y,cn,iv);U=curve.fac(old[:4]);Uc=curve.ev(U,c);sc=g['sc'];L=g['L'];M=g['m'];L3=L(3);V=curve.fac([u,2-u,y]);Vc=curve.ev(V,c)
 def a(r):
  E=curve.fac([I,r]);return Uc*M(3,curve.mul(E,V))-sc*M(3,curve.mul(E,L3))*Vc
 b=a(O);d=a(e)-b;r0=d;r1=-b;E=curve.mul([-I,e],[-r1,r0]);lst=(0,1,3,4);ast=M(3,curve.mul(E,L3))
 def at(tau):
  S=[tau,-g['Y'],g['D']];B=g['B'](tau);psi=lambda v:M(2,curve.mul(S,v))-M(3,curve.mul(B,v));ds=psi(L3);out=[]
  for j in lst:
   h=old[j];l=I-h;ll=curve.ev(L(2),l)
   if j==4:A,dr=ast,ds;gm,gn=Uc-sc*curve.ev(L3,h),sc
   else:
    V=curve.fac(old[:j]+old[j+1:4]);vc=curve.ev(V,c);A=Uc*M(3,curve.mul(E,V))-sc*ast*vc;dr=Uc*psi(V)-sc*ds*vc
    gm,gn=-curve.ev(L3,h),e
   W=curve.ev(B,h)*A+curve.ev(E,h)*dr;Vv=(2*l-(l-4)*ll)*W+3*ll*curve.ev(S,h)*A;out.append((4*gm*W,-gn*Vv))
  return out
 A,B=at(O),at(e);M=[[a,c-a,b,d-b]for(a,b),(c,d)in zip(A,B)]
 return M,b,d
def segre4(M):
 out=[det(M)]
 for k in range(4):
  A=M[:k]+M[k+1:];a,b,c,d=[(-1)**j*det([r[:j]+r[j+1:]for r in A])for j in range(4)];out.append(a*d-b*c)
 return out
def build25(q,u,y,cn,iv):
 O,e=cn(0),cn(1);I=7*q;c=3*q;old=[u,2-u,I,y,c];g=curve.head(q,u,I,y,cn,iv);Uc=curve.ev(curve.fac(old[:4]),c);sc=g['sc'];L=g['L'];M=g['m'];L3=L(3);S=[I*(g['Y']-I*g['D']),-g['Y'],g['D']];B=g['B'](S[0]);psi=lambda v:M(2,curve.mul(S,v))-M(3,curve.mul(B,v))
 def at(E):
  ast=M(3,curve.mul(E,L3));ds=psi(L3);out=[]
  for j,h in enumerate(old):
   l=I-h;ll=curve.ev(L(2),l)
   if j==4:A,dr=ast,ds;gm,gn=Uc-sc*curve.ev(L3,h),sc
   else:
    V=curve.fac(old[:j]+old[j+1:4]);vc=curve.ev(V,c);A=Uc*M(3,curve.mul(E,V))-sc*ast*vc;dr=Uc*psi(V)-sc*ds*vc
    gm,gn=-curve.ev(L3,h),e
   W=curve.ev(B,h)*A+curve.ev(E,h)*dr;Vv=(2*l-(l-4)*ll)*W+3*ll*curve.ev(S,h)*A
   out.append((W,-gn*Vv)if j==2 else (4*gm*W,-gn*Vv))
  return out
 A=[at(E)for E in ([e],[O,e],[O,O,e])];W=[a[2][0]for a in A];N=[]
 for j in [0,1,3,4]:N.append([a[j][0]for a in A]+[a[j][1]for a in A])
 # Efficiently require source projective [E] orthogonal to W. Use three charts without assuming pivots.
 return W,N
def gates25(W,N,k):
 # If W[k] is nonzero eliminate E_k. If zero, these four-by-four rows may themselves select one old direction, and all gates need not vanish? If W[k]=0 and W E=0, actual values of the other 2 E coordinates can both vanish; then E supported at k. 4x4 column pairs become proportional forcing rank at most 2, automatically all weighted cofactors vanish.
 T=[j for j in range(3)if j!=k]
 M=[[W[k]*r[j+o]-W[j]*r[k+o]for o in (0,3)for j in T]for r in N]
 return segre4(M)

def build45(q,u,y,cn,iv):
 s,M,det4,pars=run(q,u,y,cn,iv);gs=list(det4)
 for tri in itertools.combinations(range(5),3):
  a=[M[i]for i in tri];v=[(-1)**k*det([r[:k]+r[k+1:]for r in a])for k in range(4)];gs.append(v[0]*v[3]-v[1]*v[2])
 return gs,(y-3*q)*(s-y-3*q)
def family(q,u,y,cn,iv):
 allg,h=build45(q,u,y,cn,iv)
 Z,_,_=build24(q,u,y,cn,iv);W,N=build25(q,u,y,cn,iv)
 return [(allg,h**3),(segre4(Z),(y-3*q)**7),([f for k in range(3)for f in gates25(W,N,k)],(y-3*q)**7)]
