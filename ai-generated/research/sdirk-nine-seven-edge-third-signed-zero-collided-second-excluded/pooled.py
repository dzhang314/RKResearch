"""Merged old cubic transports at the physical second/singleton collision, constant K."""
from pathlib import Path
import sys,types
R=Path(__file__).resolve().parent.parent;sys.path.insert(0,str(R/'sdirk-nine-seven-edge-third-source-only-signed-zero-finite-pairs'))
from wide import curve
def setup(q,u,cn,iv):
 o,i=cn(0),cn(1);c=3*q;v=2-u;uni=[u,v,c];g0=curve.head(q,u,c,q,cn,iv);M,L=g0['m'],g0['L'];G=curve.fac(uni);a=M(4,G);y=M(4,[o]+G)*iv(a);uni.append(y);nodes=[curve.fac(uni[:j]+uni[j+1:])for j in range(4)];cards=[[z*iv(curve.ev(f,h))for z in f]for f,h in zip(nodes,uni)]
 g=curve.head(q,u,c,y,cn,iv);assert g['sc']==o
 return y,g,uni,cards
def rows(q,u,cn,iv):
 o,i=cn(0),cn(1);c=3*q;y,g,uni,cards=setup(q,u,cn,iv);D,Y,M,L=g['D'],g['Y'],g['m'],g['L'];L2,L3=L(2),L(3)
 ag=types.FunctionType(curve.cm.gather.__code__,dict(curve.cm.gather.__globals__,hull=lambda *_:(None,g)))
 def block(t,E):
  S=[t,-Y,D];B=g['B'](t);psi=lambda f:M(2,curve.mul(S,f))-M(3,curve.mul(B,f))
  mk,_,_=ag(q,u,y,t,cn,iv);gg=mk(E)[5]
  out=[];ZA=M(3,curve.mul(E,L3));ds=psi(L3);ZW=curve.ev(B,c)*ZA+curve.ev(E,c)*ds
  for j,h in enumerate(uni):
   hf=cards[j];A=M(3,curve.mul(E,hf));d=psi(hf);W=curve.ev(B,h)*A+curve.ev(E,h)*d;l=7*q-h;l2=curve.ev(L2,l);s=curve.ev(S,h);l3=curve.ev(L3,h)
   V=(2*l-(l-4)*l2)*W+3*l2*s*A
   C0=-l3*W+(ZW if j==2 else o);C1=-l3*A+(ZA if j==2 else o)
   out.append([V,l*V,4*l*C0,(l-4)*C0-3*s*C1])
  return out+[gg]
 def vals(t):return [block(t,E)for E in([o,o,i],[i,o,i],[o,i,i])]
 d0=vals(o);d1=vals(i)
 def cr(vec,t,j,h):return vec[h][t][j]-(vec[0][t][j]if h else o)
 ff=[[[[cr(d0,k,j,h),cr(d1,k,j,h)-cr(d0,k,j,h)]for h in range(3)]for j in range(4)]for k in range(5)]
 return y,ff
def quart(q,u,cn,iv,tau,E):
 o,i=cn(0),cn(1);y,g,uni,cards=setup(q,u,cn,iv);S=[tau,-g['Y'],g['D']];mu=g['m'];L2=g['L'](2);L4=g['L'](4);B=g['B'](tau);rr=[]
 for h,lf in zip(uni,cards):
  l=7*q-h;L=curve.ev(L2,l);A=mu(3,curve.mul(E,lf));d=mu(2,curve.mul(S,lf))-mu(3,curve.mul(B,lf));en=curve.ev(E,h);s=curve.ev(S,h);W=curve.ev(B,h)*A+en*d;V=3*L*s*A+(2*l-(l-4)*L)*W
  rr.append([V,l*V,L*en*s*mu(4,lf)-curve.ev(L4,l)*W,-curve.ev(L4,h)*W])
 return rr
def d3(a,b,c):return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def d4(M):return sum((-1)**j*M[0][j]*d3(*[r[:j]+r[j+1:]for r in M[1:]])for j in range(4))
