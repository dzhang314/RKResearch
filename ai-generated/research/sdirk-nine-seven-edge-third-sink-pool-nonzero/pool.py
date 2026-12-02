from pathlib import Path
import sys
here=Path(__file__).resolve().parent;sys.path.insert(0,str(here.parent/'sdirk-nine-seven-edge-third-signed-zero-unique-sink-match'))
from sinks import data,curve,segre4,NP
def mk0(q,u,y,cn,iv):
 o,e=cn(0),cn(1);I=7*q;c=3*q;g=curve.head(q,u,I,y,cn,iv);H=g['old'];Uc=curve.ev(curve.fac(H[:4]),c);w=g['sc'];L=g['L'];M=g['m'];V0=curve.fac([u,2-u,y]);vc=curve.ev(V0,c);l3=L(3)
 def tail(t):
  S=[t,-g['Y'],g['D']];B=g['B'](t);ps=lambda P:M(2,curve.mul(S,P))-M(3,curve.mul(B,P));return Uc*ps(V0)-w*ps(l3)*vc,S,B
 d0,S0,B0=tail(o);v,S1,B1=tail(e);d1=v-d0
 lift=lambda a,b:[x*d1-d0*(y-x)for x,y in zip(a,b)];S=lift(S0,S1);B=lift(B0,B1);psi=lambda P:M(2,curve.mul(S,P))-M(3,curve.mul(B,P));ds=psi(l3)
 def at(E):
  a0=M(3,curve.mul(E,l3));ax=Uc*M(3,curve.mul(E,V0))-w*a0*vc;out=[]
  for j in (0,1,3,4):
   h=H[j];l=I-h;ll=curve.ev(L(2),l)
   if j==4:A,dr=a0,ds;gm,gn=Uc-w*curve.ev(l3,h),w
   else:
    V=curve.fac(H[:j]+H[j+1:4]);v=curve.ev(V,c);A=Uc*M(3,curve.mul(E,V))-w*a0*v;dr=Uc*psi(V)-w*ds*v;gm,gn=-curve.ev(l3,h),e
   W=curve.ev(B,h)*A+curve.ev(E,h)*dr;T=(2*l-(l-4)*ll)*W+3*ll*curve.ev(S,h)*A;out.append((4*gm*W,-gn*T))
  return ax,out
 X=[at(E)for E in ([e],[o,e],[o,o,e])];W=[v[0]for v in X];N=[[v[1][j][k]for k in (0,1)for v in X]for j in range(4)];return W,N,d0,d1
def family(q,u,y,cn,iv):
 W,N,d0,d1=mk0(q,u,y,cn,iv);fs=[]
 for k in range(3):
  rows=[[W[k]*r[j+m]-W[j]*r[k+m] for m in (0,3)for j in range(3)if k!=j]for r in N];fs.extend(segre4(rows))
 return fs
