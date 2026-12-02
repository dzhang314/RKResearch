from pathlib import Path
import sys,itertools
prep=Path(__file__).resolve().parent.parent/'sdirk-nine-seven-edge-third-signed-zero-unique-sink-match'
sys.path.insert(0,str(prep))
from sinks import data,curve,det,perm
from flint import nmod_poly as NP
from math import prod
def parts(q,u,y,cn,iv):
 o,e=cn(0),cn(1);I=7*q;c=3*q;g=curve.head(q,u,I,y,cn,iv);H=g['old'];Uc=curve.ev(curve.fac(H[:4]),c);w=g['sc'];L=g['L'];M=g['m'];Ds=[e,e,e,curve.ev(L(3),y),Uc-w*curve.ev(L(3),c)]
 def at(t,E):
  S=[t,-g['Y'],g['D']];B=g['B'](t);psi=lambda v:M(2,curve.mul(S,v))-M(3,curve.mul(B,v));ast=M(3,curve.mul(E,L(3)));ds=psi(L(3));out=[]
  for j,h in enumerate(H):
   if j==4:A,dr=ast,ds
   else:
    V=curve.fac(H[:j]+H[j+1:4]);vc=curve.ev(V,c);A=Uc*M(3,curve.mul(E,V))-w*ast*vc;dr=Uc*psi(V)-w*ds*vc
   out.append(curve.ev(B,h)*A+curve.ev(E,h)*dr)
  return out
 A=[];B=[]
 for t in (o,e):
  z=list(zip(*(at(t,E)for E in ([e],[o,e],[o,o,e]))));(B if A else A).extend(z)
 Z=[[[a,b-a]for a,b in zip(r,s)]for r,s in zip(A,B)]
 return Z,Ds,g
def coeffdet(rows):
 return [sum((sign*prod(rows[m][p[m]][int(v[m])]for m in range(3)) for p,sign in perm(3)for v in itertools.product((0,1),repeat=3)if sum(v)==k),0)for k in range(4)]
def collect(q,u,y,cn,iv):
 Z,Ds,g=parts(q,u,y,cn,iv);tr=list(itertools.combinations(range(5),3));U=[coeffdet([Z[j]for j in ss])for ss in tr]
 return U,Ds,g

def pair(q,u,y,cn,iv):
 U,D,g=collect(q,u,y,cn,iv);tri=list(itertools.combinations(range(5),3))
 Z=[[val*prod(D[i]for i in t)for val in row]for t,row in zip(tri,U)]
 return [det([Z[i]for i,t in enumerate(tri)if k not in t])for k in (3,4)]
