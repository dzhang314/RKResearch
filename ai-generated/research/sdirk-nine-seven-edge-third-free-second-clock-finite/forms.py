"""Original homogeneous (E, tau, signed coefficients) six cubic fits and the independent denominator-free physical quartic determinant."""
from pathlib import Path
from itertools import combinations
import sys
path=Path(__file__).resolve().parent.parent/'sdirk-nine-seven-edge-third-zero-signed-parameter-excluded';sys.path.insert(0,str(path))
from model import gather,hull,ev,fac,mul
def sample(q,u,z,cn,iv,dr=None):
 O,I=cn(0),cn(1)
 def evaluate(T):
  mk,guards,g=gather(q,u,z,T,cn,iv);L,M,old=g['L'],g['m'],g['old'];sc=g['sc'];l3=L(3);D,Y=g['D'],g['Y'];S=[T,-Y,D];B=g['B'](T);c=old[-1];U=fac(old[:4]);Uc=ev(U,c);psi=lambda f:M(2,mul(S,f))-M(3,mul(B,f));v0=psi(l3)
  def quad(E):
   rows=[];v=M(3,mul(E,l3))
   for j,o in enumerate(old):
    if j==4:a=sc*v;d=sc*v0;g4=M(4,U)
    else:
     Vi=fac(old[:j]+old[j+1:4]);a=Uc*M(3,mul(E,Vi))-sc*v*ev(Vi,c);d=Uc*psi(Vi)-sc*v0*ev(Vi,c);g4=-ev(Vi,c)*M(4,mul([-c,I],Vi))
    ell=7*q-o;L2=ev(L(2),ell);W=ev(B,o)*a+ev(E,o)*d;s=ev(S,o);V=(2*ell-(ell-4)*L2)*W+3*L2*s*a;t0=4*ell*W;t1=(ell-4)*W-3*s*a;k=2*ell*s*ev(E,o)*g4;L4p=ev(L(4),ell);L4o=ev(L(4),o)
    rows.append([V,ell*V,ell**2*V,2*L2*k-L4p*t0,k-L4p*t1,-L4o*t0,-L4o*t1])
   return rows
  def tri(fn):
   a,b,c=[fn(e)for e in ([O,O,I],[I,O,I],[O,I,I])];return [[[x,y-x,z-x]for x,y,z in zip(v,w,e)]for v,w,e in zip(a,b,c)]
  return tri(mk),tri(quad),guards
 d0,q0,guards=evaluate(O);d1,q1,_=evaluate(I);cg=dict(guards);fs=[cg['zc']]*3+[I,cg['sc'],I]
 def divided(a,b,by):
  if dr is None:return [a*iv(by),(b-a)*iv(by)]
  v,r=dr(a,by);w,s=dr(b-a,by);assert r.is_zero()and s.is_zero();return [v,w]
 def comb(d,e,f):return [[ [ [*divided(x,y,r)]for x,y in zip(vv,ww)]for vv,ww in zip(v,w)]for v,w,r in zip(d,e,f)]
 # All scaled cubic rows keep only the documented paid row factors.
 return comb(d0,d1,fs),comb(q0,q1,fs[:5])
def exps(k):return [(a,b,k-a-b)for a in range(k+1)for b in range(k+1-a)]
def matrices(p,T):
 from flint import nmod_mat as M
 low,high=exps(3),exps(4);out=[[[0]*60 for x in range(60)]for k in range(2)]
 for i,row in enumerate(T):
  for j,v in enumerate(row):
   for a,u in enumerate(low):
    for d,cs in enumerate(v):
     ind=15*j+high.index(tuple(n+int(t==d)for t,n in enumerate(u)))
     for e in range(2):out[e][ind][10*i+a]=int(cs[e])
 return [M(a,p)for a in out]
