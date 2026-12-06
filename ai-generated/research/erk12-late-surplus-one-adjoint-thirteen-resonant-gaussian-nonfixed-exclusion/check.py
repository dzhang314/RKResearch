"""Restricted primitives at the original nine-stage prefix; no unknown tableau coefficient sampled."""
from pathlib import Path
import runpy,itertools
from collections import Counter
D=runpy.run_path(str(Path(__file__).resolve().parent.parent/'erk12-late-surplus-one-adjoint-solitary-offgauss-outer-prefix/check.py'))
s,p,q,Z=(D[k] for k in ('s','p','ratio','T'))
pp=runpy.run_path(str(Path(__file__).resolve().parent.parent/'erk12-late-surplus-one-adjoint-thirteen-resonant-gaussian-prefix/check.py'))
cof,interp=(pp[k] for k in ('cof','interp'))
def cert(G,eidx,aidx):
 ww=(5,8,5);ss=q(G[eidx],2);bidx=3-eidx-aidx;a=q(G[aidx],ss);b=q(G[bidx],ss);eW,aW,bW=(ww[i]for i in (eidx,aidx,bidx));r=q(-aW,bW)
 B=Z**2*(Z-2)**2*q(1,4);J=Z**3*(3*Z**2-15*Z+20)*q(1,48)
 F=ss*Z*(132*(ss*Z)**5-330*(ss*Z)**4+300*(ss*Z)**3-120*(ss*Z)**2+20*(ss*Z)-1)
 M=Z*(Z-1)*(Z-2)*(Z-a);dd=[0,0,0,a-1,r*(b-1)%p]
 def at(h):
  xs=[1,2,h,a,b];S=J-q(5,4)*(Z-h)*B
  k=[int(S(z)) for z in xs];k[-1]=q(-q(eW,3)-aW*k[-2],bW)
  N=((Z-h)*M).integral();I=S.integral()
  G=[dd,k,[x*y%p for x,y in zip(xs,k)],[int(F(z))for z in xs],[int(N(z)) for z in xs],[int(I(z)) for z in xs]]
  vv=cof(G[:4])
  return [sum(x*y for x,y in zip(vv,col))%p for col in G[4:]]
 V=[at(h)for h in range(12)];fs=[interp([v[j] for v in V])for j in range(2)]
 assert all([int(f(h)) for f in fs]==at(h) for h in (50,99))
 gg=fs[0].gcd(fs[1]);fac=[]
 for u in (0,1,2,a,b):
  n=0
  while gg.degree()>0 and gg(u)==0:gg//=Z-u;n+=1
  fac.append(n)
 return tuple(v.degree()for v in fs),tuple(fac),gg,fs
def main():
 r=lambda u:int(s['red'](u)[0]);ct=Counter();rs=Counter()
 for t in s['roots']:
  G=list(map(r,s['gauss'](t)))
  for e,a in itertools.permutations(range(3),2):
   ds,fa,gg,_=cert(G,e,a);ct[(ds,fa)]+=1;rs[str(gg)]+=1
 assert ct=={((8,8),(1,1,1,0,0)):30} and rs=={'1':30}
 print('All 30 label assignments give two degree-eight determinants and exactly the three collision factors 0,1,2 in their gcd.')
 print('All 30 pairs of characteristic-zero residual quintics have coprime full-degree reductions.')
if __name__=='__main__':main()
