"""No polynomial-ring or field library: literal moments, Vandermonde stage weights,
a seven-site-equations solve, and interpolation of raw physical mass determinants."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from fractions import Fraction as Q
from math import comb,prod
import json
R=Path(__file__).resolve().parent
raw=SourceFileLoader('literal_tree',str(R.parent/'sdirk-eight-ten-stage-depth-seven-finite-real-diagonals/direct.py')).load_module()
def linear(A,b,p,det=False):
 m=[[int(u)%p for u in a]+[int(y)%p] for a,y in zip(A,b)];n=len(m);D=1;rank=0
 for i in range(n):
  j=next((j for j in range(i,n) if m[j][i]),None)
  if j is None:return 0 if det else None
  if j!=i:m[i],m[j]=m[j],m[i];D=-D
  a=m[i][i];D=D*a%p;v=pow(a,-1,p);m[i]=[u*v%p for u in m[i]]
  for j in range(n):
   if j!=i and m[j][i]:
    w=m[j][i];m[j]=[(b-w*c)%p for b,c in zip(m[j],m[i])]
 return D if det else [a[-1] for a in m]
def run(rec):
 p,g,x,y=(rec[k] for k in ('p','g','x','y'));iv=lambda u:pow(u%p,-1,p);gi=iv(g);ordR=lambda w:raw.hor(raw.raw(w),g)*iv(40320)%p
 aa=(ordR('AACAAAA')-x*ordR('AAAAAA'))*iv(ordR('AAAAAAA'))%p
 # A physical forward delayed column is paired with the signed (reflected) clock and n^j words.
 row=[('CAA',-1),('AA',1-x),('AAA',-aa)]
 def read(u,k):return sum(comb(k,l)*(-1)**(k-l)*gi**(u+l)*a*ordR('A'*u+'C'*l+s) for l in range(k+1) for s,a in row)%p
 X=((1-y)*gi-1)%p;Z=3*X*iv(2)%p;hx=(x*gi-1)%p;hz=3*hx*iv(2)%p;e,f=linear([[1,1],[X,Z]],[read(2,0),read(2,1)],p)
 # Exact rational finite Newton–Cotes integration for degree ≤8; degree 8 is only
 # an auxiliary functional defining the free mass, never an assumed quadrature condition.
 natur=list(range(9));qr=linear([[t**k for t in natur] for k in range(9)],[iv(k+1) for k in range(9)],p)
 I=lambda fun:sum(q*fun(z) for q,z in zip(qr,natur))%p
 def j(z):return z*gi-1
 def U(z):
  h=(1-z)*gi-1;return (h*h-2*h-1)*(h-hx)*(h-hz)%p
 def V(z):
  z=1-z
  return ((z-x)*(z*z*iv(2)-2*g*z+g*g)-aa*(z**3*iv(6)-3*g*z*z*iv(2)+3*g*g*z-g**3))%p
 rr=[read(0,k) for k in range(5)];assert rr==[I(lambda z:j(z)**k*V(z)) for k in range(5)]
 uu=[I(lambda z:U(z)*j(z)**k) for k in range(5)];C=-I(lambda z:U(z)*(1+2*j(z)-j(z)**2))*iv(2)%p;K=[I(lambda z:j(z)**k*V(z)**2) for k in (0,1)]
 regular=[];singular=[];exf={i['a']:i['F'] for i in rec['exception']}
 for a in range(p):
  ns=[0,a,(2-a)%p,X,Z]
  if len(set(ns))<5:continue
  Na=[[z**k%p for z in ns] for k in range(5)];ds=[prod(z-t for t in ns if t!=z)%p for z in ns]
  mu=linear(Na,rr,p);wm=[U(g*(z+1)) for z in ns]
  H=[r+[0,0] for r in Na[:4]]+[[0,0,0,-e,0,mu[3],0],[0,0,0,0,-f,0,mu[4]],[0,0,0,0,0,1,1]]
  sol=linear(H,uu[:4]+[0,0,C],p)
  if sol is not None:
   mass=sol[:5]
   if any(not m for m in mass):continue
   q=[(K[k]-sum(ns[i]**k*mu[i]**2*wm[i]*iv(mass[i]) for i in range(5)))*mass[1]*ds[1]*mass[2]*ds[2]%p for k in (0,1)]
   regular.append((a,q))
   continue
  singular.append(a);assert a in exf and mu[3] and mu[4]
  tab=[];zero_poles=0
  for ell in range(p):
   # Leave the original fourth moment free. Check all p values, including the poles (mass_i=0).
   mass=linear(Na,uu[:4]+[(uu[4]+ell)%p],p);assert (e*mass[3]*iv(mu[3])+f*mass[4]*iv(mu[4])-C)%p==0
   if not all(mass):zero_poles+=1
   mat=[[int(i==j)*v for j in range(5)]+[mu[i]**2*wm[i]] for i,v in enumerate(mass)]
   q=[linear(mat+[[z**k for z in ns]+[K[k]]],[0]*6,p,True)*prod(ds)%p for k in (0,1)]
   tab.append((ell,q))
  assert zero_poles>0
  for k in (0,1):
   co=linear([[t**i for i in range(6)] for t,v in tab[:6]],[v[k] for t,v in tab[:6]],p);assert co==exf[a][k] and co[-1]
   assert all(sum(b*t**i for i,b in enumerate(co))%p==v[k] for t,v in tab)
  print('literal singular',p,g,x,y,'donor',a,'all',p,'free masses, including',zero_poles,'zero-mass evaluations; both degree-five determinants reproduced')
 assert sorted(singular)==sorted(exf);assert len(regular)>5
 for k in (0,1):
  co=linear([[t**i for i in range(5)] for t,v in regular[:5]],[v[k] for t,v in regular[:5]],p);assert co==rec['Q'][k] and co[-1]
  assert all(sum(b*t**i for i,b in enumerate(co))%p==v[k] for t,v in regular)
 print('literal regular',p,g,x,y,len(regular),'independent seven-equation weight solves reproduce both quartics')
for z in json.loads((R/'controls.json').read_text()):run(z)
