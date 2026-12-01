"""Literal coefficient interpolation, field-factor census, and independent homogeneous-tap residuals."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from itertools import permutations
from functools import lru_cache
from math import prod
from flint import fmpz_mpoly_ctx as ZC,fmpz_poly as Z,nmod_poly as F,fq_default_ctx as Field,fmpz_mod_poly_ctx as PC
import json,hashlib
R=Path(__file__).resolve().parent
B=SourceFileLoader('rootFactor',str(R.parent/'sdirk-eight-depth-eight-double-first-nonzero-second/direct.py')).load_module();T=ZC.get(('u','v'));U,V=T.gens()
@lru_cache(None)
def tree(g,s):return B.rawread(g,s)
def coefficients(g,u,v,x,d,full=False):
 h=B.tail(g,u,False);r=B.tail(g,v,True)
 E=[[(s+'N',c)for s,c in h],[(s+k,c*a)for s,c in h for k,a in [('C',1),('I',-x)]]]
 O=[[('N'+s,c)for s,c in r],[(k+s,c*a)for s,c in r for k,a in [('C',-1),('I',1-d)]]]
 def mm(w):return [[sum(a*b*tree(g,s+w+t)for s,a in e for t,b in o)for e in E]for o in O]
 B0,K,T0=map(mm,['','C','N'])
 if full:return B0,K,T0
 det=lambda m:m[0][0]*m[1][1]-m[1][0]*m[0][1]
 sm=lambda a,b:[[x+y for x,y in zip(r,s)]for r,s in zip(a,b)]
 return [det(T0),det(sm(B0,T0))-det(B0)-det(T0),det(sm(K,T0))-det(K)-det(T0)]
def det(M):
 n=len(M);return sum((-1)**sum(a>b for k,a in enumerate(s)for b in s[k+1:])*prod(M[i][j]for i,j in enumerate(s))for s in permutations(range(n)))
def qco(g,u,v):
 f0,fx,fy,fxy=[coefficients(g,u,v,x,y)for x,y in [(0,0),(1,0),(0,1),(1,1)]]
 A=[[a,b-a,c-a,e-b-c+a]for a,b,c,e in zip(f0,fx,fy,fxy)]
 return [(-1)**j*det([v[:j]+v[j+1:]for v in A])for j in range(4)]
def literal():
 src=[]
 for g in range(2,71):
  c=qco(g,U,V);raw=c[0]*c[3]-c[1]*c[2];b=g**4*U**3*(U-1)**2*(U-2)*V**3*(V-1)**2*(V-2);guard=b**3*168955354770571264
  f,r=divmod(raw,guard);assert r.is_zero() and f.degrees()==(18,18);src.append(f.to_dict())
 coords={}
 for i in range(19):
  for j in range(19):
   gpoly=B.interpolate([int(d.get((i,j),0))for d in src]);assert gpoly.degree()<=42
   for k,c in enumerate(gpoly):
    if c:coords[k,i,j]=int(c)
 return coords
def replay(site,part):
 p,g,u=[site[s]for s in ('p','g','u')];h=F(part['factor'],p);assert len(h.factor()[1])==1 and h.factor()[1][0][1]==1
 if h.degree()==1:k=Field(p,1);v=k(-int(h[0])*pow(int(h[1]),-1,p)%p)
 else:k=Field(modulus=PC(p)(list(map(int,h))),var='v');v=k.gen()
 K=k;zero=k(0);one=k(1);G=k(g);U=k(u);q=qco(g,U,v);x,y=q[1]/q[0],q[2]/q[0];B0,C,T=coefficients(g,U,v,x,y,True);W=T[0][0];rho=T[0][1]/W;sig=T[1][0]/W
 c4=(C[1][0]*W-C[0][0]*T[1][0])/(B0[1][0]*W-B0[0][0]*T[1][0]);c5=(C[0][1]*W-C[0][0]*T[0][1])/(B0[0][1]*W-B0[0][0]*T[0][1])
 g=G;u=U;t=g*u;beta=1+2*u-u**2;s=3*u-2;k0=4*u-beta*(2-u);tap=2*t*s/k0;half=one/2
 cc=[g,g+t,g+2*t];nn=[[],[t],[2*t-tap,tap]]
 def word(c,n):
  N=lambda z:[sum((x*y for x,y in zip(row,z)),zero)for row in n];A=lambda z:[w+g*t for w,t in zip(N(z),z)];C=lambda z:[w*t for w,t in zip(c,z)];H=lambda z:[(w-g)*t for w,t in zip(c,z)]
  z=[one]*len(c);d=[a-half*b for a,b in zip(A(c),C(c))]
  V=[2*s*(a-(g+t)*b)-2*k0*r for a,b,r in zip(C(N(z)),N(z),N(N(z)))]
  def rr(y):return [a-b-q for a,b,q in zip(C(A(y)),A(C(y)),A(A(y)))]
  return N,C,H,d,V,rr
 for j,c in [(3,x),(4,c4)]:
  cc.append(c);z=[one]*(j+1)
  def eq(taps):
   n,C,H,D,V,rr=word(cc,nn+[taps])
   e=[n(z)[-1]-H(z)[-1],2*n(H(H(z)))[-1]-n(n(H(z)))[-1]-H(n(H(z)))[-1],H(D)[-1]-beta*n(D)[-1]]
   if j==4:e.append((c-x)*V[-1]-rho*n(V)[-1])
   return e
  e=eq([zero]*j);M=list(zip(*[[b-a for a,b in zip(e,eq([one if j0==l else zero for j0 in range(j)]))]for l in range(j)]));m0=det(M);assert not m0.is_zero()
  row=[det([list(r[:l])+[-e[i]]+list(r[l+1:])for i,r in enumerate(M)])/m0 for l in range(j)];assert not row[-1].is_zero() and all(a.is_zero()for a in eq(row));nn.append(row)
 n,C,H,D,V,rr=word(cc,nn);cols=[rr(z) for z in [[one]*5,cc,C(cc),n(n([one]*5))]]
 assert not det(cols+[[t*t for t in D]]).is_zero()
 enc=lambda z:list(map(int,z.to_list()));assert [enc(c4),enc(c5),[[enc(t)for t in z]for z in nn]]==[part['c4'],part['c5'],part['taps']]
def main():
 d=json.loads((R/'controls.json').read_text());co=literal();assert hashlib.sha256(repr(sorted(co.items())).encode()).hexdigest()==d['sha'];print('69 independent integer diagonal slices and complete bivariate (18,18) tensors recover every original primitive coefficient')
 for z in d['data']:
  p=z['p'];x=[]
  for j in range(19):x.append(sum(c*pow(z['g'],g,p)*pow(z['u'],u,p)for (g,u,k),c in co.items()if k==j)%p)
  P=F(x,p);assert list(map(int,P))==z['raw'];fs=sorted(P.factor()[1],key=lambda a:a[0].degree());assert all(m==1 for f,m in fs)and [list(map(int,f))for f,m in fs]==[a['factor']for a in z['parts']]
  for r in z['parts']:replay(z,r)
  print('literal residue axis',z['g'],z['u'],'all true field factors and independently solved original square minors nonzero')
if __name__=='__main__':main()
