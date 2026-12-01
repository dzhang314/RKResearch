"""Independent literal factorial reconstruction; Lagrange weights and first-three physical solves versus the full chain."""
from importlib.machinery import SourceFileLoader
from pathlib import Path
from itertools import product
from functools import lru_cache
from flint import fmpz_poly as Z,nmod_poly as NP,fq_default_ctx as Fq,fmpz_mod_poly_ctx as PC,fq_default_poly_ctx as FP
from math import prod
import json,sys
R=Path(__file__).resolve().parent;literal=SourceFileLoader('exact7',str(R.parent/'sdirk-eight-depth-eight-double-three-five-finite-diagonals/direct.py')).load_module();raw=literal.old
V=Z([0,1]);p=1009;fs=json.loads((R/'factors.json').read_text());places=json.loads((R/'place.json').read_text());
def factor(k,g,v):return sum(int(c)*g**i*v**j for i,j,c in fs['factors'][k])
def literal_factors():
 for v in range(-63,64):
  h=int(fs['unit'])*factor('g',V,v)**36*factor('v',V,v)**27*factor('v1',V,v)**18*factor('v2',V,v)**9*factor('L',V,v)**6*factor('D9',V,v)**4*factor('D42',V,v)*factor('D48',V,v);assert literal.exact(7,V,v)==h
 print('127 literal-integer long-ratio slices, full true clock Bezoutian matched the original two-variable factor product')
def front(g,v):
 a=2*(3*v-2);b=-2*(4*v-(1+2*v-v*v)*(2-v));return [('NC',a),('NI',-a*g*(1+v)),('NN',b)]
def tail(g,v):
 a=2*(3*v-2);b=-2*(4*v-(1+2*v-v*v)*(2-v));return [('CN',-a),('IN',a*(1-g*(1+v))),('NN',b)]
def rd(g,s):return raw.hor(raw.raw(s.replace('N','A')),g)
def cuts(g,prefix,n):
 @lru_cache(None)
 def W(y):return sum(u*rd(g,w+y) for w,u in prefix)
 def moment(mks):
  z=0
  for bits in product((0,1),repeat=len(mks)):
   w=['N']*n;a=1
   for (j,x,d),b in zip(mks,bits):assert w[j]=='N';w[j]='I' if b else 'C';a*=(-x if b else d)
   z+=a*W(''.join(w))
  return z
 L=moment(())
 return lambda a,b:L*moment(a+b)-moment(a)*moment(b)
def marked(F,C,l,r):return F([(i,*C[i]) for i in l],[(i-1,*C[i]) for i in r])
def pegs(f,v,g0,vert):
 P=FP(f);g=P([g0]);vv=P([v]);x=P.gen();O=P.one();Z=P.zero();fr=front(g,vv);rr=tail(g,vv);F=cuts(g,fr,5);C=[(Z,O),(Z,O),(1-g*(1+3*x/2),O),(1-g*(1+x),O)]
 for i,j in [(0,2),(1,3)]:
  c0=marked(F,C,[i],[j]);C[i]=(O,Z);c1=marked(F,C,[i],[j]);C[i]=(-c0,c1)
 c2=g*(1+x);Ls=sum(b*rd(g,'NNNNN'+s) for s,b in rr);S=sum(a*b*rd(g,t+'NN'+s) for s,b in rr for t,a in [('NNC',1),('NNI',-c2)]);assert Ls.degree()==0;W=[('NNC',Ls),('NNI',-c2*Ls),('NNN',-S)];T=[('CNN',-Ls),('INN',(1-c2)*Ls),('NNN',-S)];num=cuts(g,W,4);D=[(C[i][1]-C[i][0],C[i][1]) for i in [1,0]]+[(1-g*(1+2*vv),O),(1-g*(1+vv),O)];raws=[marked(F,C,[0],[2,3]),marked(F,C,[0,1],[3]),marked(num,D,[0],[2,3])];G=raws[0].gcd(raws[1]).gcd(raws[2]);assert (raws[2] if vert else raws[0]).degree()==3 and G.degree()==(3 if vert else 1);return P,C,T,G

def do(f,P,v,r,C,T,vert):
 F=lambda q:P(q)%r;Z=P.zero();O=F(1);g=F(3);vs=F(v)
 def inv(a):q,h,_=F(a).xgcd(r);assert q==1 and F(a*h)==1;return h
 def solve(A,b):
  # Cramer's rule at the first true 3-row prefix; no assumptions about the fourth row.
  def det(M):
   a,b,c=M[0];d,e,s=M[1];f,g,h=M[2];return F(a*(e*h-s*g)-b*(d*h-s*f)+c*(d*g-e*f))
  q=inv(det(A));return [F(q*det([[b[i] if k==j else x for k,x in enumerate(row)] for i,row in enumerate(A)])) for j in range(3)]
 cl=[g,F(g*(1+vs)),F(g*(1+2*vs))]+[F(n*inv(d)) for n,d in C[:2]]
 @lru_cache(None)
 def mom(k,j):return F(sum(a*rd(g,'C'*k+'N'*j+s) for s,a in T))
 def poly(xs):
  u=[O]
  for x in xs:u=[F(a-x*b) for a,b in zip([Z]+u,u+[Z])]
  return u
 def read(u,j):return F(sum((a*mom(k,j) for k,a in enumerate(u)),Z))
 if vert:
  assert cl[3]==cl[1 if vert=='v1' else 0];return [read(poly(cl[:3]+[cl[4]]),0)]
 def weights(j):
  w=[]
  for i in range(j+1):
   t=[c for k,c in enumerate(cl[:j+1]) if k!=i];d=O
   for c in t:d=F(d*(cl[i]-c))
   w.append(F(read(poly(t),4-j)*inv(d)))
  return w
 w=weights(4);piv=[weights(j)[-1] for j in range(5)];assert all(not a.is_zero() for a in piv);u=F(cl[3]-g);t=F(g*vs);k=F(4*vs-(1+2*vs-vs*vs)*(2-vs));s=F(2*t*(3*vs-2)*inv(k));h=[Z,t,F(2*t)];nh=[Z,Z,F(s*t)];be=F(1+2*vs-vs*vs);half=inv(2);d=[F(g*g*half+g*a-a*a*half+b) for a,b in zip(h,nh)];A=[[O]*3,[F(2*a*a-b-u*a) for a,b in zip(h,nh)],[F(u*a-be*b) for a,b in zip(h,d)]];row=solve(A,[u,Z,F(-u*(g*g*half+g*u-u*u*half))]);d.append(F(g*g*half+g*u-u*u*half+sum((a*b for a,b in zip(row,h)),Z)));s1=F(sum((a*b for a,b in zip(w,d)),Z));s2=F(sum((a*b*b for a,b in zip(w,d)),Z));return [F(s2+s1*s1*inv(w[4]))]+piv

def enc(p):return [list(map(int,t.to_list())) for t in p]
def regions():
 for k,components in places.items():
  z=NP([0,1],p);P0=factor(k,3,z);mul=NP([1],p)
  for h in components:
   D=NP(h['vFactor'],p);mul*=D;assert D.factor()[1]==[(D,1)];
   if D.degree()==1:f=Fq(p,1);v=f(-int(D[0])*pow(int(D[1]),-1,p)%p)
   else:f=Fq(modulus=PC(p)(h['vFactor']),var='v');v=f.gen()
   P,C,T,G=pegs(f,v,3,k.startswith('v'));facs=G.factor()[1];assert len(facs)==len(h['xFibres'])==1
   r,n=facs[0];xx=h['xFibres'][0];assert n==1 and enc(r)==xx['xFactor'];a=do(f,P,v,r,C,T,k if k.startswith('v') else False);assert all(not h.is_zero() for h in a) and [enc(t) for t in a]==xx['residualAndPivots']
  assert P0==mul*P0.leading_coefficient();print('literal',k,'all v and x field factors enumerated; matched genuine deficit and every initial pivot')
def rank_controls():
 s=NP([0,1],p);I=NP([1],p);Z=NP([],p);D=factor('D9',3,s);seen=0
 for f,m in D.factor()[1]:
  assert m==1 and f.degree()==1;v=-int(f[0])*pow(int(f[1]),-1,p)%p;F=cuts(3,front(3,v),5)
  def bil(i,j):
   A=F([(i,0,1)],[(j-1,0,1)])%p;B=F([(i,1,0)],[(j-1,0,1)])%p;C=F([(i,0,1)],[(j-1,1,0)])%p;E=F([(i,1,0)],[(j-1,1,0)])%p;return A,B,C,E
  a,b,c,h=bil(0,2);aa,bb,cc,dd=bil(1,3);assert (a*h-b*c)%p==0;u=(2*b+2*h)%p;w=3*h%p;assert w and (aa*w-u*cc)%p and (bb*w-u*dd)%p==0;den=(bb+dd*s);num=-(aa+cc*s);C=[(-a*I,b*I),(num,den),(3*s+2,2*I),(s,I)];f=marked(F,C,[0],[2,3]);h=marked(F,C,[0,1],[3]);assert (f.degree(),h.degree())==(1,2) and f.gcd(h)==1;seen+=1
 assert seen==3;print('literal D9 three split places: singular slope/constant and separate reduced first-clock linear/quadratic branch verified')
if __name__=='__main__':literal_factors();rank_controls();regions()
