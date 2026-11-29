#!/usr/bin/env python3
"""Independent fibre relations, open-locus guards and quadratic-character audit."""
from pathlib import Path
from fractions import Fraction as F
import sys,json,math,itertools
import sympy as sy
research=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent.parent
sys.path.insert(0,str(research/'erk10-fifteen-nonorigin-center'))
sys.path.insert(0,str(research/'erk10-fifteen-split-fixed-q-spectrum'))
from tower import Ext
import spectrum,literal
def add(p,q):
 z=[0]*max(len(p),len(q))
 for j,a in enumerate(p):z[j]+=a
 for j,a in enumerate(q):z[j]+=a
 return z
def sc(s,p):return [s*a for a in p]
def mul(p,q):
 z=[0]*(len(p)+len(q)-1)
 for i,a in enumerate(p):
  for j,b in enumerate(q):z[i+j]+=a*b
 return z
def nod(*roots):
 p=[F(1)]
 for z in roots:p=mul(p,[-z,F(1)])
 return p
def mom(u,j=0):return sum((z*F(1,i+j+1) for i,z in enumerate(u)),F(0))
def J(u):return [F(0)]+[z*F(1,i+1)for i,z in enumerate(u)]
def ev(u,x):
 v=0
 for q in reversed(u):v=v*x+q
 return v
y=sy.symbols('y')
def poly(cs):return sy.Poly(sum(F(x)*y**i for i,x in enumerate(cs)),y,domain=sy.QQ)
def rd(z,p):
 z=F(z);return z.numerator*pow(z.denominator,-1,p)%p
def ch(z,p):
 u=rd(z,p)
 if not u:raise ZeroDivisionError()
 return int(pow(u,(p-1)//2,p)==p-1)
def analyze(q,c,f,d):
 data=json.loads((research/f'erk10-fifteen-q{q}'/f'literal-q{q}.json').read_text());rel=data['relations']
 D=210*c**4-336*c**3+168*c**2-28*c+1;om=(D-1)/c;e=(c-d)/(1+om*d)
 M=nod(0,0,c,c);M1=J(M);H=mul(nod(0,c),[c*(c-1),c*(om-1)+2]);vs=[M1,mul(nod(f),M),mul(nod(f),H)]
 L=sy.Matrix([[mom(mul([1,-1],v),j) for j in range(4)]for v in vs])
 u=[(-1)**j*F(L[:,[i for i in range(4)if i!=j]].det())for j in range(4)];assert u[3];u=[x/u[3] for x in u];assert u==[F(x)for x in rel['R']]
 K=Ext(F,u,'R');r=K.variable();rem=[u[1]+u[2]*r+r*r,u[2]+r,F(1)]
 def coords(z):
  v=list(K(z).x);return v+[F(0)]*(3-len(v))
 assert [coords(z)for z in rem]==[[F(x)for x in z]for z in rel['g']]
 T=mul(nod(f),rem);B=nod(0,1,c);S=mul([1,-1],u)
 for v in vs: assert not mom(mul(S,v))
 W=mul(mul(mul(B,T),nod(r)),nod(c));k=mom(W);K0=d*e*k
 C1=mom(mul(mul(mul(S,nod(f)),nod(0,c)),[1,om]));assert not C1-(2/c-1)*k
 de=nod(d,e);E=mul(mul(B,T),de);E0,E1=mom(E),mom(E,1);V=spectrum.cubic(c);beta=V[0]/T[0]
 phi=mul(mul(nod(1,c),de),add(V,sc(-beta,T)));l0,l1,l2=(mom(phi,j)for j in range(3))
 x=E0*r*c*c-2*K0*c;q1=E0*(-r*c-c*c)+E1*c+(c+2)*K0;z=-E1*r*c*c+K0*c*c
 den=x*l0+q1*l1;assert den
 ss=(q1*l2-z*l0)/den;pp=(-z*l1-x*l2)/den
 assert [[coords(v),[F(0)]*3]for v in [pp,-ss,1]]==[[[F(x)for x in r]for r in z]for z in rel['a']]
 cub=poly(u);hd=(poly(coords(ss))**2-4*poly(coords(pp)))%cub
 disc=F(cub.discriminant());nu=F(cub.resultant(hd));assert cub.is_irreducible
 # Faithful wreath action: full S3 base, and one singleton sign flip at a split good prime.
 flip=181 if q==2 else 29
 zroots=[z for z in range(flip)if rd(cub.eval(z),flip)==0];ds=[rd(hd.eval(z),flip)for z in zroots]
 assert len(zroots)==3 and all(ds) and sum(ch(v,flip)for v in ds)==1
 print('Q'+str(q),'parameters',*(str(v)for v in [c,f,d]),'e',e,'same cubic, quotient quadratic and head quadratic; nonzero head pivot; sign flip',flip,zroots,ds)
 return data,disc,nu
class Mod:
 __slots__=('v',)
 def __init__(self,a=0,b=1):
  if isinstance(a,Mod):a=a.v
  if isinstance(b,Mod):b=b.v
  if isinstance(a,F):a,b=a.numerator,b*a.denominator
  if b%P==0:raise ZeroDivisionError()
  self.v=a*pow(b,-1,P)%P
 def __bool__(self):return self.v!=0
 def __int__(self):return self.v
 def __eq__(self,b):return self.v==Mod(b).v
 def __repr__(self):return str(self.v)
 def __hash__(self):return hash(self.v)
 def __add__(self,b):return Mod(self.v+Mod(b).v)
 __radd__=__add__
 def __sub__(self,b):return Mod(self.v-Mod(b).v)
 def __rsub__(self,b):return Mod(Mod(b).v-self.v)
 def __mul__(self,b):return Mod(self.v*Mod(b).v)
 __rmul__=__mul__
 def __truediv__(self,b):return Mod(self.v,Mod(b).v)
 def __rtruediv__(self,b):return Mod(Mod(b).v,self.v)
 def __pow__(self,n):return Mod(pow(self.v,n,P))
 def __neg__(self):return Mod(-self.v)
def open_locus(q,data,v):
 global P
 spectrum.F=literal.F=Mod
 rel=data['relations']
 def local(z):
  if isinstance(z,list):return [local(e) for e in z]
  return Mod(F(z))
 for P in sy.primerange(19,4000):
  try:
   U,G,A=map(local,(rel['R'],rel['g'],rel['a']));c,f,d=map(Mod,v)
   orm=[Mod(z)for z in range(P)if ev(U,Mod(z))==0]
   if len(orm)!=3:continue
   for r,g,h in itertools.permutations(orm):
    if ev([ev(a,r) for a in G],g)!=0:continue
    ah=[ev([ev(z,r)for z in q0],g) for q0 in A];ab=[Mod(z) for z in range(P)if ev(ah,Mod(z))==0]
    if len(ab)!=2:continue
    for a,b in [ab,ab[::-1]]:
     try:
      ims=spectrum.late(c,d,g,r);e,ff,hh,_,_=ims;assert ff==f and hh==h
      s=spectrum.head(c,d,g,r,a,b,ims,origin=True);z=spectrum.nonlinear(s)
      assert all(s['w'][k] for k in [a,b,d,e,f,g,h])
      assert s['Lc'] and spectrum.val(z['quad'],c) and z['w'][3] and z['w'][4]
      av=1-h;host=1-r;t=literal.fixed_t(host,av,z['eta'][9]);assert spectrum.val(nod(0,host,t),av)
      AA,bb,cc=literal.full(s,z,Mod(1,8))
      def te(L):return ev([ev([ev(k,r)for k in j],g)for j in L],a)
      assert all(te(local(k))==w for k,w in zip(data['b'],bb))
      assert all(te(local(k))==x for k,x in zip(data['clocks'],cc))
      assert all(te(local(k))==x for row,row0 in zip(data['A'],AA)for k,x in zip(row,row0))
      bush=11*sum(w*x**10 for w,x in zip(bb,cc))-1
      assert bush and bush==te(local(data['normalized_order11_bush_defect']))
      print('Q'+str(q),'open regular nonzero multicolor branch; scalar place',P,'outer roles R,g,h',r,g,h,'head a,b',a,b,'both pair weights',z['w'][3:5],'Q(c)',spectrum.val(z['quad'],c),'P(v)',spectrum.val(nod(0,host,t),av),'bush',bush,'all physical entries matched')
      return
     except (AssertionError,ValueError,ZeroDivisionError,spectrum.Reject):continue
  except (ValueError,ZeroDivisionError,spectrum.Reject):continue
 raise ValueError('no open scalar place')
q2=tuple(map(F,('-2','-1/9','-1/2')));q3=tuple(map(F,('4/3','9/13','-1')))
b2,D2,H2=analyze(2,*q2);b3,D3,H3=analyze(3,*q3)
basis={}
for p in sy.primerange(11,300):
 try:w=[rd(c,p)for c in [D2,H2,D3,H3]];bits=[ch(c,p)for c in [D2,H2,D3,H3]]
 except (ValueError,ZeroDivisionError):continue
 x=int(''.join(map(str,bits)),2)
 while x and x.bit_length() in basis:x^=basis[x.bit_length()]
 if x:basis[x.bit_length()]=x;print('independent character row',p,w,bits)
 if len(basis)==4:break
assert len(basis)==4
for q,b,v in [(2,b2,q2),(3,b3,q3)]:open_locus(q,b,v)
