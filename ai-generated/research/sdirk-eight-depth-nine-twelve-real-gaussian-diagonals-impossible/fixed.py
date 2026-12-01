"""Twelve-diagonal original field and exact double removal of both forbidden one-end factors."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from flint import fmpq_poly as Q,fmpz_poly as Z,fmpz_mpoly_ctx as ZZ,nmod_poly as F,fmpz_mod_mpoly_ctx as MC
from math import comb,lcm
from functools import reduce
import sys,json,hashlib
D=Path(__file__).resolve().parent;R=D.parent;R3=R/'sdirk-eight-depth-nine-clock-rank-three';sys.path.insert(0,str(R3))
import sources as so,fourth as ft
q=so.q;ff=so.ff
def curve():return [1,-20,90,-140,70]
def diagram():
 C=ZZ.get(('g','y'));g,y=C.gens();j=4*y**3-12*y*y+3*y+2;L=sum(a*(g*(1+2*y))**k for k,a in enumerate(curve()));f=j.resultant(L,1);dd=f.to_dict();z=so.pos(Z([dd.get((i,0),0)for i in range(f.degrees()[0]+1)]));assert z.degree()==12 and z.factor()[1]==[(z,1)]
 return z
def clock():
 C=ZZ.get(('g','u','v'));g,u,v=C.gens();co,_=q.m.core(g,u,v);h=g**4*u**3*(u-1)**2*(u-2)*v**3*(v-1)**2*(v-2);z,r=divmod(co[0]*co[3]-co[1]*co[2],168955354770571264*h**3);assert r.is_zero()and z.degrees()==(42,18,18);return z
def root(h):
 g=Q([0,1]);j=[Q([a])for a in(2,3,-12,4)];ls=[sum((a*comb(k,i)*2**i*g**k for k,a in enumerate(curve())if k>=i),Q([]))%h for i in range(5)];hh=ff.gcdk(j,ls,h);assert len(hh)==2 and hh[1].is_one();return -hh[0]
def array(z,h):
 dc=z.to_dict();return [[Q([dc.get((a,i,j),0)for a in range(z.degrees()[0]+1)])%h for j in range(z.degrees()[2]+1)]for i in range(z.degrees()[1]+1)]
def di(a,r,h):
 b=[v[:]for v in a[1:]]
 for i in reversed(range(1,len(b))):b[i-1]=[(x+r*y)%h for x,y in zip(b[i-1],b[i])]
 assert all(((x+r*y)%h).is_zero()for x,y in zip(a[0],b[0]));return b
def trans(a):return list(map(list,zip(*a)))
def original():
 f=diagram();h=Q(f);r=root(h);a=array(q.original(),h);b=a
 for j in range(2):
  b=trans(di(di(b,r,h),r,h))
 assert len(b)==14 and len(b[0])==14 and b==trans(b);s=array(clock(),h)
 # An independent degree count and exact monicity confirm all original coefficient denominators for transport.
 dl=lcm(*(int(z.denominator)for zz in b for v in zz for z in v));return f,h,r,s,b,dl
def frac(x,p):return int(x.numerator)*pow(int(x.denominator),-1,p)%p
def red(a,p,g):
 K=MC.get(('u','v'),p);return K.from_dict({(i,j):sum(frac(c,p)*pow(g,n,p)for n,c in enumerate(t))%p for i,row in enumerate(a)for j,t in enumerate(row)})
def absSturm(f):
 x=Q(f);p,q=x,x.derivative();sgn=lambda h:1 if h.leading_coefficient()>0 else -1;t=[]
 while not p.is_zero():
  a=sgn(p);t.append((a*(-1)**p.degree(),a))
  if q.is_zero():break
  h=-(p%q);p,q=q,h
 xs=[sum(x!=y for x,y in zip(s,s[1:]))for s in zip(*t)];assert xs[0]-xs[1]==12;return xs
def cal(K,g,u,v):
 H=so.oldf.PairRing(K,K(0),K(-1));a,b,g=[H(s)for s in(u,v,g)];guards=[a-b,g]
 for s in(a,b):
  be=1+2*s-s*s;guards.extend((s,s-1,s-2,be,4*s-be*(2-s),4*s**3-12*s*s+3*s+2))
 assert all(z.unit()for z in guards);J,_=q.m.core(g,a,b);sg,Q0,_=q.cical(g,a,b);assert sg.is_zero()and J[0].unit()and Q0[0].unit()and Q0[1].unit()
 X=J[1]/(g*J[0]);z=ft.coeff(g,a,Q0[2]/Q0[1]);w=sum((t*X**i for i,t in enumerate(z)),H(0));assert w.unit()and w.b.is_zero();return w.a
def field(s,h,p,g,fn=cal,trace=False):
 a,b=red(s,p,g),red(h,p,g);assert a.degrees()==(18,18)and b.degrees()==(13,13)
 def ax(j):
  n=a.resultant(b,j);dd=n.to_dict();return F([int(dd.get((k,0)if j else(0,k),0))for k in range(n.degrees()[1-j]+1)],p)
 f=ax(1);assert f==ax(0)and f.degree()==468 and f.gcd(f.derivative()).is_one();P=so.oldf.FK
 tab=[[[int(z.to_dict().get((i,j),0))for i in range(z.degrees()[0]+1)]for j in range(z.degrees()[1]+1)]for z in(a,b)];parts=[]
 for ff,m in sorted(f.factor()[1],key=lambda z:(z[0].degree(),list(map(int,z[0])))):
  K=so.oldf.openfield(ff,p);u=so.oldf.coord(K,ff,p);V=P(K);pol=[V([so.oldf.image(K,ff,p,t)for t in z])for z in tab];w=pol[0].gcd(pol[1]);assert [z.degree()for z in pol]==[18,13]and w.degree()==1
  v=-w[0]/w[1];val=fn(K,K(g),u,v);assert not val.is_zero();parts.append((ff,F(list(map(int,val.to_list())),p)))
 crt=F([],p)
 for ff,val in parts:
  a,b=divmod(f,ff);assert b.is_zero();one,i,j=a.xgcd(ff);assert one.is_one();crt+=a*((val*i)%ff)
 crt%=f;assert crt.gcd(f).is_one();return f,crt,[t.degree()for t,v in parts]
