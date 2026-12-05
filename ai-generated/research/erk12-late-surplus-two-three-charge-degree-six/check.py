#!/usr/bin/env python3
from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec
from math import comb,factorial
from functools import reduce
import io,contextlib
import flint,sympy as sp
def dep(label,folder):
 p=Path(__file__).resolve().parent.parent/folder/'check.py';ss=spec_from_file_location(label,p);m=module_from_spec(ss)
 with contextlib.redirect_stdout(io.StringIO()):ss.loader.exec_module(m)
 return m
s=dep('shape','erk12-late-surplus-two-three-scale-free-charge-shape')
q=dep('fields','erk12-late-surplus-two-three-zero-tap-exclusion')
cx=flint.fmpz_mpoly_ctx.get(('z','r','x'),'lex'); Z=flint.fmpz_poly([0,1]);zz,rr,xx=s.z,s.r,s.x
def to3(f): return cx.from_dict({m:int(w) for m,w in f.terms()})
A=to3(s.A);U=[to3(g) for g in s.aa];M=cx.from_dict({(i,j,0):int(w) for (i,j,k,l),w in s.m.items()})
df=s.D(s.Y);root=-df.subs(s.Y,0)/sp.diff(df,s.Y);g2=to3(sp.Poly(sp.fraction(sp.cancel(s.ns['Q'].subs(s.Y,root)))[0],zz,rr,xx).primitive()[1]);N=A.resultant(U[4],'x')
fs=N.factor()[1];assert sorted((f.degrees(),e) for f,e in fs)==[((8,2,0),1),((26,16,0),1)];assert any(f in (g2,-g2) for f,e in fs)
L=next(f for f,e in fs if f.degrees()[0]==26)
print('top numerator norm exactly the excluded formal D-root and one (26,16) curve',flush=True)
def coefficients(g):
 gp={}
 for (i,j,k),v in g.to_dict().items():assert not k;gp.setdefault(j,{})[i]=int(v)
 return [flint.fmpz_poly([gp.get(j,{}).get(i,0) for i in range(g.degrees()[0]+1)]) for j in range(g.degrees()[1]+1)]
def interpolate(vals):
 n=len(vals);ZP=flint.fmpz_poly
 def bt(lo,hi):
  if lo+1==hi:return ZP([-lo,1]),ZP([vals[lo]*(-1)**(n-1-lo)*comb(n-1,lo)])
  mid=(lo+hi)//2;f,g=bt(lo,mid);h,j=bt(mid,hi);return f*h,g*h+j*f
 _,g=bt(0,n);h,r=divmod(g,ZP([factorial(n-1)]));assert not r;return h
def projected():
 cs=[coefficients(v) for v in [M,L]];deg=[v.degrees() for v in [M,L]]
 cap=deg[0][0]*deg[1][1]+deg[1][0]*deg[0][1];assert cap==4370
 v=[]
 for j in range(cap+1):
  a,b=[flint.fmpz_poly([u(j) for u in row]) for row in cs];m,n=85,16;i,k=a.degree(),b.degree()
  if not a or not b or (i<m and k<n):v.append(0);continue
  v.append(int(a.resultant(b)*(-1)**((m-i)*n)*b.leading_coefficient()**(m-i)*a.leading_coefficient()**(n-k)))
 R=interpolate(v);R=R//R.content();assert R.degree()==3955
 return R
H2=3*Z**2-6*Z-4;H3=9*Z**3-39*Z**2+50*Z-12;H7=18*Z**7-159*Z**6+320*Z**5+1223*Z**4-7174*Z**3+14060*Z**2-12400*Z+4000
def split(R):
 small=[(Z,605),(Z-1,24),(Z-2,438),(Z-3,245),(3*Z-5,140),(H2,24),(3*Z**2-15*Z+20,160),(9*Z**2-46*Z+60,245),(H3,60),(H7,5)]
 r=R
 for g,n in small:r,rem=divmod(r,g**n);assert not rem
 fs=r.factor()[1];assert sorted((g.degree(),n) for g,n in fs)==[(595,1),(835,1)] and abs(int(r.content()))==1
 return r
def cv4(g):return q.ctx.from_dict({(i,j,k,0):int(w) for (i,j,k),w in g.to_dict().items()})
def exact_small(h):
 H=q.KK(flint.fmpq_poly(h));K=H.K;rc=H.gcd(H.raw(cv4(M))[0],H.raw(cv4(L))[0])
 dr=len(rc)-1;rr,rem=K.quo(rc,H.gcd(rc,K.tr([v*(i+1) for i,v in enumerate(rc[1:])])));assert not rem
 if h==H3: assert dr==4 and K.mon(rr)==[-H.one,H.one];return
 if h==H7:
  assert dr==1;v=lambda q0:K.tr([(K.rem(a,rr)+[H.zero])[0] for a in H.raw(cv4(q0))]);assert H.gcd(v(A),v(U[4]))==[H.zero,H.one];return
 assert dr==6 and len(rr)==4
 data=s.mo.original_polynomials()
 fs=[H.raw(q.ctx.from_dict(data[k])) for k in ('fr','R3')];todo=[rr]
 while todo:
  f=todo.pop()
  try:
   B=q.PR([], [H.one], lambda v:K.invmod(v,f), lambda v,w:K.rem(K.times(v,w),f),K.plus,K.minus)
   gs=[B.tr([K.rem(v,f) for v in pol]) for pol in fs];B0=B.saturate(B.gcd(*gs),[[],[H.one]]);assert len(B0)==1
  except q.BadSplit as e:
   a,b=K.quo(f,e.args[0]);assert not b;todo.extend([a,e.args[0]])
def regions(res):
 p=1009;N=flint.nmod_poly([int(v) for v in res],p);fac=N.factor()[1];assert N.degree()==1430 and sorted((h.degree(),n) for h,n in fac)==[(k,1) for k in [1,2,4,4,6,6,12,37,41,102,109,199,291,616]]
 def strip(f,axis):
  gp={}
  for m,v in f.to_dict().items():gp.setdefault((m[axis],m[2 if axis==1 else 1]),{})[m[0]]=int(v)%p
  return [(i,j,flint.nmod_poly([d.get(k,0) for k in range(max(d)+1)],p)) for (i,j),d in gp.items()]
 rc=[strip(f,1) for f in (M,L)];xc=[strip(k,2) for k in [A,*U]]
 for h,n in fac:
  C=flint.fq_default_ctx(modulus=flint.fmpz_mod_poly_ctx(p)([int(v) for v in h]),fq_type='FQ_NMOD');F=flint.fq_default_poly_ctx(C);zero=C.zero()
  def spec(g,b):
   ans=[zero]*(1+max(i for i,j,w in g))
   for i,j,v in g:ans[i]+=C([int(w) for w in (v%h).coeffs()])*b**j
   return F(ans)
  m,l=[spec(g,zero) for g in rc];assert m.degree()==85 or l.degree()==16
  r=m.gcd(l);assert r.degree()==1;rv=-r[0]/r[1]
  a,*u=[spec(g,rv) for g in xc];assert a.degree()==2 or u[4].degree()==2
  x=a.gcd(u[4]);assert x.degree()==1;xv=-x[0]/x[1];v=[g(xv) for g in u]
  pw=[[c**n for n in range(19)] for c in v];tot=zero
  for td,cs in s.P.to_dict().items():tot+=reduce(lambda a,b:a*b,[pw[k][td[k]] for k in range(5)],C(int(cs)%p))
  assert tot!=zero
if __name__=='__main__':
 R=projected();V=split(R);print('4371 exact padded integer evaluations; resultant degree 3955; all small factors and irreducible simple factors 595,835 checked',flush=True)
 for h in [H2,H3,H7]:exact_small(h)
 print('quadratic: no nonzero true scale; cubic: literal r=1; septic: literal x=0',flush=True)
 regions(V);print('all fourteen full residue fields (total degree 1430) have unit leaders and fail the original scale-free shape identity')
