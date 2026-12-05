#!/usr/bin/env python3
from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec
import io,contextlib
p=Path(__file__).resolve().parent.parent/'erk12-late-surplus-two-three-charge-degree-six'/'check.py';ss=spec_from_file_location('degree_six',p);g=module_from_spec(ss)
with contextlib.redirect_stdout(io.StringIO()):ss.loader.exec_module(g)
s,q,flint,reduce=g.s,g.q,g.flint,g.reduce
A,U,M,Z,H3,H7=g.A,g.U,g.M,g.Z,g.H3,g.H7
H8=45*Z**8-522*Z**7+1053*Z**6+13608*Z**5-104040*Z**4+329376*Z**3-538800*Z**2+419200*Z-96000
fs=A.resultant(U[0],'x').factor()[1];fac={f.degrees():(f,n) for f,n in fs}
assert {v:k[1] for v,k in fac.items()}=={(0,1,0):3,(1,0,0):3,(3,2,0):1,(7,3,0):1,(8,2,0):1,(13,8,0):1}
Qr=g.to3(g.sp.Poly(s.ns['Q'].subs(s.Y,s.r),s.z,s.r,s.x).primitive()[1]);assert fac[(3,2,0)][0] in (Qr,-Qr) and fac[(8,2,0)][0] in (g.g2,-g.g2)
L7,L13=fac[(7,3,0)][0],fac[(13,8,0)][0]
def projected(L,cap):
 cs=[g.coefficients(v) for v in [M,L]];m,n=85,L.degrees()[1];assert M.degrees()[0]*n+L.degrees()[0]*m==cap
 vals=[]
 for j in range(cap+1):
  a,b=[flint.fmpz_poly([u(j) for u in row]) for row in cs];i,k=a.degree(),b.degree()
  if not a or not b or (i<m and k<n):vals.append(0);continue
  vals.append(int(a.resultant(b)*(-1)**((m-i)*n)*b.leading_coefficient()**(m-i)*a.leading_coefficient()**(n-k)))
 R=g.interpolate(vals);return R//R.content()
def deflate(R,powers,h8=False):
 small=[Z,Z-2,Z-3,Z-4,3*Z-5,3*Z**2-15*Z+20,9*Z**2-46*Z+60,H3]+([H7,H8] if h8 else [])
 assert len(small)==len(powers)
 for h,n in zip(small,powers):R,rem=divmod(R,h**n);assert not rem
 return R
def small(L,h,dr):
 H=q.KK(flint.fmpq_poly(h));K=H.K;rr=H.gcd(H.raw(g.cv4(M))[0],H.raw(g.cv4(L))[0]);assert len(rr)==dr+1
 if h==H3:assert rr==([-H.one,H.one] if dr==1 else [H.one,-2*H.one,H.one]);return
 assert dr==1
 if h==H7:
  v=lambda f:K.tr([(K.rem(a,rr)+[H.zero])[0] for a in H.raw(g.cv4(f))]);assert H.gcd(v(A),v(U[0]))==[H.zero,H.one];return
 assert h==H8
 d=s.mo.original_polynomials();v=lambda k:K.tr([(K.rem(a,rr)+[H.zero])[0] for a in H.raw(q.ctx.from_dict(d[k]))]);gt=K.saturate(H.gcd(v('fr'),v('R3')),[H.zero,H.one]);assert len(gt)==1
def regions(res,L,ds):
 p=1009;N=flint.nmod_poly([int(v) for v in res],p);fac=N.factor()[1];assert N.degree()==sum(ds) and sorted((h.degree(),n) for h,n in fac)==[(k,1) for k in ds]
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
  m,l=[spec(g,zero) for g in rc];assert m.degree()==85 or l.degree()==L.degrees()[1]
  r=m.gcd(l);assert r.degree()==1;rv=-r[0]/r[1]
  a,*u=[spec(g,rv) for g in xc];assert a.degree()==2 or u[0].degree()==2
  x=a.gcd(u[0]);assert x.degree()==1;xv=-x[0]/x[1];v=[g(xv) for g in u]
  pw=[[c**n for n in range(19)] for c in v];tot=zero
  for td,cs in s.P.to_dict().items():tot+=reduce(lambda a,b:a*b,[pw[k][td[k]] for k in range(5)],C(int(cs)%p))
  assert tot!=zero

if __name__=='__main__':
 print('quadratic charge coefficient: exact x-norm has four guarded factors and two remaining curves')
 T=projected(L7,1000);assert T.degree()==895;S7=deflate(T,[115,120,70,7,20,45,70,15,5,6],True);assert [(h.degree(),e) for h,e in S7.factor()[1]]==[(205,1)]
 T=projected(L13,2185);assert T.degree()==2000;S13=deflate(T,[333,222,140,18,40,85,140,30]);assert sorted((h.degree(),e) for h,e in S13.factor()[1])==[(320,1),(387,1)]
 print('1001 and 2186 exact padded integral samples: complete z resultants degree 895 and 2000; simple factors 205; 320 and 387',flush=True)
 for L,h,d in [(L7,H3,1),(L13,H3,2),(L7,H7,1),(L7,H8,1)]:small(L,h,d)
 print('two cubic-field branches force r=1; septic forces x=0; octic admits no nonzero original scale',flush=True)
 regions(S7,L7,[1,1,2,18,183]);regions(S13,L13,[2,2,3,4,5,7,11,30,71,73,87,113,299]);print('all 5+13 residue fields with full unit leaders violate the original scale-free shape')
