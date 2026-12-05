#!/usr/bin/env python3
from collections import defaultdict
from fractions import Fraction as F
from functools import reduce
from itertools import product
from math import lcm
from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec
import flint
base=Path(__file__).resolve().parent.parent
ss=spec_from_file_location('baseunit',base/'erk12-late-surplus-two-three-inlet-base-unit'/'check.py')
bu=module_from_spec(ss);ss.loader.exec_module(bu)
mo,cover=bu.mo,bu.cover
p=65537;P=cover.P;C=bu.C;w,R,T,X=C.gens();Q=flint.fmpq
q2=[-4,-6,3];q4=[-68,114,87,-144,36];pole4=[2800,-5420,3808,-1173,135];cub=[-12,50,-39,9];nonreal=[20,-15,3]
A4=(-12*X**3+36*X**2+17*X-26)*Q(1,15)
def poly(raw):return sum((int(c)*X**i for i,c in enumerate(raw)),C.constant(0))
def lift(k):return P([-k,1])
def field(h):
 assert h.degree()>0 and h.factor()[1]==[(h,1)]
 return flint.fq_default_ctx(modulus=flint.fmpz_mod_poly_ctx(p)(list(map(int,h))),fq_type='FQ_NMOD')
def cv(v):return int(v.p)%p*pow(int(v.q),-1,p)%p
def crepr(v):return P(list(map(int,v.to_list())))
def checks(h,K,fs):
 ps=[{k:crepr(v) for k,v in f.items()} for f in fs if f]
 return bool(cover.run(h,ps)[1])
def remove_roots(M,target):
 while True:
  d=M.gcd(target)
  if d.degree()<1:return M
  M=M//d
def rd(d,Fq,Y,zero):
 return Fq([d.get((i,0),zero) for i in range(1+max((i for i,j in d),default=-1))])
def pure(f):return all(not j for i,j in f)
def div(gg):return {(i,0):v for i,v in enumerate(gg)}
def filter_base(ds,mod,expected,pole):
 K=field(mod);kg=K.gen();fR=flint.fq_default_poly_ctx(K);y=fR.gen();zero=K.zero();zs=[kg**i for i in range(1+max(f.degrees()[0] for f in ds))];fs=[]
 for f in ds:
  fd=f.to_dict();hi=f.degrees()[2];co={}
  for (i,j,k,l),n in fd.items():
   if pole and k!=hi:continue
   key=(int(j),0 if pole else int(k));co[key]=co.get(key,zero)+cv(n)*zs[int(i)]
  fs.append({k:v for k,v in co.items() if v!=zero})
 roots=reduce(lambda a,b:a.gcd(b),[rd(f,fR,y,zero) for f in fs if f and pure(f)]);assert roots
 target=expected(y,kg,K);off=remove_roots(roots,target)
 if off.degree()>0:assert not checks(mod,K,[*fs,div(off)])
 print('allowed r modulo',list(map(int,mod)),'in',str(target.monic()))
def lift_terms(f,a,b,G):
 # Rational coefficients are kept exact (and reduced modulo the characteristic-zero
 # coefficient-field equation) before any choice of place or any Newton polygons.
 return f.compose(w+a,R+b,T,X)%G
def residue_polys(qs,K):
 al=K.gen();zero=K.zero();fdeg=1+max(int(f.degrees()[3]) for f in qs);ap=[al**i for i in range(max(1,fdeg))]
 vals=[]
 for f in qs:
  co={}
  for (i,j,k,l),v in f.to_dict().items():
   key=(int(i),int(j),int(k));co[key]=co.get(key,zero)+cv(v)*ap[int(l)]
  # Keep residue-zero coefficients: exact nonzero coefficients still occur in the support.
  vals.append(co)
 return vals
def slopes(f,j,zero):
 low={};hull=[]
 for e,v in f.items():
  assert not e[3-j]
  i,k=e[j],e[0]
  if i not in low or k<low[i][0]:low[i]=(k,v)
 for i in sorted(low):
  while len(hull)>=2:
   a,b=hull[-2:]
   if (low[b][0]-low[a][0])*(i-b)>=(low[i][0]-low[b][0])*(b-a):hull.pop()
   else:break
  hull.append(i)
 assert all(low[i][1]!=zero for i in hull)
 return [F(low[a][0]-low[b][0],b-a) for a,b in zip(hull,hull[1:])]
def face(q,rv,tv,zero):
 L=lcm(rv.denominator,tv.denominator);i,j=int(rv*L),int(tv*L);wt=lambda h:L*h[0]+i*h[1]+j*h[2];m=min(wt(h) for h in q);v={}
 for h,n in q.items():
  if wt(h)==m:v[h[1:]]=v.get(h[1:],zero)+n
 d={k:y for k,y in v.items() if y!=zero}
 if not d:return {}
 a=min(k[0] for k in d);b=min(k[1] for k in d);return {(i-a,j-b):v for (i,j),v in d.items()}
def fibre(ds,g,a,b,places,lower=0,tmode='all',survive=None,fixed='guard'):
 G=poly(g);der=G.derivative('x');assert G.gcd(der).total_degree()==0
 # One exact translation can support multiple characteristic-p embeddings.
 qs=[lift_terms(f,a,b,G) for f in ds]
 for pp in places:
  h=P(pp) if isinstance(pp,list) else lift(pp)
  assert P(g)%h==0 and P(g).gcd(P(g).derivative()).degree()==0
  K=field(h);zero=K.zero();vs=residue_polys(qs,K);M,N=vs[:2]
  # R=0 exactly, w not zero: M(a+w,b(w)) contains a lowest pure w power with p-unit coefficient.
  end={i:n for (i,j,k),n in M.items() if not j and not k};assert end and end[min(end)]!=zero
  if fixed in ['rguard','quadratic']:
   # w=0 exactly: a nonzero R in the residue class zero is impossible.
   m0={j:n for (i,j,k),n in M.items() if not i and not k};assert m0 and m0[min(m0)]!=zero
   if fixed=='quadratic':
    # At w=R=0, remove the exact factor T^v from each nonzero specialization,
    # then verify their mod-p gcd. At the all-integral residue under test T!=0.
    fT=flint.fq_default_poly_ctx(K);gcd=fT([])
    for v in vs:
     co={k:n for (i,j,k),n in v.items() if not i and not j}
     if co:
      n0=min(co);gcd=gcd.gcd(fT([co.get(k,zero) for k in range(n0,max(co)+1)]))
    assert gcd.degree()==0
  if fixed=='pole':
   # At w=0 exactly the leading nonzero coefficient of N(a,T) is a unit.
   n0={k:n for (i,j,k),n in N.items() if not i and not j};assert n0[max(n0)]!=zero
  rs=slopes(M,1,zero);ts=slopes(N,2,zero);fR=flint.fq_default_poly_ctx(K);y=fR.gen();rows=[]
  for rv,tv in product(rs,ts):
   if (lower is not None and rv<=lower) or tmode=='pole' and tv>=0 or tmode not in ['all','pole'] and tv not in tmode:continue
   fs=[face(v,rv,tv,zero) for v in vs]
   if not checks(h,K,fs):continue
   assert survive is not None and (rv,tv) in survive,(str(h),rv,tv)
   target=K(cv(Q(survive[rv,tv])));g0=reduce(lambda c,d:c.gcd(d),[rd(f,fR,y,zero) for f in fs if f and pure(f)]);assert g0
   other=remove_roots(g0,y-target)
   assert other.degree()==0 or not checks(h,K,[*fs,div(other)])
   rows.append((rv,tv))
  assert set(rows)==set(survive or {})
  print('centre',str(a),str(b),'place',list(map(int,h)),'exact-r-centre w power',min(end),'nonempty slope pairs',[(str(c),str(d)) for c,d in rows])
def main(ds=None):
 if ds is None:
  ds=[C.from_dict(f.to_dict()) for f in [cover.d['M'],cover.T,cover.d['fr'],cover.d['R3'],mo.ch.pencil(),mo.make()]]
 K0=lambda y,z,K:y-1
 filter_base(ds,lift(1),lambda y,z,K:(y-1)*(2*y*y-4*y-1),False)
 filter_base(ds,lift(2),lambda y,z,K:y-2,False)
 for v in [59229,50301,43394]:filter_base(ds,lift(v),K0,False)
 for v in [40765,24777]:filter_base(ds,lift(v),lambda y,z,K:y-z,False)
 pairs=[(52401,[13138,55520,23082]),(13138,[52401,42457,10019])]
 for v,rr in pairs:filter_base(ds,lift(v),lambda y,z,K:reduce(lambda a,b:a*b,[y-t for t in rr]),False)
 pps=[[2004,41326,1],[5998,57699,1]]
 for pp in pps:filter_base(ds,P(pp),lambda y,z,K:y,True)
 zz=[0,1]
 fibre(ds,zz,1,1,[0])
 fibre(ds,[-1,-4,2],1,X,[[-32769,-2,1]]) # monic X^2-2X-1/2 over F_p
 fibre(ds,zz,2,2,[0])
 fibre(ds,cub,X,1,[59229,50301,43394],fixed='rguard')
 assert 15**2-4*3*20<0
 fibre(ds,nonreal,X,X,[40765,24777],fixed='nonreal')
 # r near a root of one of these two polynomials, and z near its indicated polynomial in r.
 assert (3*(2-X)**2-6*(2-X)-4)%poly(q2)==0 and (3*A4*A4-6*A4-4)%poly(q4)==0
 for A,g,rr,zzs in [(2-X,q2,[13138,52401],[52401,13138]),(A4,q4,[55520,23082,42457,10019],[52401,52401,13138,13138])]:
  for v,zz0 in zip(rr,zzs):assert cv(A(0,0,0,v))==zz0
  fibre(ds,g,A,X,rr,fixed='quadratic')
 # t poles: at z=4 each successive r centre is prescribed by the previous face.
 fibre(ds,zz,4,0,[0],lower=None,tmode='pole',survive={(F(0),F(-1)):8,(F(0),F(-1,2)):8},fixed='pole')
 fibre(ds,zz,4,8,[0],tmode='pole',survive={(F(1),F(-1)):5},fixed='pole')
 fibre(ds,zz,4,8+5*w,[0],lower=1,tmode=[F(-1)],survive={(F(2),F(-1)):Q(9,8)},fixed='pole')
 fibre(ds,zz,4,8+5*w+Q(9,8)*w**2,[0],lower=2,tmode=[F(-1)],fixed='pole')
 fibre(ds,pole4,X,0,pps,tmode='pole',fixed='pole')
 print('All fourteen projective residue neighborhoods over 65537 excluded; no real order-twelve nineteen-stage tableau in this named aligned (2,3) chart.')
if __name__=='__main__':main()
