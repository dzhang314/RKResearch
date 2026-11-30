"""Original coefficient ring K[y,g,s], 2v²=1, in physical chronology (no weights)."""
from flint import fmpq as Q,fmpq_mpoly_ctx,nmod_poly
from functools import lru_cache
from itertools import permutations,combinations
from math import gcd,lcm,prod
R=fmpq_mpoly_ctx.get(('y','g','s','v')); y,g,s,v=R.gens(); O=R.constant(1); Z=O-1; rel=v*v-Q(1,2)
def can(f):return f%rel
def conj(f):return R.from_dict({e:(-c if e[3] else c) for e,c in f.to_dict().items()})
def div(f,z):
 f,z=can(f),can(z);zc=conj(z);q,b=divmod(can(f*zc),can(z*zc));assert not b and can(q*z)==f;return q
def primitive(f):
 cc=f.to_dict().values();den=lcm(*(int(q.q) for q in cc));num=gcd(*(int(q.p)*(den//int(q.q)) for q in cc));return f*den/num
def coef(f,i,n):return R.from_dict({tuple(0 if h==i else a for h,a in enumerate(e)):c for e,c in f.to_dict().items() if e[i]==n})
def det(rows):
 n=len(rows);return can(sum(((-1)**sum(p[i]>p[j] for i,j in combinations(range(n),2))*prod((rows[i][p[i]] for i in range(n)),start=O) for p in permutations(range(n))),Z))
def res(f,z,i,m,n):
 assert f.degrees()[i]<=m and z.degrees()[i]<=n
 return det([[coef(f,i,m-j+k) if k<=j<=k+m else Z for j in range(m+n)] for k in range(n)]+[[coef(z,i,n-j+k) if k<=j<=k+n else Z for j in range(m+n)] for k in range(m)])
def hyp(t):return can(1+t*(-20+t*(90+t*(-140+70*t))))
@lru_cache(None)
def source(star):
 A=2+2*v; B=2-2*v if star else 3+4*v; m=Z if star else (1+6*v)/2
 a=(A-1)/2; b=(B-1-m)/2; ab=can(a*b*(B-A)); sa=can((s-A)*(s-B)); vd=can((B-A)*sa)
 H4=div(-(s**3/3-s*s-(A+B)*(s*s/2-s)+A*B*(s-1)),-4*O/3+2*(A+B)-2*A*B)
 def at(f,i,z):return can(sum((q*prod(((z if h==i else X)**e[h] for h,X in enumerate((y,g,s,v))),start=O) for e,q in f.to_dict().items()),Z))
 assert at(H4,2,A)==a and at(H4,2,B)==b
 def mom(t,h):return [can(t-1-2*h),can(t*t/2-t-2*h),can(t**3/3-t*t-4*h/3)]
 M0,M1,M2=mom(s,H4);u=div(B*M0-M1,B-A);w=can(M0-u);assert can(u*A*A+w*B*B)==M2
 colsA=[hyp(g*A),can(A**3-A**4/4+2*a),a];colsB=[hyp(g*B),can(B**3-B**4/4+2*b+m*A**3),can(b+m*a)]
 cols4=[hyp(g*s),can(s**3-s**4/4+2*H4+u*A**3+w*B**3),can(H4+u*a+w*b)]
 def remainder(t,h,vals):
  return [can(ab*z-h*can(b*(B-t)*aa+a*(t-A)*bb)) for z,aa,bb in zip(vals,colsA,colsB)]
 d=[div(q,sa) for q in remainder(s,H4,cols4)]
 def fifth(H):
  M0,M1,M2=mom(y,H);nodes=(A,B,s);taps=[]
  for i,x in enumerate(nodes):
   u,w=(X for j,X in enumerate(nodes) if j!=i)
   taps.append(can(div(vd,(x-u)*(x-w))*can(M2-(u+w)*M1+u*w*M0)))
  vals=[can(vd*hyp(g*y)),can(vd*(y**3-y**4/4+2*H)+sum((z*x**3 for z,x in zip(taps,nodes)),Z)),can(vd*H+sum((z*x for z,x in zip(taps,(a,b,H4))),Z))]
  return remainder(y,can(vd*H),vals)
 aa=fifth(Z); bb=[can(z-w) for z,w in zip(fifth(O),aa)]; tr=det([d,aa,bb])
 cut=can((y-A)*(y-B)*(y-s)*sa**2);P=primitive(div(tr,cut));assert P.degrees()==(2,4,2,1)
 if star:assert d[1].degrees()[2]==d[2].degrees()[2]==0 and d[1] and d[2]
 else:assert d[1].degrees()[2]==d[2].degrees()[2]==2 and res(d[1],d[2],2,2,2)!=Z
 return P,d,aa,bb
def coefficients(f,i):return [coef(f,i,k) for k in range(f.degrees()[i]+1)]
def spec(f,p,r):
 assert not any(i or k for i,j,k,t in f.to_dict())
 return nmod_poly([sum(int(c.p)*pow(int(c.q),-1,p)*(r if t else 1) for (i,j,k,t),c in f.to_dict().items() if j==l)%p for l in range(f.degrees()[1]+1)],p)
