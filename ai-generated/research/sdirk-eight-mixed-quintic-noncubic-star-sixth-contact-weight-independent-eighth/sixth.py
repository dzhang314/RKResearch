"""Genuine sixth row cannot continue the four-head interpolant on the noncubic fifth phase."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'sdirk-eight-mixed-quintic-noncubic-star-fifth-pivots-weight-independent-eighth'))
from slices import *
from heights2 import outer,ratnorm
from local import cc,smode,ko,hgcd,mon,pd,mul,QP
import json,os
from functools import reduce,lru_cache
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'sdirk-eight-mixed-quintic-two-ordinary-holes-weight-independent-eighth'))
from common import check,assemble,TR
from flint import fmpz_poly
@lru_cache(None)
def alpha():
 fs,rs,cs,g,o=prep();S,T,Hq,F,d,hF,N4,Pi=o;U=t+1;L=X**4-2*U*X**3+Q(9,7)*U**2*X**2-Q(2,7)*U**3*X+U**4/70;e=X*X-4*X+2;l=2*(X-3)*L%e;ap=[co(Hq,4,j) for j in range(4)];A0=rd(ap[0]*(X-1)+ap[1]*(X*X/2-X)+ap[2]*(X**3/3-X*X)+ap[3]*(X**4/4-X**3));A1=rd(-2*ap[0]-2*ap[1]-Q(4,3)*ap[2]+ap[3]*(2*X-2));G=(F-ap[3])*l+4*d*A1;M=(F-ap[3])*L-4*d*A0;K=rd(F*M-G*Hq);w=div(K,N4);assert w.degrees()==(0,12,0,6,0) and rd(w*N4)==K
 print('true sixth interpolation constant Xi grades, support, slope and ordinate X grades',w.degrees(),len(w.to_dict()),G.degrees()[4],M.degrees()[4],flush=True);return w,rs,g
def exact():
 w,rs,g=alpha();hs=[outer(w,z,'sixth'+str(i)) for i,z in enumerate(rs)];assert [max(a.degree() for a in q) for q in hs]==[770,770,802];ns=[ratnorm(q) for q in hs];assert [q.degree() for q in ns]==[2310,2310,2406];m=reduce(lambda x,y:x.gcd(y),ns);m=m//m.content();c,ff=m.factor();b=fmpz_poly([c])
 for f,e in ff:b*=f**e
 assert b==m and m.degree()==666;ff=sorted([(list(map(int,f.coeffs())),e) for f,e in ff],key=lambda a:-len(a[0]));assert [(len(f)-1,f[-1],e) for f,e in ff]==[(12,17,36),(4,1,54),(1,1,18)] and ff[-1][0]==[1,1]
 print('three exact characteristic-zero t grades 770,770,802; rational norm-gcd 666',[(len(f)-1,e) for f,e in ff],flush=True);return ff,hs
def th(a,m):return nmod_poly([int(c)%m for c in a.coeffs()],m)
def sfield(ff):
 w,rs,g=alpha();h=QP(ff);G=cc(w,h,3);assert G;G=mon(G,h);z=G;guard=[]
 for nm,q in g:
  if q.degrees()[0]>0:continue
  d=cc(q,h,3);assert d;k=hgcd(z,d,h);y,rm=pd(z,k,h);assert not rm and mul(k,y,h)==z
  if len(k)>1:guard.append((nm,len(k)-1))
  z=y
 print('original height and sixth degeneracy s grades; true paid factors',h.degree(),len(G)-1,guard,len(z)-1,flush=True);return z
def coord(q,m,t):
 di={}
 for (a,b,c),v in q.to_dict().items():assert not b;di[c]=(di.get(c,0)+int(v)*pow(t,a,m))%m
 return nmod_poly([di.get(j,0) for j in range(1+max(di.keys(),default=-1))],m)
def solve(p,v,fac,hs=None,pre=None):
 from literal_sixth import dg
 w,rs,g=alpha();us=sorted((-int(f[0]))%p for f,e in nmod_poly([2,-1,-4,1],p).factor()[1]);assert len(us)==3;fields=[(ff,sfield(ff)) for ff,e in fac if len(ff)>2]
 for j,u in enumerate(us):
  check(p,v,u);zz=([mr(q,p,u) for q in (w,*rs)] if pre is None else pre[u]);assert all(a.degrees()==tuple(q.degrees()[i] for i in (1,2,3)) for a,q in zip(zz,(w,*rs)));ar=[uni(zz[0].resultant(z,2),p) for z in zz[1:]]
  if hs is not None:
   for a,h in zip(ar,hs):
    sq=sum((th(z,p)*pow(u,k,p) for k,z in enumerate(h)),nmod_poly([],p));assert sq.degree()==max(z.degree() for z in h) and sq/sq.leading_coefficient()==a/a.leading_coefficient()
  print('full split place, source height and complete four-parent digests',p,u,[z.degree() for z in ar],[dg(z) for z in zz],flush=True);rows=[]
  for ff,D in fields:
   q=nmod_poly(ff,p);assert q.degree()==len(ff)-1 and q.gcd(q.derivative()).degree()==0;tt=min((-int(f[0]))%p for f,e in q.factor()[1] if f.degree()==1);d=ko(D,p,tt);assert d.degree()==len(D)-1 and d.leading_coefficient()==1;ws=[coord(z,p,tt) for z in zz[1:]];assert ws==[smode(z,p,u,tt,3) for z in rs];H=reduce(lambda a,b:a.gcd(b),[d]+ws);assert H.degree()==0;v0=0
   for a in range(1,64):
    z=sum((pow(a,k,p)*q for k,q in enumerate(ws)),nmod_poly([],p))
    if not z.is_zero():v0=int(d.resultant(z))
    if v0:break
   assert v0;rows.append((nmod_poly([-tt,1],p),v0*int(q.leading_coefficient())%p));print('complete original height at one place, true s-grade, joint gcd',q.degree(),tt,d.degree(),H.degree(),flush=True)
  base=reduce(lambda a,b:a*b,(z for z,unit in rows),nmod_poly([1],p));assemble(p,base,rows,('primary' if p==977 else 'control')+str(j),'sixthHeadNoncontact')
