"""Original terminal fields, real and nonreal alike: guarded division, alternative ratio, and residual cells."""
from nc_full_cardinals import *
from local import cc,smode,ko,hgcd,mon,pd,mul,QP,tr,atu
from functools import reduce
from collections import defaultdict
from hashlib import sha256
import json,os
sys.path.append(str(Path(__file__).resolve().parents[1]/'sdirk-eight-mixed-quintic-two-ordinary-holes-weight-independent-eighth'))
from common import check,assemble,TR
def key(cf,e):return len(cf)-1,e,cf[1]%997
def roots(f):
 return sorted(int(a) for a,e in f.roots())
def sAt(z,m,t):
 a={}
 for (j,i,s),v in z.to_dict().items():
  assert not i;a[s]=(a.get(s,0)+int(v)*pow(t,j,m))%m
 return nmod_poly([a.get(j,0) for j in range(1+max(a.keys(),default=-1))],m)
def rAt(z,m,t,s):
 q={}
 for (i,j,k),v in z.to_dict().items():q[j]=(q.get(j,0)+int(v)*pow(t,i,m)*pow(s,k,m))%m
 return nmod_poly([q.get(j,0) for j in range(1+max(q.keys(),default=-1))],m)
@lru_cache(None)
def elems():
 fs,rs,cs,g,o=prep();ms,mm,gg=massfull();return fs,ms[:2]+[ms[3]]+rs,dict(gg),o
def igcd(xs,h):
 g=xs[0]
 for z in xs[1:]:g=hgcd(g,z,h)
 return mon(g,h) if g else []
def jointpay(co0,gg,h):
 aa=co0;es=[]
 while any(aa):
  if len(gg)==1:break
  if len(gg)==2:g=gg if all(not pv(v,-gg[0],h) for v in aa) else [QP([1])]
  else:g=igcd([gg]+[pd(v,gg,h)[1] for v in aa if v],h)
  if len(g)<=1:break
  oo=[]
  for a in aa:
   if not a:oo.append([]);continue
   z,r=pd(a,g,h);assert not r and mul(z,g,h)==a;oo.append(z)
  aa=oo;es.append(g)
 return aa,es
def val3(arr,pp,tt,uv):
 return sum((ko(a,pp,tt)*pow(uv,j,pp) for j,a in enumerate(arr)),nmod_poly([],pp))
def pv(a,x,h):
 w=QP([])
 for v in reversed(a):w=(w*x+v)%h
 return w
def tlinear(h,other=None):
 s=p;y=(3*s-1)/2;U=t+1;L=X**4-2*U*X**3+Q(9,7)*U**2*X**2-Q(2,7)*U**3*X+U**4/70;C=X**3-Q(3,2)*U*X**2+Q(3,5)*U**2*X-U**3/20;E=X**2-4*X+2
 a,b=[co(L%E,4,i) for i in (0,1)];c,d=[co(C%E,4,i) for i in (0,1)];de=a*(a+4*b)+2*b*b;P=-(a+4*b)*c-2*b*d+(b*c-a*d)*X;q=div(P*L+de*C,E);assert cc(de,h,3);return igcd([cc(at(q,s),h,3),cc(at(q,y) if other is None else other,h,3)],h)
def trans(z,hx,of,dy,guards):
 k=z.degrees()[2];den=1;v=co(z,2,k);rr=rd(r*hx-of)
 for j in range(k-1,-1,-1):
  den=rd(den*dy);v=rd(v*rr+co(z,2,j)*den)
 q,ee=pay(v,guards);print('recentered actual shape grade and original removed units',k,ee,q.degrees(),len(q.to_dict()),flush=True);return q
@lru_cache(None)
def alt():
 fs,AA,gg,(S,T,Hq,F,d,hF,N4,Pi)=elems();s=p;y=(3*s-1)/2;U=t+1;C=X**3-Q(3,2)*U*X**2+Q(3,5)*U**2*X-U**3/20;E=X**2-4*X+2;H=(6-18*X+9*X**2-X**3)/8;lC=2*(X-3)*C%E;w=div(C-H*lC,E);V=gg['V'];wyf=rd(F*at(w,y)-at(lC,y)*V*(y-s));D=rd(d*gg['C0']);guards=[(x,gg[x]) for x in ('hF','ds','C0','Hs','s-y','Ef')];return [trans(z,hF,wyf,D,guards) for z in fs]

# Each entry selects two degree-one places of the original irreducible height field.
PL={(4, 12, 634): [(977, 242), (2711, 24)], (4, 66, 461): [(977, 831), (2711, 1509)], (6, 14, 677): [(977, 381), (2711, 474)], (8, 12, 277): [(977, 340), (2711, 1844)], (12, 9, 341): [(977, 152), (5023, 1131)], (12, 48, 846): [(977, 110), (2711, 476)], (30, 3, 449): [(977, 497), (2711, 15)], (30, 6, 302): [(977, 94), (2711, 2625)], (39, 3, 673): [(977, 713), (2711, 2256)], (46, 3, 558): [(977, 598), (2711, 544)], (66, 1, 209): [(977, 372), (2711, 1105)], (81, 1, 109): [(977, 325), (5023, 455)], (108, 1, 406): [(977, 369), (5023, 2670)], (198, 1, 914): [(977, 156), (2711, 36)], (414, 1, 32): [(2711, 255), (5023, 743)], (414, 1, 595): [(977, 419), (2711, 336)], (825, 1, 567): [(977, 301), (2711, 313)]}
TAGS={(4,12):['s-y'],(4,66):[],(8,12):['E(y)','Ef'],(12,9):['Hs','hF'],(12,48):['V','Ef'],(30,6):['ds'],(39,3):['Ef'],(30,3):['Tlinear']}
@lru_cache(None)
def original(cf,e):
 h=QP(list(cf));F,AA,G,o=elems();k=len(cf)-1,e;D=[QP([1])];Qe=[];lamrest=None;sp0=None;lam=None
 if k==(30,3):
  D=tlinear(h);assert len(D)==2;sp0=-D[0];T=o[1];A=atu(co(T,4,2),h,sp0,0);assert len(A)==2 and not any(atu(co(T,4,2),h,sp0,i) for i in (1,2));lam=mon(A,h)
  for z in range(3):
   x=atu(co(T,4,z),h,sp0,0);q,r0=pd(x,lam,h);assert not r0 and mul(q,lam,h)==x
  lamrest=[]
  for f in F:
   x,ex=jointpay([atu(f,h,sp0,i) for i in range(3)],lam,h);lamrest.append((x,len(ex)))
  assert [k for x,k in lamrest]==[1,1,1,2];print('original true quadratic-leading compensation grades 30',[(max(map(len,x))-1,j) for x,j in lamrest],flush=True)
 elif k==(39,3):
  D=tlinear(h,G['Ef']);assert len(D)==2
 elif TAGS.get(k,[]):
  D=igcd([cc(G[n],h,3) for n in TAGS[k]],h);assert len(D)>1
 for z in AA[:(3 if k==(12,48) else 2)]:
  x=[cc(z,h,3,i) for i in range(3)];zz,ee=jointpay(x,D,h);Qe.append((zz,ee))
 print('original s-field true base cut and removed factors',k,len(D)-1,[(max(map(len,x))-1,[len(a)-1 for a in z]) for x,z in Qe],flush=True)
 return D,Qe,sp0,lam,lamrest
def boxn(rows,grades):
 m=rows[0].modulus();ip=next((i for i,v in enumerate(rows) if v.degree()==grades[i] and v.degree()>0),None);assert ip is not None,('no-leading-unit',grades,[z.degree() for z in rows]);d=reduce(lambda a,b:a.gcd(b),rows);assert not d.is_zero();Q=[a//d for a in rows];assert all(a*d==b for a,b in zip(Q,rows))
 for j in range(1,100):
  v=sum((q*pow(j,i,m) for i,q in enumerate(Q)),nmod_poly([],m));z=(int(Q[ip][0]) if Q[ip].degree()==0 else (0 if v.is_zero() else int(Q[ip].resultant(v))))
  if z:break
 assert z;return d,z*int(rows[ip].leading_coefficient())%m
def prime_data(m):
 U=roots(nmod_poly([2,-1,-4,1],m));V=roots(nmod_poly([-1,0,2],m));assert len(U)==3 and len(V)==2
 for u0 in U:check(m,V[0],u0)
 return U,V[0]
def sol(cases,literal=None):
 F,AA,G,o=elems();Z=alt();Gprev=[a.degrees()[2] for a in F];Galt=[a.degrees()[2] for a in Z];assert Gprev==Galt==[2,2,2,6];grade=[q.degrees()[3] for q in AA];SLOTS=defaultdict(dict);counts={}
 for h0 in cases:
  k=tuple(h0['key']);dr,e,_=k;k2=k[:2];cf=h0.get('original');h=QP(cf) if cf else None
  if k2 in TAGS:D,Qe,sp0,lam,lamrest=original(tuple(cf),e)
  for mm,tt in PL[k]:
   m=int(mm);us,v=prime_data(m);fi=nmod_poly(h0['images'][str(m)],m);assert fi.degree()==dr and int(fi(tt))==0 and fi.gcd(fi.derivative()).degree()==0
   for ui,u0 in enumerate(us):
    sym=[smode(a,m,u0,tt,3) for a in AA];rq=(literal(m,v if ui%2==0 else -v,u0,tt) if literal else None)
    if rq is not None:assert sym==rq[:6];sym=rq[:6]
    sc=int(fi.leading_coefficient())*int(fi.derivative()(tt))%m;rem=[]
    if k2 in TAGS:
     # Rejoin every compensated coefficient at the selected place before using direct data.
     dks=ko(D,m,tt);assert dks.degree()==len(D)-1;paid=[];gr=[]
     for j,(xx,powers) in enumerate(Qe):
      w=val3(xx,m,tt,u0);back=w
      for g0 in powers:
       g1=ko(g0,m,tt);assert g1.degree()==len(g0)-1;back*=g1
      assert back==sym[j];paid.append(w);gr.append(max(map(len,xx))-1)
     ds,uz=boxn(paid,gr);assert ds.degree()==0;sc=sc*uz%m
     if k2==(30,3):
      ss=int(ko([sp0],m,tt)[0]);v0=ko(lam,m,tt);assert v0.degree()==1;rr=[]
      for j,(xx,ex) in enumerate(lamrest):
       z=val3(xx,m,tt,u0);raw=smode(F[j],m,u0,tt,2,ss)
       if rq is not None:assert raw==nmod_poly([a(ss) for a in rq[6:22][(0,3,6,9)[j]:(3,6,9,16)[j]]],m)
       assert (raw-z*v0**ex).is_zero();rr.append(z)
      d2,b0=boxn(rr,[max(map(len,xx))-1 for xx,j in lamrest]);assert d2.degree()==0;sc=sc*b0%m
    else:
     ds,z=boxn(sym,grade);sc=sc*z%m;assert ds.degree()==0 or k2 in ((81,1),(198,1))
     for sf,ex in ds.factor()[1]:
      assert sf.degree()==1;ss=(-int(sf[0]))%m;src=F if dr==81 else Z;rr=[smode(q,m,u0,tt,2,ss) for q in src];rem.append((ss,ex,[q.degree() for q in rr]))
      if rq is not None:
       lo=6 if dr==81 else 22;zz=rq[lo:lo+16];assert len(zz)==16 and rr==[nmod_poly([a(ss) for a in zz[i:j]],m) for i,j in ((0,3),(3,6),(6,9),(9,16))]
      dd,b0=boxn(rr,Gprev);assert dd.degree()==0;sc=sc*b0%m
    assert sc;z=SLOTS[m,ui];z[tt]=z.get(tt,1)*sc%m;print('original irreducible, selected t and cubic place, compensated s, actual remaining ratio tests',k,m,tt,u0,ds.degree(),rem,flush=True)
 for (m,ui),z in sorted(SLOTS.items()):
  ls=[(nmod_poly([-tt,1],m),v) for tt,v in sorted(z.items())];P=nmod_poly([1],m)
  for f,v in ls:P*=f
  assemble(m,P,ls,'place'+str(m)+'Suffix'+str(ui),'trueNoncubicEntire')
