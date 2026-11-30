"""Source-bound all-embeddings proof of the complete genuine-quintic cubic-star fifth exclusion."""
from local import *
from direct_literal import digest
from pathlib import Path
import json,os
sys.path.append(str(Path(__file__).resolve().parents[1]/'sdirk-eight-pure-cubic-weight-independent-silent-eighth'))
from modular_receipt import assemble,TR
from flint import fmpz
PL=((5023,849),(16033,7664))
TAGS={81:None,27:'falseT',9:'d',12:'H'}
def roots(p):
 fac=nmod_poly([2,-1,-4,1],p).factor()[1];us=sorted((-int(q[0]))%p for q,e in fac);assert fmpz(p).is_prime() and len(us)==3 and all((u**3-4*u*u-u+2)%p==0 and (3*u*u-8*u-1)%p for u in us);return us
def height(fs):
 hs=[outer(fs[i],fs[j],str(i)+'_'+str(j)) for i,j in ((0,1),(1,3))];ns=[ratnorm(z) for z in hs];assert [max(q.degree() for q in z) for z in hs]==[909,962];assert [n.degree() for n in ns]==[2727,2886];m=ns[0].gcd(ns[1]);m=m//m.content();con,fact=m.factor();back=fmpz_poly([con])
 for f,e in fact:back*=f**e
 assert back==m and m.degree()==1413;out=[(list(map(int,f.coeffs())),int(e)) for f,e in fact];out.sort(key=lambda z:(-len(z[0]),-z[0][-1],z[1]));assert sorted((len(a)-1,e) for a,e in out)==sorted([(114,1),(81,1),(17,3),(27,3),(27,3),(6,4),(27,6),(9,6),(9,9),(12,9),(4,144)])
 d2=src()[1]['d2'];v=cc(d2,QP([1]+[0]*5+[1]),3)[0];quart=next(QP(a) for a,e in out if e==144);assert v/v[v.degree()]==quart
 print('original pair heights 909,962; rational norms 2727,2886; primitive gcd 1413',[(len(a)-1,a[-1],e) for a,e in out],flush=True);return out,hs
def gp(a,p):return nmod_poly([int(x)%p for x in a.coeffs()],p)
def key(f):return tuple(map(int,f.coeffs()))
def gate(rows,noms,p):
 piv=next((j for j,(x,d) in enumerate(zip(rows,noms)) if d>0 and x.degree()==d),None);assert piv is not None,('no integral true pivot',noms,[z.degree() for z in rows]);g=reduce(lambda a,b:a.gcd(b),rows);assert g.degree()==0;z=rows[piv]
 for j in range(1,150):
  y=sum((w*pow(j,i,p) for i,w in enumerate(rows)),nmod_poly([],p));r0=0 if y.is_zero() else int(z.resultant(y))
  if r0:break
 assert r0;return int(z.leading_coefficient())*r0%p
def special(ff,m,tt):
 zz,gs,(S,T),W6=src();h=QP(ff);g,aa,bb=for_tz(T,h);assert len(g)==2;p0=-g[0];pc=int(ko([p0],m,tt)[0]);lam=atu(co(T,4,2),h,p0,0);assert len(lam)==2;L=mon(lam,h)
 for j in range(3):assert not pd(atu(co(T,4,j),h,p0,0),L,h)[1]
 known=[]
 for q in (*zz,W6):
  ar=[atu(q,h,p0,j) for j in range(3)];ex=0
  while any(ar) and all(not pd(a,L,h)[1] for a in ar):
   b=[pd(a,L,h)[0] for a in ar];assert all(mul(v,L,h)==old for v,old in zip(b,ar));ar=b;ex+=1
  known.append((ar,ex))
 assert [(max(map(len,a))-1,e) for a,e in known]==[(1,1),(1,1),(1,1),(4,2)]
 print('separate original collinear-T branch: t, unique p; paid λ powers and retained ν grades',tt,pc,[(e,max(map(len,a))-1) for a,e in known],flush=True);return pc,known
def verify(p,v,fs,fac,hs=None,pre=None,extras=None,report=True):
 assert (2*v*v-1)%p==0;us=roots(p);ret={u:{} for u in us};tparents={};bivariates={};union=nmod_poly([1],p)
 for u0 in us:
  zs=[mr(f,p,u0) for f in fs] if pre is None else pre[u0];assert all(z.degrees()==tuple(f.degrees()[i] for i in (1,2,3)) for f,z in zip(fs,zs))
  bivariates[u0]=zs;ths=[uni(zs[i].resultant(zs[j],2),p) for i,j in ((0,1),(1,3),(1,2),(3,4),(2,3),(1,4))];tparents[u0]=ths
  if hs is not None:
   for a,r in zip(hs,ths[:2]):
    val=sum((gp(c,p)*pow(u0,i,p) for i,c in enumerate(a)),nmod_poly([],p));assert val.degree()==max(c.degree() for c in a) and val/val.leading_coefficient()==r/r.leading_coefficient()
  h=reduce(lambda x,y:x.gcd(y),ths);union*=h
  print('full split coefficient place; gcd and complete six-input digests',p,u0,h.degree(),[digest(f) for f in zs],flush=True)
 def add(u,ff,x):
  k=key(ff);assert x%p;ret[u][k]=ret[u].get(k,1)*x%p
 kept=[]
 for f,e in fac:
  qi=nmod_poly(f,p);assert qi.degree()==len(f)-1 and qi.gcd(qi.derivative()).degree()==0;cand=sorted(qi.factor()[1],key=lambda a:(a[0].degree(),key(a[0])));outside=next((a for a,i in cand if not (union%a).is_zero()),None)
  print('original irreducible height degree, leading, multiplicity; split-union degree',qi.degree(),f[-1],e,qi.gcd(union).degree(),flush=True)
  if e==144:assert qi.degree()==4;continue
  if outside is not None:
   for u0 in us:
    w=next(z for z in tparents[u0] if not (z%outside).is_zero());add(u0,outside,int(outside.resultant(w))*int(qi.leading_coefficient()))
  else:
   tt=next((-int(a[0]))%p for a,k in cand if a.degree()==1);kept.append((f,e,tt))
 assert {(len(f)-1,f[-1],e) for f,e,t in kept}=={(81,1,1),(27,205,3),(12,1,9),(9,10,6)}
 for ff,e,tt in kept:
  deg=len(ff)-1;h=QP(ff);tag=TAGS[deg];G,paid=clean(ff,fs,tag) if tag else (None,[]);extra=extras if extras else {}
  if deg==27:g0,alpha=special(ff,p,tt)
  for u0 in us:
   nd=nmod_poly([-tt,1],p);z0,gs,(S,T),W6=src();cp=extra.get((u0,tt)) if extras is not None else None
   ws=[smode(z,p,u0,tt,3) for z in fs];er=pt_6(p,u0,tt)
   if cp is not None:
    assert cp[0]==er;er=cp[0];assert all(uni_p(zz,tt,p)==w for zz,w in zip(bivariates[u0],ws))
   zs=ws+[er];h0=reduce(lambda a,b:a.gcd(b),zs);assert h0.degree()==(0 if deg==81 else 1)
   pp=[ko(q,p,tt) for q in paid];uu=gate(zs+pp,[f.degrees()[3] for f in fs],p);tag2=[]
   if deg==27:
    xs=[sum((ko(a,p,tt)*pow(u0,j,p) for j,a in enumerate(aa)),nmod_poly([],p)) for aa,k in alpha];lev=[max(map(len,aa))-1 for aa,k in alpha]
    raw=[smode(q,p,u0,tt,2,g0) for q in (*z0,W6)]
    if cp is not None:
     actual=[nmod_poly([int(z(g0)) for z in cp[a:b]],p) for a,b in ((1,4),(4,7),(7,10),(10,17))];assert actual==raw;raw=actual
    uu=uu*gate(xs+raw,lev,p)%p;tag2=[z.degree() for z in xs]
   print('covered original-height witness',p,u0,deg,tt,'p gcd before/after paid',h0.degree(),0,'collinear retained grades',tag2,flush=True);add(u0,nd,uu)
 for j,u0 in enumerate(us):
  rs=[(nmod_poly(list(a),p),v) for a,v in sorted(ret[u0].items(),key=lambda a:(len(a[0]),a[0]))];B=reduce(lambda a,b:a*b,(f for f,v in rs),nmod_poly([1],p));assemble(p,B,rs,('primary' if p==5023 else 'control')+str(j),'trueCubicStar')
 return kept
def uni_p(z,t,p):
 d={}
 for (a,b,c),v in z.to_dict().items():assert not b;d[c]=(d.get(c,0)+int(v)*pow(t,a,p))%p
 return nmod_poly([d.get(i,0) for i in range(1+max(d.keys(),default=-1))],p)
def lean():
 name='SDIRK8GenuineMixedQuinticEntireCubicStarEighth';s='''module

public import Init

/-! Original-weight terminal and ordinary mass projections for the complete cubic-star fifth chart. -/
public section
namespace RKCert.Portable.SDIRK8GenuineMixedQuinticEntireCubicStarEighth
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
def radix : Nat := 1 <<< 80
def pack (a : List Nat) : Nat := a.foldr (fun x y => x+radix*y) 0
def gate (p : Nat) (f h u v a : List Nat) : Bool :=
  decide (1<f.length ∧ f.length≤128 ∧ h.length<f.length ∧ u.length<f.length ∧ v.length<f.length ∧ a.length≤256) &&
  [f,h,u,v].all (fun z => z.all (fun k => decide (k<p))) &&
  a.all (fun k => decide (1+p*k<radix)) &&
  decide (256*(p-1)^2<radix) &&
  pack f * pack u + pack h * pack v == 1 + p*pack a
'''
 assert len(TR)==6
 for (p,n,k),ls in sorted(TR.items()):
  for i,z in zip('fhuva',ls):s+='def '+n+i+' : List Nat := ['+', '.join(map(str,z))+']\n'
  s+='theorem '+n+'CubicStarEmpty : gate '+str(p)+' '+' '.join(n+i for i in 'fhuva')+' = true := by decide\n'
 return name,s+'end RKCert.Portable.'+name+'\nend\n'
if __name__=='__main__':
 here=Path(__file__).resolve().parent;emit=os.environ.get('RK8_EMIT')=='1';fs=series(0);fac,hs=height(fs);js=json.dumps(fac,separators=(',',':'))+'\n';f=here/'rational-height-components.json'
 if emit:f.write_text(js)
 else:assert f.read_text()==js
 for p,v in PL:verify(p,v,fs,fac,hs)
 name,s=lean();fp=here.parents[1]/'lean/RKCert/ReviewedNative'/(name+'.lean')
 if emit:fp.write_text(s)
 else:assert fp.read_text()==s
 print('source-bound complete cubic-star height proof: six all-component coordinate-place receipts',flush=True)
