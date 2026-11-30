"""Full physical fifth-pivot-loss and degree-at-most-two four-head interpolant exclusions."""
from sfiber import *
import literal_pivots as li
from pathlib import Path
import sys,json,os
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'sdirk-eight-mixed-quintic-two-ordinary-holes-weight-independent-eighth'))
from common import field,box,check,assemble,TR
from flint import fmpz
PL=((977,106),(2711,972))
def su(p):
 f=nmod_poly([2,-1,-4,1],p);z=sorted((-int(a[0]))%p for a,e in f.factor()[1]);assert len(z)==3 and all(f(u)==0 for u in z);return z
def sturm(cs):
 f=QP(cs);a=[f,f.derivative()]
 while a[-1].degree()>0:
  g=-(a[-2]%a[-1]);assert g;a.append(g)
 def C(n):
  z=[(1 if x[x.degree()]>0 else -1)*((-1)**x.degree() if n else 1) for x in a];return sum(x!=y for x,y in zip(z,z[1:]))
 return C(True)-C(False)
def exact():
 fs,rs,cs,g,o=prep();H=[];fact=[]
 for i,c in enumerate(cs):
  hs=[rd(c.resultant(r,3)) for r in rs];ns=[nf(h) for h in hs if h];dgs=[h.degrees()[1] for h in hs];assert dgs==([319,319,-1] if i==0 else [315,315,326]);assert [n.degree() for n in ns]==[3*j for j in dgs if j>=0];z=ns[0]
  for n in ns[1:]:z=z.gcd(n)
  assert z.degree()==(453,312)[i];con,ff=z.factor();back=fmpz_poly([con])
  for f,e in ff:back*=f**e
  assert back==z;ls=sorted([(list(map(int,f.coeffs())),int(e)) for f,e in ff],key=lambda v:(-len(v[0]),v[1]));print('exact source t grades, norm gcd, rational height (degree,lead,mult,real roots)',i,dgs,z.degree(),[(len(c)-1,c[-1],e,sturm(c)) for c,e in ls],flush=True);H.append(hs);fact.append(ls)
 return H,fact
def fixed_grades(i):
 fs,rs,cs,gs,oo=prep();out=[]
 for z in fs:
  g=z.degrees()[2]
  while g>=0:
   w=co(z,2,g);q,r0=divmod(w,cs[i])
   if r0:break
   assert rd(q*cs[i])==w;g-=1
  out.append(g)
 print('true ν grade caps after original chronological cut',i,out,flush=True);assert out==([2,1,1,4] if i==0 else [2,2,2,6]);return out
def fold(a):
 r=a[0]
 for q in a[1:]:r=r.gcd(q)
 return r
def evalpoly(poly,x,K):
 y=K(0)
 for r in reversed(poly.coeffs()):y=y*x+K(int(r))
 return y
def cutN(z,m,u,tt,x,K,P):
 d={}
 for (i,j,r,s,h),a in z.to_dict().items():
  assert not h;sc=pow(u,i,m)*pow(tt,j,m)*int(a.p)*pow(int(a.q),-1,m)%m;d[r]=d.get(r,K(0))+K(sc)*x**s
 return P([d.get(i,K(0)) for i in range(1+max(d.keys(),default=-1))])
def unit(c,ws,m):
 h=fold([c]+ws);a=[x//h for x in [c]+ws];assert all(x*h==y for x,y in zip(a,[c]+ws));z=a[0];ans=0
 for j in range(1,100):
  w=sum((q*pow(j,i,m) for i,q in enumerate(a)),nmod_poly([],m));ans=int(z[0]) if z.degree()==0 else (0 if w.is_zero() else int(z.resultant(w)))
  if ans:break
 assert ans;return h,ans*int(c.leading_coefficient())%m
def ct(z,m,t):
 a={}
 for (k,r,s),v in z.to_dict().items():assert not r;a[s]=(a.get(s,0)+pow(t,k,m)*int(v))%m
 return nmod_poly([a.get(j,0) for j in range(1+max(a.keys(),default=-1))],m)
def solve(m,v,fac,H=None,pre=None,direct=False):
 fs,rs,cs,gs,oo=prep();us=su(m);alls={};J={}
 for u in us:
  check(m,v,u);Z=[mr(z,m,u) for z in cs+rs] if pre is None else pre[u];assert all(w.degrees()==tuple(z.degrees()[k] for k in (1,2,3)) for w,z in zip(Z,cs+rs));alls[u]=Z;h=[[uni(Z[i].resultant(y,2),m) for y in Z[2:]] for i in (0,1)];J[u]=h
  if H is not None:
   for hh,zz in zip(h,H):assert hh==[uni(mr(z,m,u),m) if z else nmod_poly([],m) for z in zz]
  print('two original cut, three full coefficient parent digests',m,u,[li.dg(z) for z in Z],flush=True)
 for i,ff in enumerate(fac):
  ns=fixed_grades(i);slots={u:{} for u in us}
  for f,e in ff:
   h=QP(f);qi=nmod_poly(f,m);assert qi.degree()==len(f)-1 and qi.gcd(qi.derivative()).degree()==0;tt=min((-int(q[0]))%m for q,j in qi.factor()[1] if q.degree()==1);D,G=comp(i,f);assert D and D[-1]==1;d=ko(D,m,tt);assert d.degree()==len(D)-1 and d.leading_coefficient()==1
   for u in us:
    z=alls[u];qval=[ct(q,m,tt) for q in z[2:]];assert qval==[smode(q,m,u,tt,3) for q in rs];g,su0=unit(d,qval,m);su0=su0*int(qi.leading_coefficient())%m;ls=[]
    for sf,k in g.factor()[1]:
     K,P,sp=field(sf,m);vq=[cutN(q,m,u,tt,sp,K,P) for q in fs]
     if direct:
      vv=v if (us.index(u)%2==0) else -v;vec=li.solve(m,vv,u,tt,True);assert len(vec)==16;qq=[P([evalpoly(z,sp,K) for z in vec[a:b]]) for a,b in ((0,3),(3,6),(6,9),(9,16))];assert qq==vq;vq=qq
     gg,un=box(K,P,vq,ns);assert gg.degree()==0;su0=su0*int(un.norm())%m;ls.append((sf.degree(),k,[z.degree() for z in vq]))
    assert su0;slots[u][tt]=slots[u].get(tt,1)*su0%m;print('complete physical cut, rational t component, coefficient place, s gcd, ν exclusions',i,h.degree(),tt,u,g.degree(),ls,flush=True)
  for j,u in enumerate(us):
   ds=[(nmod_poly([-t,1],m),v) for t,v in sorted(slots[u].items())];B=nmod_poly([1],m)
   for f,v0 in ds:B*=f
   assemble(m,B,ds,('primary' if m==977 else 'control')+str(j)+('Fifth' if i==0 else 'Quadratic'),'trueNoncubicPivot')
def lean():
 name='SDIRK8GenuineMixedQuinticNoncubicStarFifthPivots';s='''module

public import Init

/-! Complete original-weight noncubic fifth-pivot and quadratic head-interpolant height witnesses. -/
public section
namespace RKCert.Portable.SDIRK8GenuineMixedQuinticNoncubicStarFifthPivots
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
def radix : Nat := 1 <<< 80
def pack (a : List Nat) : Nat := a.foldr (fun x y => x+radix*y) 0
def gate (p : Nat) (f h u v a : List Nat) : Bool :=
  decide (1<f.length ∧ f.length≤16 ∧ h.length<f.length ∧ u.length<f.length ∧ v.length<f.length ∧ a.length≤32) &&
  [f,h,u,v].all (fun z => z.all (fun k => decide (k<p))) &&
  a.all (fun k => decide (1+p*k<radix)) &&
  decide (32*(p-1)^2<radix) &&
  pack f * pack u + pack h * pack v == 1 + p*pack a
'''
 assert len(TR)==12
 for (p,n,k),ls in sorted(TR.items()):
  for i,z in zip('fhuva',ls):s+='def '+n+i+' : List Nat := ['+', '.join(map(str,z))+']\n'
  s+='theorem '+n+'Empty : gate '+str(p)+' '+' '.join(n+i for i in 'fhuva')+' = true := by decide\n'
 return name,s+'end RKCert.Portable.'+name+'\nend\n'
if __name__=='__main__':
 here=Path(__file__).resolve().parent;emit=os.environ.get('RK8_EMIT')=='1';hh,ff=exact();f=here/'rational-height-components.json';js=json.dumps(ff,separators=(',',':'))+'\n'
 if emit:f.write_text(js)
 else:assert f.read_text()==js
 for m,v in PL:solve(m,v,ff,hh)
 name,data=lean();fp=here.parents[1]/'lean/RKCert/ReviewedNative'/(name+'.lean')
 if emit:fp.write_text(data)
 else:assert fp.read_text()==data
 print('twelve complete original-weight noncubic-star fifth-sector coefficient receipts',flush=True)
