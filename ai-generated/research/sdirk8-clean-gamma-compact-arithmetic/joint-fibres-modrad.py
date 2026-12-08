#!/usr/bin/env python3
"""Complete common S/D3/D2 V fibres, over the exact diagonal radical.

No irreducibility assumption. Each quotient lead must have a checked inverse;
otherwise split the base modulus via a proper gcd. Every fibre gcd is proved
by its Bezout combination and all three exact quotient identities.
"""
import sys,hashlib,json,gzip,base64,time,resource,runpy
from pathlib import Path
P=1031;U=559;start=time.monotonic()
def sha(s):return hashlib.sha256(s).hexdigest()
if 'remainder_tape_b64' not in globals():remainder_tape_b64=Path(sys.argv[4]).read_text().strip()
z=gzip.decompress(base64.b64decode(remainder_tape_b64))
assert sha(z)=='4a8d6fba2c7c51669d0b5f5c9f10ecdc83e4b3930a3091e5c318a388bb4b5186'
data=json.loads(z);rad=data['radical'];assert len(rad)==490 and rad[-1]==1 and rad[0]
assert data['firstRemainders']==['23bae9b795cb4db6a95e12067ee30facaed684ccbb9c7aaf29a3face22bf8c13',
 '2e043c0219c9b41910bcaf2872e3e43400194ec2d98d8dd4d2c34aacba7b1a39']
if 'core' not in globals():
 sp=Path(__file__).with_name('singular-r-support.py')
 fp=Path(__file__).with_name('singular-projective-fibers-v2.py')
 assert sha(sp.read_bytes())=='4412a4dc0f196f77a3d331512217769768a832b64cbeb50d2842678e1349b11c'
 assert sha(fp.read_bytes())=='113b2a196a2548e9b394e55155e51b9fe1e20a5bd172f45fa4f93446a5e019a9'
 saved=sys.argv[:];sys.argv=[str(sp),saved[1],saved[2]]
 support_data=runpy.run_path(str(sp));sys.argv=saved
 defs,marker,_=fp.read_text().partition("\nonly42=");assert marker
 core={'support_data':support_data};exec(compile(defs,str(fp),'exec'),core)
mul=support_data['mul'];gcd=support_data['gcd'];div=support_data['div']
assert gcd(rad,[i*a%P for i,a in enumerate(rad)][1:])==[1]
add=core['add'];conv=core['conv'];trim=core['trim']
s,t=data['lcBezout'];L=data['S'][-1]
assert add(conv(s,L),conv(t,rad))==[1]
assert len(data['S'])==19 and len(L)==43 and len(data['r3'])==len(data['r2'])==18
controls=Path(sys.argv[3])
assert sha(controls.read_bytes())=='f86abe8448d43c7f82aa090061182eececd9314485902e4b4dcbb9861d486738'
regular=next(a for a in json.loads(controls.read_text())if a['p']==P)
assert regular['u']==U and len(regular['ph'])==30 and sum(len(a['f'])-1 for a in regular['ph'])==328
groups=[];left=rad[:]
def enter(kind,f,row=None):
 global left
 f=list(f);h=gcd(rad,f)
 if h==[1]:return
 q,r=div(left,h);assert not r and mul(q,h)==left
 assert gcd(q,h)==[1]
 left=q;groups.append((kind,h,row))
for row in regular['ph']:enter('regular',row['f'],row)
for f in support_data['factors']:enter('singular',f)
assert len(left)==10
# The nine diagonal leftovers are exactly the three vertical cubic factors.
for c,f in [(0,[565,675,284,1]),(1,[904,900,30,1]),(2,[551,229,35,1])]:
 enter('vertical',f,c)
assert left==[1]
prod=[1];degrees={}
for kind,f,row in groups:prod=mul(prod,f);degrees[kind]=degrees.get(kind,0)+len(f)-1
assert prod==rad
print('full disjoint base cover',degrees,'factors',len(groups),flush=True)
E=core['E'];pgcd=core['pgcd'];pd=core['pd'];pm=core['pm'];pe=core['pe']
at_base=core['at_base'];coeffs=core['coeffs']
raw=core['raw'];results=[]
def exact_divides(a,b):
 q,r=pd(a,b);assert not r and pm(q,b)==a
 return q
def remove_linear(H,v,one):
 # Split base modulus if the factor is present at only some diagonal roots.
 k=0
 while len(H)>1:
  val=pe(H,v)
  if val:val.inv();break
  H=exact_divides(H,[-v,one]);k+=1
 return H,k
def fibre(kind,f,row):
 core['install'](f);g=core['g'];one=core['one']
 invg=g.inv();invL=E(L).inv();assert g*invg==1 and E(L)*invL==1
 polys=[trim([E(a)for a in data[key]])for key in ('S','r3','r2')]
 assert len(polys[0])==19
 H,bez=pgcd(polys);assert H and H[-1]==1
 quot=[exact_divides(a,H)for a in polys]
 orig=H[:];counts=[]
 for c in (0,1,2):
  H,k=remove_linear(H,E(c),one);counts.append(k)
 vertical=H[:]
 info=dict(kind=kind,f=f,Vgcd=coeffs(orig),Vbez=[coeffs(a)for a in bez],
  Vquot=[coeffs(a)for a in quot],vertical=counts,gInv=invg.a,leadInv=invL.a)
 if len(H)==1:
  assert H==[one];info.update(paid=True,nonverticalDegree=0)
 elif kind=='regular':
  v=E(row['v']);assert pe(polys[0],v)==0
  vinv=[(v-c).inv().a for c in (0,1,2)]
  H,k=remove_linear(H,v,one)
  info.update(paid=H==[one],nonverticalDegree=len(vertical)-1,rootMultiplicity=k,
    v=v.a,rootUnitInverses=vinv,unpaid=coeffs(H)if H!=[one]else None)
 elif kind=='singular':
  R=[at_base(a)for a in raw];h,rbez=pgcd(R);assert h and h[-1]==1
  rquot=[exact_divides(a,h)for a in R];rh=h[:]
  rvert=[]
  for c in (0,1,2):
   h,k=remove_linear(h,E(c),one);rvert.append(k)
  assert len(h)==2
  v=-h[0];assert all(not pe(a,v)for a in R)
  vinv=[(v-c).inv().a for c in (0,1,2)]
  H,k=remove_linear(H,v,one)
  info.update(paid=H==[one],nonverticalDegree=len(vertical)-1,rootMultiplicity=k,
    v=v.a,rootUnitInverses=vinv,Rgcd=coeffs(rh),Rbez=[coeffs(a)for a in rbez],
    Rquot=[coeffs(a)for a in rquot],Rvertical=rvert,unpaid=coeffs(H)if H!=[one]else None)
 else:
  info.update(paid=False,nonverticalDegree=len(H)-1,unpaid=coeffs(H))
 # Independently recompose the special factors and residual over E.
 rem=H;recomposed=rem
 if 'rootMultiplicity' in info:
  for _ in range(info['rootMultiplicity']):recomposed=pm(recomposed,[-E(info['v']),one])
 for c,k in enumerate(counts):
  for _ in range(k):recomposed=pm(recomposed,[-E(c),one])
 assert recomposed==orig
 print(kind,'degree',len(f)-1,'V gcd degree',len(orig)-1,'vertical',counts,
   'nonvertical',info['nonverticalDegree'],'paid',info['paid'],
   'elapsed',round(time.monotonic()-start,3),flush=True)
 return info
splits=[]
def visit(kind,f,row):
 try:rec=fibre(kind,f,row)
 except ZeroDivisionError as e:
  tag,a=e.args[0];assert tag=='nonunit base'
  h=gcd(f,a);assert 0<len(h)-1<len(f)-1
  q,r=div(f,h);assert not r and mul(q,h)==f and gcd(q,h)==[1]
  splits.append(dict(kind=kind,f=f,split=[h,q],witness=a))
  print('split nonunit lead',kind,len(f)-1,'into',len(h)-1,len(q)-1,flush=True)
  visit(kind,h,row);visit(kind,q,row)
 else:results.append(rec)
for kind,f,row in sorted(groups,key=lambda t:(len(t[1]),t[0],t[1])):visit(kind,f,row)
prod=[1];paid=0;nonvertical={};verticalOnly={}
for r in results:
 prod=mul(prod,r['f'])
 if r['paid']:
  d=len(r['f'])-1;paid+=d
  tab=nonvertical if r['nonverticalDegree'] else verticalOnly
  tab[r['kind']]=tab.get(r['kind'],0)+d
assert prod==rad
b=json.dumps(dict(p=P,u=U,radical=rad,baseDegrees=degrees,splits=splits,fibres=results),
 sort_keys=True,separators=(',',':')).encode()
print('COMPLETE S D3 D2 V FIBRE COVER',paid,'OF',len(rad)-1,'base degrees;',
 'nonvertical',nonvertical,'vertical only',verticalOnly,
 'receipt',sha(b),'bytes',len(b),'elapsed',round(time.monotonic()-start,3),
 'RSS_KB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
if '--emit' in sys.argv:print(b.decode())
if '--capture-tape' in sys.argv:print('FIBRE_TAPE_B64',base64.b64encode(gzip.compress(b,compresslevel=9,mtime=0)).decode())
assert paid==len(rad)-1
