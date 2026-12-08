#!/usr/bin/env python3
"""Supplemental infinity-chart coverage for the nine exact singular fibres.
Only previously rejected infinity charts are strengthened to units or a
joint Bezout identity, with the pinned arithmetic graph unchanged.
"""
import sys,hashlib,json,time,resource
from pathlib import Path
start=time.monotonic()
def sha(s):return hashlib.sha256(s).hexdigest()
if 'support_source' not in globals():
 support_source=Path(__file__).with_name('singular-r-support.py').read_text()
if 'fibre_source' not in globals():
 fibre_source=Path(__file__).with_name('singular-projective-fibers-v2.py').read_text()
assert sha(support_source.encode())=='4412a4dc0f196f77a3d331512217769768a832b64cbeb50d2842678e1349b11c'
assert sha(fibre_source.encode())=='113b2a196a2548e9b394e55155e51b9fe1e20a5bd172f45fa4f93446a5e019a9'
saved=sys.argv[:];sys.argv=['singular-r-support.py',saved[1],saved[2]]
support_data={};exec(compile(support_source,'singular-r-support.py','exec'),support_data)
sys.argv=saved
defs,marker,_=fibre_source.partition("\nonly42=");assert marker
needle='  if any(a*d-b*c for (a,b),(c,d)in combinations(eq,2)):return False'
replacement='  mm=[a*d-b*c for (a,b),(c,d)in combinations(eq,2)]\n  if not A[1]: _record_infinity(mm)\n  if any(mm):return False'
assert defs.count(needle)==1
core={'support_data':support_data}
records=[];seen={}
def egcd(a,b):
 A=a[:];B=b[:];s,t=[1],[];u,v=[],[1]
 while b:
  q,r=core['div'](a,b)
  assert core['add'](core['conv'](q,b),r)==a
  a,b=b,r
  s,t=t,core['sub'](s,core['conv'](q,t))
  u,v=v,core['sub'](u,core['conv'](q,v))
 if a:
  k=pow(a[-1],-1,1031)
  a,s,u=map(lambda z:core['scale'](z,k),(a,s,u))
 assert core['add'](core['conv'](s,A),core['conv'](u,B))==a
 return a,s,u
def record(ms):
 f=core['MOD'][:];key=tuple(f)
 i=seen.get(key,0);seen[key]=i+1
 info=dict(f=f,chart='fourth' if i==0 else 'limiting T',minorCount=len(ms))
 assert all(isinstance(m,core['E'])for m in ms)
 if not any(ms):
  info['status']='accepted existing infinity'
 else:
  info['status']='unpaid'
  for j,m in enumerate(ms):
   if not m:continue
   try:inv=m.inv()
   except ZeroDivisionError:continue
   assert m*inv==1
   info.update(status='unit',minorIndex=j,minor=m.a,inverse=inv.a)
   break
  if info['status']=='unpaid':
   G=f[:];a=[1];cs=[]
   for m in ms:
    G,s,t=egcd(G,m.a)
    a=core['conv'](s,a);cs=[core['conv'](s,c)for c in cs]+[t]
   q=core['conv'](a,f)
   for c,m in zip(cs,ms):q=core['add'](q,core['conv'](c,m.a))
   assert q==G
   info.update(status='joint Bezout'if G==[1]else 'unpaid factor',gcd=G,
               minors=[m.a for m in ms],baseMultiplier=a,minorMultipliers=cs)
 records.append(info)
 print('infinity',len(f)-1,info['chart'],info['status'],flush=True)
core['_record_infinity']=record
exec(compile(defs.replace(needle,replacement),'singular-projective-fibres-infinity-supplement','exec'),core)
rs=[core['replay'](f)for f in sorted(support_data['factors'],key=lambda f:(len(f),f))]
assert len(rs)==9 and sum(len(r['f'])-1 for r in rs)==222
assert all(d['status']=='paid'for r in rs for d in r['directions'])
assert len(seen)==9 and all(n in (1,2)for n in seen.values())
result=dict(p=1031,orientation=559,baseDegrees=222,
 counts={k:sum(r['status']==k for r in records)for k in ('unit','joint Bezout','accepted existing infinity','unpaid factor')},
 charts=records)
tape=json.dumps(result,sort_keys=True,separators=(',',':')).encode()
print('INFINITY SUPPLEMENT',result['counts'],'receipt',sha(tape),'bytes',len(tape),
      'elapsed',round(time.monotonic()-start,3),'RSS_KB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
if '--emit' in sys.argv:print(tape.decode())
assert result['counts']['unpaid factor']==0
