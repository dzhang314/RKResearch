#!/usr/bin/env python3
"""Ordinary-first-three tests at the archived regular nonvertical fibres.

This is pointwise exact arithmetic, not a proof of the archived global
646-degree projection support. All polynomial quotient inverses used
by the tests are independently multiplied back to one.
"""
import sys,time,hashlib,json,runpy,re,resource
from pathlib import Path
from ast import literal_eval
from itertools import combinations
P=1031;U=559
start=time.monotonic()
if 'core' not in globals():
 sp=Path(__file__).with_name('singular-r-support.py')
 fp=Path(__file__).with_name('singular-projective-fibers-v2.py')
 assert hashlib.sha256(sp.read_bytes()).hexdigest()=='4412a4dc0f196f77a3d331512217769768a832b64cbeb50d2842678e1349b11c'
 assert hashlib.sha256(fp.read_bytes()).hexdigest()=='113b2a196a2548e9b394e55155e51b9fe1e20a5bd172f45fa4f93446a5e019a9'
 saved=sys.argv[:];sys.argv=[str(sp),saved[1],saved[2]]
 support_data=runpy.run_path(str(sp));sys.argv=saved
 # Reuse the exact existing definitions, not its singular-fibre loop.
 defs,marker,_=fp.read_text().partition("\nonly42=");assert marker
 core={'support_data':support_data};exec(compile(defs,str(fp),'exec'),core)
R=Path(sys.argv[1]);controls=Path(sys.argv[3])
assert hashlib.sha256(controls.read_bytes()).hexdigest()=='f86abe8448d43c7f82aa090061182eececd9314485902e4b4dcbb9861d486738'
data=next(x for x in json.loads(controls.read_text())if x['p']==P)
assert data['u']==U and len(data['ph'])==30 and sum(len(x['f'])-1 for x in data['ph'])==328
# Read the actual tensor convention S = sum_j (UV)^j sum_k
# (U+V)^k sum_i P[j,k,i] g^i. This is a point check only.
PINS=["e450c36a068fb4bef968f4335fa045025f123cb6733e93dc1dcaf9b2344dfc6a","3d2d34022ebc45d4d842039f1d6b26e2e572d47914127fdedcd25de059ed6f7a","d1da8ad9b5dd2d190d3096b262b4e9cfec01f65b7111ea652d09229300eb3f9b","9a0d953572b881c2e0ef69f131178bba8d37c8bc4ee462a582c2736d877e2e04","fff1fd8ff966fbea821e180704033c2b8ab200120e549435dd896b0c0bf3315a","8114d3ec2ba15a318b6708b87fc7bfda882e2c4d373d72a5406079a87ac7fa90","797ba4171acded642d1ba1d2243f6a61e4a7c113edde0929b70057bfd22e90aa","7accf3df20fbe0838d322425fb9b81f9c93496e2a0e374c6f929e95dca1b4ff9","a027e6720d1b5e2e9fc13d30c3ac7df0edc574d23ed1b1d8a725ea43238133fd","5d6a9b68b4d05dfa5372b8128a205f7993b7ea5b77463cd12e2be70ec5854a6e","b5342c30040822715fea24a6edbed28b12ecffb26739192f9ecbb0639ca15fc0","7b4735bce4387d2b41f63761e0d5c761633426f6fcaeee4c2e38c7bf673bb20f","416a90e3e8ac4f80f379b7296740282ccc67b225af7f715bff5edfd52090b4c8","0d33139973989e168e66cd6dac4fe9ce0e8b6be3e917dda1ec0553625ed66dc3","7897ef30fdb63cf2d2d6b8acc70ed611ef81da211b3b71015fcec9f722bd92bf","05050ba16a8128b6ef2aba1fa8e92f2e552a7f2bd02ac01dae795405c85bcc93","700a1fb652fd113e878c737648aa114307b74a6f4f577bff38ecae8af67f30a3","3d421460eeb45f4586a8dc2693aaf1a169b19a80b0c37d3c5a58ca22432da343","0ff4106abef02ca7895b17e6b67d7088953d00c3c515e8ae71f637255b3bcea8"]
rows=[]
for j,pin in enumerate(PINS):
 p=R/f'SDIRK8ValuationClockP{j:02}.lean'
 assert hashlib.sha256(p.read_bytes()).hexdigest()==pin
 rows.append(literal_eval(re.search(rf'def q{j}\s*:\s*List ZP\s*:=\s*(\[.*?\])\s*\n\s*end\s',p.read_text(),re.S)[1]))
E=core['E'];at_base=core['at_base'];pe=core['pe'];isunit=core['isunit'];raw=core['raw']
def horner(c,x):
 z=0
 for a in reversed(c):z=a+x*z
 return z
def S(g,u,v):
 return horner([horner([horner(p,g)for p in t],u+v)for t in rows],u*v)
def pairset(B,K,T,side):
 cs=[]
 for i,j in ((0,0),(0,1),(1,0),(1,1)):
  def val(M):return T[0][i]*M[1][j]-T[1][i]*M[0][j]if side==0 else T[i][0]*M[j][1]-T[i][1]*M[j][0]
  a,b=val(K),val(B)
  if isunit(a)or isunit(b):cs.append((a,b))
 return cs
results=[]
for row in sorted(data['ph'],key=lambda r:(len(r['f']),r['f'])):
 f=row['f'];core['install'](f);g=core['g'];u=E(U);v=E(row['v'])
 assert not S(g,u,v)
 assert all(isunit(x)for x in (g,v,v-1,v-2,u,u-1,u-2))
 r0,r1,r2,r3=[pe(at_base(a),v)for a in raw]
 du=u**3*(u-1)**2*(u-2);dv=v**3*(v-1)**2*(v-2)
 a=g*(3-u);d=g*(3-v);s1=g*du*r1;s2=g*dv*r2;s3=g*g*du*dv*r3
 q=[r0,s1+a*r0,s2+d*r0,s3+d*s1+a*s2+a*d*r0]
 assert not (q[0]*q[3]-q[1]*q[2])
 assert any(isunit(x)for x in q)
 A=next(p for p in [(q[1],q[0]),(q[3],q[2])]if any(isunit(x)for x in p))
 D=next(p for p in [(q[2],q[0]),(q[3],q[1])]if any(isunit(x)for x in p))
 assert (not A[1])==row['aInf'] and (not D[1])==row['dInf']
 B,K,T=core['matrices'](g,u,v,A,D)
 assert not core['d2'](T) and not core['polar'](B,T) and not core['polar'](K,T)
 choices=[pairset(B,K,T,i)for i in (0,1)]
 assert all(choices)
 # All available ordered pivot pairs in each direction give the same
 # projective clock when their cross products vanish. An inconsistent
 # unit cross product would itself be a valid independent obstruction.
 for cs in choices:assert all(not (a*d-b*c)for (a,b),(c,d)in combinations(cs,2))
 det=core['ordinary'](g,u,v,A,D,B,K,T)
 rec=core['record'](det)
 results.append(dict(f=f,v=v.a,q=[x.a for x in q],A=[x.a for x in A],D=[x.a for x in D],
   pivotCounts=[len(cs)for cs in choices],oldWitness=row['j'],**rec))
 print('degree',len(f)-1,'pivot counts',[len(cs)for cs in choices],'ordinary',rec['status'],'old witness',row['j'],flush=True)
paid=sum(len(r['f'])-1 for r in results if r['status']=='paid')
b=json.dumps(dict(p=P,u=U,fibres=results),sort_keys=True,separators=(',',':')).encode()
print('REGULAR ORDINARY SUPPORT',paid,'OF 328 BASE DEGREES',
      'receipt',hashlib.sha256(b).hexdigest(),'bytes',len(b),
      'elapsed',round(time.monotonic()-start,3),'RSS_KB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
if '--emit' in sys.argv:print(b.decode())
