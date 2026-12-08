#!/usr/bin/env python3
"""Two exact first Horner remainders, reduced modulo the proven rad489.

No full resultant recomputation. Only the compact 18-by-489 coefficient
residues are retained; original large arrays regenerated from pinned
source if needed. Every coefficient reduction and lcS inverse checked.
"""
import sys,hashlib,json,gzip,base64,time,resource,runpy
from pathlib import Path
import numpy as np
P=1031;start=time.monotonic()
if 'support_tape_b64' not in globals():support_tape_b64=Path(sys.argv[3]).read_text().strip()
z=gzip.decompress(base64.b64decode(support_tape_b64))
assert hashlib.sha256(z).hexdigest()=='96de5ce7ce81ffcfc78024adaea0816d4d5b9f931e3128fef5809407126c1340'
support=json.loads(z);rad=np.array(support['radical'],dtype=np.uint64);assert len(rad)==490 and rad[-1]==1
if 'minor_source' not in globals():minor_source=Path(__file__).with_name('small-minor-bidegree.py').read_text()
if 'first_source' not in globals():first_source=Path(__file__).with_name('first-minor-remainder.py').read_text()
assert hashlib.sha256(minor_source.encode()).hexdigest()=='6e67a60a1bb2a388d889d0e5532a87f9d887b73a11eb7654bc60c09e964dc924'
assert hashlib.sha256(first_source.encode()).hexdigest()=='b1096b23000a9ddc5d6e56b9203ffa89b1a4c7c8b6d7269961e43883bc443781'
saved=sys.argv[:];sys.argv=[x for x in sys.argv if x!='--emit']
if 'support_data' not in globals():
 sp=Path(__file__).with_name('singular-r-support.py')
 assert hashlib.sha256(sp.read_bytes()).hexdigest()=='4412a4dc0f196f77a3d331512217769768a832b64cbeb50d2842678e1349b11c'
 support_data=runpy.run_path(str(sp))
defs,marker,_=minor_source.partition('\nout=[]\nfor i in (3,2):');assert marker
minor_data={'support_data':support_data};exec(compile(defs,'pinned-small-minors','exec'),minor_data)
def rep(s,a,b):
 assert s.count(a)==1
 return s.replace(a,b)
fs2=first_source
fs2=rep(fs2,"a=minor_data['det3'](minor_data['rows'][:3]);(D,),orders=strip([a]);cc=content(D)",
 "a=minor_data['det3'](minor_data['rows'][:2]+minor_data['rows'][3:]);(D,),orders=strip([a]);cc=content(D)")
fs2=rep(fs2,'minors=[dict(omitted=3,','minors=[dict(omitted=2,')
fs2=rep(fs2,"assert hashlib.sha256(db).hexdigest()=='cfea774db997890609439bb4ba4f4e489df3f99dd5eee3970083a313fbda18fd'",
 "assert D.degree()==(484,227) and orders==[4,0,0,0] and cc==[1]\ndsha=hashlib.sha256(db).hexdigest()")
fs2=rep(fs2,"print('D3 exact prior checkpoint matched',D.degree(),","print('D2 exact literal checkpoint',dsha,D.degree(),")
fs2=rep(fs2,"D3sha='cfea774db997890609439bb4ba4f4e489df3f99dd5eee3970083a313fbda18fd'","D2sha=dsha")
data={}
for i,s,h in [(3,first_source,'23bae9b795cb4db6a95e12067ee30facaed684ccbb9c7aaf29a3face22bf8c13'),
 (2,fs2,'2e043c0219c9b41910bcaf2872e3e43400194ec2d98d8dd4d2c34aacba7b1a39')]:
 ns={'minor_data':minor_data};exec(compile(s,'pinned-first-remainder','exec'),ns)
 assert hashlib.sha256(ns['b']).hexdigest()==h
 data[i]=ns
 print('exact first remainder matched',i,h,'elapsed',round(time.monotonic()-start,3),flush=True)
sys.argv=saved
assert all(np.array_equal(a,b)for a,b in zip(data[3]['S'],data[2]['S']))
S=data[3]['S'];L=S[-1];mul=data[3]['mul'];div=data[3]['div'];sub=data[3]['sub'];scale=data[3]['scale'];trim=data[3]['trim']
zero=np.zeros(0,dtype=np.uint64);one=np.array([1],dtype=np.uint64)
def add(a,b):return sub(a,scale(b,-1))
def eq(a,b):return np.array_equal(a,b)
def serial(a):return [int(x)for x in a]
# Exact Bezout of L and rad; L is a unit at every covered diagonal.
a,b=L,rad;s,t=one,zero;u,v=zero,one
while len(b):
 q,r=div(a,b);a,b=b,r;s,t=t,sub(s,mul(q,t));u,v=v,sub(u,mul(q,v))
assert len(a)==1;k=pow(int(a[0]),-1,P);s=scale(s,k);u=scale(u,k)
assert eq(add(mul(s,L),mul(u,rad)),one)
print('lcV S exact unit Bezout modulo rad489','inverse degree',len(s)-1,flush=True)
def reduce(xs):
 out=[]
 for a in xs:
  q,r=div(a,rad);assert eq(add(mul(q,rad),r),a) and len(r)<len(rad)
  out.append(serial(r))
 return out
r3=reduce(data[3]['r']);r2=reduce(data[2]['r'])
obj=dict(p=P,radical=serial(rad),lcBezout=[serial(s),serial(u)],S=[serial(a)for a in S],
 r3=r3,r2=r2,firstRemainders=['23bae9b795cb4db6a95e12067ee30facaed684ccbb9c7aaf29a3face22bf8c13',
 '2e043c0219c9b41910bcaf2872e3e43400194ec2d98d8dd4d2c34aacba7b1a39'])
b=json.dumps(obj,sort_keys=True,separators=(',',':')).encode()
print('JOINT REMAINDERS MOD RAD489 EXACT',hashlib.sha256(b).hexdigest(),'bytes',len(b),
 'elapsed',round(time.monotonic()-start,3),'RSS_KB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
if '--capture-tape' in sys.argv:print('REM_TAPE_B64',base64.b64encode(gzip.compress(b,compresslevel=9,mtime=0)).decode(),flush=True)
if '--emit' in sys.argv:print(b.decode())
