#!/usr/bin/env python3
"""Scalar Euclidean unit-pattern and exact GMP convolution microbench only."""
import sys,time,hashlib,json,io,contextlib,ctypes as ct,resource,runpy,re
from pathlib import Path
from ast import literal_eval
from math import comb
import numpy as np
P=1031;U=559;start=time.monotonic()
if 'support_data' not in globals():
 sp=Path(__file__).with_name('singular-r-support.py')
 assert hashlib.sha256(sp.read_bytes()).hexdigest()=='4412a4dc0f196f77a3d331512217769768a832b64cbeb50d2842678e1349b11c'
 support_data=runpy.run_path(str(sp))
if 'minor_source' not in globals():
 mp=Path(__file__).with_name('small-minor-bidegree.py')
 minor_source=mp.read_text()
assert hashlib.sha256(minor_source.encode()).hexdigest()=='6e67a60a1bb2a388d889d0e5532a87f9d887b73a11eb7654bc60c09e964dc924'
source,marker,_=minor_source.partition('\nout=[]\nfor i in (3,2):');assert marker
def rep(a,b):
 global source
 assert source.count(a)==1
 source=source.replace(a,b)
rep('g=B({(1,0):1});v=B({(0,1):1});u=B(U)','g=B(g0);v=B({(0,1):1});u=B(U)')
rep("R0=[B(a.d).divGpower(2)for a in support_data['raw']]",
    "R0=[B({(0,j):x*pow(g0,-2,P)for j,x in enumerate(a.atg(g0))})for a in support_data['raw']]")
rep("pp=[strip(x)for x in rawpairs];ls=[z for z,k in pp]\nrho,rhoOrders=strip(rho)",
'''def fixedStrip(ps,orders):
 out=[a*pow(g0,-orders[0],P)for a in ps]
 for c,k in enumerate(orders[1:]):
  for _ in range(k):
   qs=[a.divV(c)for a in out];assert all(not r for q,r in qs);out=[q for q,r in qs]
 return out
pp=[(fixedStrip(x,[1 if j in (3,4)else 0,0,0,0]),[1 if j in (3,4)else 0,0,0,0])for j,x in enumerate(rawpairs)]
ls=[z for z,k in pp];rhoOrders=[0,0,0,0]''')
rep("rr,ro=strip(row);rows.append(rr);rowOrders.append(ro)",
    "ro=[2+(i==3),3,2,1];rr=fixedStrip(row,ro);rows.append(rr);rowOrders.append(ro)")
# Actual S literal tensor pins.
R=Path(sys.argv[1]);pins=[
"e450c36a068fb4bef968f4335fa045025f123cb6733e93dc1dcaf9b2344dfc6a","3d2d34022ebc45d4d842039f1d6b26e2e572d47914127fdedcd25de059ed6f7a","d1da8ad9b5dd2d190d3096b262b4e9cfec01f65b7111ea652d09229300eb3f9b","9a0d953572b881c2e0ef69f131178bba8d37c8bc4ee462a582c2736d877e2e04","fff1fd8ff966fbea821e180704033c2b8ab200120e549435dd896b0c0bf3315a","8114d3ec2ba15a318b6708b87fc7bfda882e2c4d373d72a5406079a87ac7fa90","797ba4171acded642d1ba1d2243f6a61e4a7c113edde0929b70057bfd22e90aa","7accf3df20fbe0838d322425fb9b81f9c93496e2a0e374c6f929e95dca1b4ff9","a027e6720d1b5e2e9fc13d30c3ac7df0edc574d23ed1b1d8a725ea43238133fd","5d6a9b68b4d05dfa5372b8128a205f7993b7ea5b77463cd12e2be70ec5854a6e","b5342c30040822715fea24a6edbed28b12ecffb26739192f9ecbb0639ca15fc0","7b4735bce4387d2b41f63761e0d5c761633426f6fcaeee4c2e38c7bf673bb20f","416a90e3e8ac4f80f379b7296740282ccc67b225af7f715bff5edfd52090b4c8","0d33139973989e168e66cd6dac4fe9ce0e8b6be3e917dda1ec0553625ed66dc3","7897ef30fdb63cf2d2d6b8acc70ed611ef81da211b3b71015fcec9f722bd92bf","05050ba16a8128b6ef2aba1fa8e92f2e552a7f2bd02ac01dae795405c85bcc93","700a1fb652fd113e878c737648aa114307b74a6f4f577bff38ecae8af67f30a3","3d421460eeb45f4586a8dc2693aaf1a169b19a80b0c37d3c5a58ca22432da343","0ff4106abef02ca7895b17e6b67d7088953d00c3c515e8ae71f637255b3bcea8"]
T=[]
for j,pin in enumerate(pins):
 p=R/f'SDIRK8ValuationClockP{j:02}.lean';assert hashlib.sha256(p.read_bytes()).hexdigest()==pin
 T.append(literal_eval(re.search(rf'def q{j}\s*:\s*List ZP\s*:=\s*(\[.*?\])\s*\n\s*end\s',p.read_text(),re.S)[1]))
ev=support_data['ev'];div=support_data['div'];trim=support_data['trim']
def clock_at(g):
 s=[0]*19
 for j,t in enumerate(T):
  for k,aa in enumerate(t):
   c=ev(aa,g)
   for i in range(k+1):s[j+i]=(s[j+i]+c*pow(U,j+k-i,P)*comb(k,i))%P
 return trim(s)
def evaluate(g):
 ns={'support_data':support_data,'g0':g}
 with contextlib.redirect_stdout(io.StringIO()):exec(compile(source,'scalar-specialization','exec'),ns)
 S=clock_at(g);out=[]
 for i in (3,2):
  d=ns['fixedStrip']([ns['det3'](ns['rows'][:i]+ns['rows'][i+1:])],[4,0,0,0])[0]
  assert d.m==0
  D=[d.d.get((0,j),0)for j in range(d.n+1)]
  A,B=D,S;degrees=[len(A)-1,len(B)-1];leading=[A[-1],B[-1]]
  while B:
   _,r=div(A,B);A,B=B,r
   if B:degrees.append(len(B)-1);leading.append(B[-1])
  out.append(dict(i=i,degrees=degrees,leading=leading))
 return out
results=[];base=None
for g in (1,2,3,4,5,7,11,17,19,42,559):
 out=evaluate(g);results.append(dict(g=g,minor=out))
 ok=all(r['degrees']==[n,18]+list(range(17,-1,-1))for r,n in zip(out,(200,227)))
 print('base',g,'patterns',[r['degrees']for r in out],'normal',ok,flush=True)
 if ok:base=g;break
assert base is not None
print('COMMON FULL UNIT PATTERN at',base,'elapsed',round(time.monotonic()-start,3),flush=True)
# Exact GMP packed multiplication; comparison with the ordinary Python
# integer product certifies this measurement, not a full projection.
class MPZ(ct.Structure):
 _fields_=[('alloc',ct.c_int),('size',ct.c_int),('limbs',ct.POINTER(ct.c_ulong))]
lib=ct.CDLL('libgmp.so.10')
Z=ct.POINTER(MPZ);I=ct.c_int;N=ct.c_size_t;P0=ct.c_void_p
init=lib.__gmpz_init;init.argtypes=[Z];init.restype=None
clear=lib.__gmpz_clear;clear.argtypes=[Z];clear.restype=None
imp=lib.__gmpz_import;imp.argtypes=[Z,N,I,N,I,N,P0];imp.restype=None
mul=lib.__gmpz_mul;mul.argtypes=[Z,Z,Z];mul.restype=None
exp=lib.__gmpz_export;exp.argtypes=[P0,ct.POINTER(N),I,N,I,N,Z];exp.restype=P0
def gmp_conv(a,b):
 n=len(a)+len(b)-1;assert min(len(a),len(b))*(P-1)**2<2**64
 a=np.ascontiguousarray(a,dtype='<u8');b=np.ascontiguousarray(b,dtype='<u8');out=np.zeros(n,dtype='<u8')
 x,y,z=MPZ(),MPZ(),MPZ()
 for w in (x,y,z):init(ct.byref(w))
 try:
  imp(ct.byref(x),len(a),-1,8,-1,0,int(a.ctypes.data))
  imp(ct.byref(y),len(b),-1,8,-1,0,int(b.ctypes.data))
  mul(ct.byref(z),ct.byref(x),ct.byref(y))
  k=N();exp(int(out.ctypes.data),ct.byref(k),-1,8,-1,0,ct.byref(z));assert k.value<=n
 finally:
  for w in (x,y,z):clear(ct.byref(w))
 return out%P
def py_conv(a,b):
 n=len(a)+len(b)-1
 x=int.from_bytes(a.astype('<u8').tobytes(),'little');y=int.from_bytes(b.astype('<u8').tobytes(),'little')
 return np.frombuffer((x*y).to_bytes(8*n,'little'),dtype='<u8')%P
measure=[]
for n in (15781,18247):
 k=np.arange(n,dtype=np.uint64);a=(17*k*k+229*k+331)%P;b=(71*k*k+89*k+557)%P
 t=time.monotonic();want=py_conv(a,b);py=time.monotonic()-t
 times=[]
 for _ in range(5):
  t=time.monotonic();got=gmp_conv(a,b);times.append(time.monotonic()-t);assert np.array_equal(got,want)
 tt=sorted(times)[2]
 h=hashlib.sha256(got.astype('<u8').tobytes()).hexdigest()
 print('conv N',n,'GMP median sec',round(tt,6),'Python sec',round(py,6),'hash',h,flush=True)
 measure.append(dict(n=n,median=tt,python=py,hash=h))
# Timing is environmental; digest deterministic mathematical outputs only.
b=json.dumps(dict(base=base,patterns=results,convolution=[dict(n=x['n'],hash=x['hash'])for x in measure]),sort_keys=True,separators=(',',':')).encode()
print('BASEPOINT AND CONVOLUTION PILOT ONLY',hashlib.sha256(b).hexdigest(),'bytes',len(b),
 'elapsed',round(time.monotonic()-start,3),'RSS_KB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
if '--emit' in sys.argv:print(b.decode())
