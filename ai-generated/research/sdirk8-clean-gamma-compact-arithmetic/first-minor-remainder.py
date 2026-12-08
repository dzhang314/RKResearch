#!/usr/bin/env python3
"""One exact localized Horner remainder, D3 degree 200 to degree <=17.

The only inverted diagonal polynomial is lc_V(S), retained as an explicit
exceptional support factor. All removed numerator contents are retained.
No resultant or subsequent PRS step is inferred.
"""
import sys,hashlib,json,time,resource,runpy,re
from pathlib import Path
from ast import literal_eval
from math import comb
import numpy as np
P=1031;U=559;start=time.monotonic()
if 'minor_data' not in globals():
 sp=Path(__file__).with_name('singular-r-support.py');mp=Path(__file__).with_name('small-minor-bidegree.py')
 assert hashlib.sha256(sp.read_bytes()).hexdigest()=='4412a4dc0f196f77a3d331512217769768a832b64cbeb50d2842678e1349b11c'
 assert hashlib.sha256(mp.read_bytes()).hexdigest()=='6e67a60a1bb2a388d889d0e5532a87f9d887b73a11eb7654bc60c09e964dc924'
 support_data=runpy.run_path(str(sp))
 defs,marker,_=mp.read_text().partition('\nout=[]\nfor i in (3,2):');assert marker
 minor_data={'support_data':support_data};exec(compile(defs,str(mp),'exec'),minor_data)
B=minor_data['B'];strip=minor_data['strip'];content=minor_data['content']
a=minor_data['det3'](minor_data['rows'][:3]);(D,),orders=strip([a]);cc=content(D)
rec=dict(p=P,u=U,pairs=[k for z,k in minor_data['pp']],rhoOrders=minor_data['rhoOrders'],rowOrders=minor_data['rowOrders'],
 minors=[dict(omitted=3,orders=orders,degree=D.degree(),content=cc,polynomial=D.serial())])
db=json.dumps(rec,sort_keys=True,separators=(',',':')).encode()
assert hashlib.sha256(db).hexdigest()=='cfea774db997890609439bb4ba4f4e489df3f99dd5eee3970083a313fbda18fd'
print('D3 exact prior checkpoint matched',D.degree(),'elapsed',round(time.monotonic()-start,3),flush=True)
# Exact small integer arithmetic for actual S tensor; rows are already pinned.
R=Path(sys.argv[1]);pins=[
"e450c36a068fb4bef968f4335fa045025f123cb6733e93dc1dcaf9b2344dfc6a","3d2d34022ebc45d4d842039f1d6b26e2e572d47914127fdedcd25de059ed6f7a","d1da8ad9b5dd2d190d3096b262b4e9cfec01f65b7111ea652d09229300eb3f9b","9a0d953572b881c2e0ef69f131178bba8d37c8bc4ee462a582c2736d877e2e04","fff1fd8ff966fbea821e180704033c2b8ab200120e549435dd896b0c0bf3315a","8114d3ec2ba15a318b6708b87fc7bfda882e2c4d373d72a5406079a87ac7fa90","797ba4171acded642d1ba1d2243f6a61e4a7c113edde0929b70057bfd22e90aa","7accf3df20fbe0838d322425fb9b81f9c93496e2a0e374c6f929e95dca1b4ff9","a027e6720d1b5e2e9fc13d30c3ac7df0edc574d23ed1b1d8a725ea43238133fd","5d6a9b68b4d05dfa5372b8128a205f7993b7ea5b77463cd12e2be70ec5854a6e","b5342c30040822715fea24a6edbed28b12ecffb26739192f9ecbb0639ca15fc0","7b4735bce4387d2b41f63761e0d5c761633426f6fcaeee4c2e38c7bf673bb20f","416a90e3e8ac4f80f379b7296740282ccc67b225af7f715bff5edfd52090b4c8","0d33139973989e168e66cd6dac4fe9ce0e8b6be3e917dda1ec0553625ed66dc3","7897ef30fdb63cf2d2d6b8acc70ed611ef81da211b3b71015fcec9f722bd92bf","05050ba16a8128b6ef2aba1fa8e92f2e552a7f2bd02ac01dae795405c85bcc93","700a1fb652fd113e878c737648aa114307b74a6f4f577bff38ecae8af67f30a3","3d421460eeb45f4586a8dc2693aaf1a169b19a80b0c37d3c5a58ca22432da343","0ff4106abef02ca7895b17e6b67d7088953d00c3c515e8ae71f637255b3bcea8"]
S=np.zeros((19,43),dtype=np.uint64)
for j,pin in enumerate(pins):
 p=R/f'SDIRK8ValuationClockP{j:02}.lean';assert hashlib.sha256(p.read_bytes()).hexdigest()==pin
 t=literal_eval(re.search(rf'def q{j}\s*:\s*List ZP\s*:=\s*(\[.*?\])\s*\n\s*end\s',p.read_text(),re.S)[1])
 for k,aa in enumerate(t):
  c=np.array([a%P for a in aa],dtype=np.uint64)
  for r in range(k+1):
   s=pow(U,j+k-r,P)*comb(k,r)%P
   S[j+r,:len(c)]=(S[j+r,:len(c)]+s*c)%P
def trim(a):
 k=len(a)
 while k and a[k-1]==0:k-=1
 return a[:k]
S=[trim(x)for x in S];L=S[-1];assert len(L)==43 and len(S)==19
# Unsigned packed convolution, with an explicit bound for every digit.
def mul(a,b):
 if not len(a)or not len(b):return np.zeros(0,dtype=np.uint64)
 bd=min(len(a),len(b))*(P-1)**2
 typ=np.dtype('<u4')if bd<2**32 else np.dtype('<u8')
 assert bd<2**(8*typ.itemsize)
 x=int.from_bytes(a.astype(typ,copy=False).tobytes(),'little')
 y=int.from_bytes(b.astype(typ,copy=False).tobytes(),'little')
 out=np.frombuffer((x*y).to_bytes(typ.itemsize*(len(a)+len(b)-1),'little'),dtype=typ)
 return trim(out.astype(np.uint64)%P)
def sub(a,b):
 n=max(len(a),len(b));r=np.zeros(n,dtype=np.uint64);r[:len(a)]=a
 r[:len(b)]=(r[:len(b)]+P-b)%P
 return trim(r)
def scale(a,k):return trim(a*(k%P)%P)
def div(a,b):
 assert len(b)
 r=a.copy();q=np.zeros(max(0,len(a)-len(b)+1),dtype=np.uint64);inv=pow(int(b[-1]),-1,P)
 for i in range(len(q)-1,-1,-1):
  z=int(r[i+len(b)-1])*inv%P;q[i]=z
  if z:r[i:i+len(b)]=(r[i:i+len(b)]+P-(z*b)%P)%P
 return trim(q),trim(r)
def gcd(a,b):
 while len(b):a,b=b,div(a,b)[1]
 return scale(a,pow(int(a[-1]),-1,P))if len(a)else a
zero=np.zeros(0,dtype=np.uint64);one=np.array([1],dtype=np.uint64)
# Horner invariant at any S-root: den*current_prefix = read(r,V).
# At a nonzero top slot, the exact identity L V^18 = -sum S_j V^j
# multiplies the denominator by L and replaces just that top slot.
m,n=D.degree();f=[trim(np.array([D.d.get((i,j),0)for i in range(m+1)],dtype=np.uint64))for j in range(n+1)]
r=[zero]*18;den=one;e=0
for i in range(n,-1,-1):
 top=r[-1]
 if not len(top):r=[mul(f[i],den)]+r[:-1]
 else:
  den=mul(den,L);e+=1
  nr=[sub(mul(f[i],den),mul(top,S[0]))]
  nr.extend(sub(mul(r[j-1],L),mul(top,S[j]))for j in range(1,18));r=nr
 if i%25==0:print('Horner i',i,'den exponent',e,'max g degree',max(map(len,r))-1,'elapsed',round(time.monotonic()-start,3),flush=True)
assert e==n-18+1
# Exact diagonal content retained; do not silently cancel it at a root.
c=zero
for a in r:
 c=gcd(c,a)
 if np.array_equal(c,one):break
rr=[]
for a in r:
 q,b=div(a,c);assert not len(b)and np.array_equal(mul(q,c),a);rr.append(q)
print('FINAL REMAINDER','V degree',max(i for i,a in enumerate(r)if len(a)),
      'g degree',max(map(len,r))-1,'den exponent',e,'content degree',len(c)-1,
      'primitive g degree',max(map(len,rr))-1,'elapsed',round(time.monotonic()-start,3),flush=True)
# Independent finite specializations of the exact recurrence.
def ev(a,x):
 v=0
 for z in a[::-1]:v=(v*x+int(z))%P
 return v
for x in [0,1,2,3,7,19,42,100,559,1030]:
 l=ev(L,x)
 if not l:continue
 A=np.array([ev(a,x)for a in f],dtype=np.uint64);H=np.array([ev(a,x)for a in S],dtype=np.uint64)
 z=div(trim(A),trim(H))[1]
 v=[ev(a,x)for a in r];w=[int(a)*pow(l,e,P)%P for a in z]+[0]*(18-len(z))
 assert v==w
def serial(a):return [int(x)for x in a]
rec=dict(p=P,u=U,D3sha='cfea774db997890609439bb4ba4f4e489df3f99dd5eee3970083a313fbda18fd',
 lead=serial(L),exponent=e,numerator=[serial(a)for a in r],content=serial(c),primitive=[serial(a)for a in rr])
b=json.dumps(rec,sort_keys=True,separators=(',',':')).encode()
print('EXACT FIRST PRS REMAINDER ONLY',hashlib.sha256(b).hexdigest(),'bytes',len(b),
 'elapsed',round(time.monotonic()-start,3),'RSS_KB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
if '--emit' in sys.argv:print(b.decode())
