#!/usr/bin/env python3
"""D2-only Taylor resultant and exact diagonal common-root cover.

Reuse the verified D3 backend by pinned, explicit textual parameter
substitutions. D3 coefficients are a single private checked tape.
No dense bivariate tables or second copies of the evaluator.
"""
import sys,hashlib,json,gzip,base64,time,resource,runpy
from pathlib import Path
import numpy as np
P=1031;start_all=time.monotonic()
if 'd3_tape_b64' not in globals():
 tp=Path(sys.argv[3]);d3_tape_b64=tp.read_text().strip()
tape=gzip.decompress(base64.b64decode(d3_tape_b64))
assert hashlib.sha256(tape).hexdigest()=='b690af3a8e0a4e5b9699b9c8d6a19444433e273e52d407ff612abc92137828fa'
D3=np.frombuffer(tape,dtype='<u2').astype(np.uint64);assert len(D3)==14027 and all(D3[:1410]==0) and D3[1410]
def pin(s,h):assert hashlib.sha256(s.encode()).hexdigest()==h;return s
if 'minor_source' not in globals():
 mp=Path(__file__).with_name('small-minor-bidegree.py');minor_source=mp.read_text()
if 'first_source' not in globals():first_source=Path(__file__).with_name('first-minor-remainder.py').read_text()
if 'd3_source' not in globals():d3_source=Path(__file__).with_name('D3-taylor-resultant-v2.py').read_text()
if 'gmp_source' not in globals():gmp_source=Path(__file__).with_name('taylor-basepoint-pilot.py').read_text()
pin(minor_source,'6e67a60a1bb2a388d889d0e5532a87f9d887b73a11eb7654bc60c09e964dc924')
pin(first_source,'b1096b23000a9ddc5d6e56b9203ffa89b1a4c7c8b6d7269961e43883bc443781')
pin(d3_source,'2ff169d4abbc45cad69f002d101870b7f122feac49077cb38892e495d06fad09')
pin(gmp_source,'366152ac5712dc2f51134ddcde5c1f598af664ce592883515cb40b2901fc0c34')
saved_args=sys.argv[:];sys.argv=[x for x in sys.argv if x!='--emit']
if 'support_data' not in globals():
 sp=Path(__file__).with_name('singular-r-support.py')
 assert hashlib.sha256(sp.read_bytes()).hexdigest()=='4412a4dc0f196f77a3d331512217769768a832b64cbeb50d2842678e1349b11c'
 support_data=runpy.run_path(str(sp))
defs,marker,_=minor_source.partition('\nout=[]\nfor i in (3,2):');assert marker
minor_data={'support_data':support_data};exec(compile(defs,'pinned-small-minors','exec'),minor_data)
def repl(s,a,b):
 assert s.count(a)==1,(a,s.count(a))
 return s.replace(a,b)
fs=first_source
fs=repl(fs,"a=minor_data['det3'](minor_data['rows'][:3]);(D,),orders=strip([a]);cc=content(D)",
 "a=minor_data['det3'](minor_data['rows'][:2]+minor_data['rows'][3:]);(D,),orders=strip([a]);cc=content(D)")
fs=repl(fs,'minors=[dict(omitted=3,','minors=[dict(omitted=2,')
fs=repl(fs,"assert hashlib.sha256(db).hexdigest()=='cfea774db997890609439bb4ba4f4e489df3f99dd5eee3970083a313fbda18fd'",
 "assert D.degree()==(484,227) and orders==[4,0,0,0] and cc==[1]\ndsha=hashlib.sha256(db).hexdigest()")
fs=repl(fs,"print('D3 exact prior checkpoint matched',D.degree(),","print('D2 exact literal checkpoint',dsha,D.degree(),")
fs=repl(fs,"D3sha='cfea774db997890609439bb4ba4f4e489df3f99dd5eee3970083a313fbda18fd'","D2sha=dsha")
print('D2 first-remainder transformed source',hashlib.sha256(fs.encode()).hexdigest(),flush=True)
first_data={'minor_data':minor_data};exec(compile(fs,'D2-first-remainder','exec'),first_data)
ds=d3_source
ds=repl(ds,'CAP=15781;start=time.monotonic()','CAP=18247;start=time.monotonic()')
ds=repl(ds,"assert hashlib.sha256(first_data['b']).hexdigest()=='23bae9b795cb4db6a95e12067ee30facaed684ccbb9c7aaf29a3face22bf8c13'",
 "first_sha=hashlib.sha256(first_data['b']).hexdigest()")
ds=repl(ds,"assert first_data['e']==183 and first_data['D'].degree()==(410,200)",
 "assert first_data['e']==210 and first_data['D'].degree()==(484,227)")
ds=repl(ds,'delta=183*18-(200-17);assert delta==3111','delta=210*18-(227-17);assert delta==3570')
ds=repl(ds,"initialRemainder='23bae9b795cb4db6a95e12067ee30facaed684ccbb9c7aaf29a3face22bf8c13'","initialRemainder=first_sha")
ds=repl(ds,"print('D3 full resultant degree'","print('D2 full resultant degree'")
ds=repl(ds,"print('D3 TAYLOR RESULTANT EXACT'","print('D2 TAYLOR RESULTANT EXACT'")
print('D2 Taylor transformed source',hashlib.sha256(ds.encode()).hexdigest(),flush=True)
nd={'first_data':first_data,'gmp_source':gmp_source};exec(compile(ds,'D2-taylor-resultant','exec'),nd)
sys.argv=saved_args
D2=nd['Rg'];r2sha=hashlib.sha256(nd['b']).hexdigest();d2ord=nd['gord'];D2strict=D2[d2ord:];D3strict=D3[1410:]
# Preserve the final D2 tape before the separate gcd stage.
D2raw=D2.astype('<u2').tobytes();D2sha=hashlib.sha256(D2raw).hexdigest()
print('D2 FINAL TAPE SHA',len(D2),D2sha,flush=True)
if '--capture-tapes' in sys.argv:print('D2TAPE_B64',base64.b64encode(gzip.compress(D2raw,compresslevel=9,mtime=0)).decode(),flush=True)
# Exact univariate Euclidean Bezout certificate, with no cap/truncation on
# the products in the final polynomial identity.
zero=np.zeros(0,dtype=np.uint64);one=np.array([1],dtype=np.uint64)
trim=nd['trim'];sub=nd['sub'];add=nd['add'];scale=nd['scale'];eq=nd['eq'];gcd=first_data['gcd'];div=first_data['div']
def mul(a,b):
 if not len(a)or not len(b):return zero
 if len(a)==1:return scale(b,a[0])
 if len(b)==1:return scale(a,b[0])
 if min(len(a),len(b))<32:return first_data['mul'](a,b)
 return trim(nd['gmp_conv'](a,b))
def exactdiv(a,b):
 q,r=div(a,b);assert not len(r)and eq(mul(q,b),a)
 return q
def serial(a):return [int(x)for x in a]
def egcd(a,b):
 s,t=one,zero;u,v=zero,one;steps=0
 while len(b):
  q,r=div(a,b);a,b=b,r;s,t=t,sub(s,mul(q,t));u,v=v,sub(u,mul(q,v));steps+=1
  if steps%1000==0:print('gcd steps',steps,'remaining degree',len(b)-1,'elapsed',round(time.monotonic()-start_all,3),flush=True)
 k=pow(int(a[-1]),-1,P);return scale(a,k),scale(s,k),scale(u,k),steps
G,A,B,steps=egcd(D3strict,D2strict)
assert eq(add(mul(A,D3strict),mul(B,D2strict)),G)
assert not len(div(D3strict,G)[1])and not len(div(D2strict,G)[1])
print('EXACT BEZOUT COMMON DIVISOR degree',len(G)-1,'steps',steps,'elapsed',round(time.monotonic()-start_all,3),flush=True)
# Radical as an exact root-factor cover, not merely a derivative count.
# Every removed factor divides the squarefree candidate w; any remaining
# factor is an exact p-th power and is considered recursively.
def radical(p):
 if len(p)<=1:return one,[]
 d=trim((p[1:]*np.arange(1,len(p),dtype=np.uint64))%P)
 h=gcd(p,d);w=exactdiv(p,h);rest=h;cover=[]
 while len(rest)>1:
  z=gcd(rest,w)
  if len(z)<=1:break
  exactdiv(w,z);rest=exactdiv(rest,z);cover.append(z)
 if len(rest)>1:
  assert all(not x for i,x in enumerate(rest)if i%P)
  h2=rest[::P];r2,c2=radical(h2);res=mul(w,r2)
  return res,[(serial(w),[serial(z)for z in cover],serial(h2)),*c2]
 assert eq(rest,one)
 return w,[(serial(w),[serial(z)for z in cover],None)]
rad,cover=radical(G);rad=scale(rad,pow(int(rad[-1]),-1,P))
assert len(gcd(rad,trim((rad[1:]*np.arange(1,len(rad),dtype=np.uint64))%P)))==1
known=nd['Q'];knownOverlap=gcd(rad,known)
places=Path(sys.argv[2]).parent.parent/'sdirk-eight-depth-nine-source-projective-regular-residue-cuts'/'places.json'
places_sha=hashlib.sha256(places.read_bytes()).hexdigest()
assert places_sha=='9d7bf5818a6ffccc3b04d1e1d8154d363b234238184a711b9c00f1fab97c68de'
knownAll=np.array(next(a for a in json.loads(places.read_text())if a['p']==P)['radical'],dtype=np.uint64)
assert len(knownAll)==647 and knownAll[-1]==1
overAll=gcd(rad,knownAll);extra=exactdiv(rad,overAll)
print('JOINT DIAGONAL RADICAL degree',len(rad)-1,'known nonvertical',len(knownOverlap)-1,
 'known whole',len(overAll)-1,'extra',len(extra)-1,flush=True)
rec=dict(p=P,D3sha='b690af3a8e0a4e5b9699b9c8d6a19444433e273e52d407ff612abc92137828fa',
 D2sha=D2sha,D2receipt=r2sha,gOrders=[1410,d2ord],gcd=serial(G),
 bezout=[serial(A),serial(B)],radical=serial(rad),rootCover=cover,placesSha=places_sha,
 knownOverlap=serial(knownOverlap),knownAllOverlap=serial(overAll),extra=serial(extra))
b=json.dumps(rec,sort_keys=True,separators=(',',':')).encode()
print('D2+EXACT JOINT SUPPORT RECEIPT',hashlib.sha256(b).hexdigest(),'bytes',len(b),
 'elapsed',round(time.monotonic()-start_all,3),'RSS_KB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
if '--capture-tapes' in sys.argv:
 # Single support polynomials only; Bezout and recurrence replay on demand.
 z=json.dumps(dict(gcd=serial(G),radical=serial(rad),extra=serial(extra),
   knownOverlap=serial(knownOverlap),knownAllOverlap=serial(overAll)),sort_keys=True,separators=(',',':')).encode()
 print('SUPPORTTAPE_SHA',hashlib.sha256(z).hexdigest(),flush=True)
 print('SUPPORTTAPE_B64',base64.b64encode(gzip.compress(z,compresslevel=9,mtime=0)).decode(),flush=True)
if '--emit' in sys.argv:print(b.decode())
